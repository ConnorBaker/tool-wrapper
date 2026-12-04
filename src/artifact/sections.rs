//! Apply a validated list of ELF section edits in section-table order.

use super::elf::{self, Source};
#[cfg(verus_keep_ghost)]
use crate::file_bytes::{overwrite, positioned_write};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) struct Visit {
        pub offset: u64, pub before: Seq<u8>, pub after: Seq<u8>, pub selected: bool,
    }

    pub(super) open spec fn requested(visits: Seq<Visit>) -> Seq<(u64, Seq<u8>)> {
        visits.filter_map(|v: Visit| if v.selected { Some((v.offset,v.after)) } else { None })
    }

    pub(super) open spec fn issued<E: Edits>(io: &E) -> Seq<(u64, Seq<u8>)> {
        requested(if io.payload() is AwaitingWrite { io.visits().drop_last() } else { io.visits() })
    }

    pub(super) open spec fn applied(image: Seq<u8>, writes: Seq<(u64,Seq<u8>)>) -> Seq<u8> {
        writes.fold_left(image, |before, write: (u64,Seq<u8>)| overwrite(before,write.0 as int,write.1))
    }

    /// A selected callback enables exactly one write, even when its bytes are unchanged.
    pub(super) enum Payload<E> {
        Ready, Read(u64, Seq<u8>), AwaitingWrite, ReadFailed(u64, u64, E), WriteFailed(E),
    }

    /// All preceding writes completed. Only a failing final write may leave
    /// its attempted range partially updated.
    pub(super) open spec fn payload_outcome<E>(before: Seq<u8>, after: Seq<u8>,
        writes: Seq<(u64, Seq<u8>)>, buffered: bool, state: Payload<E>,
        result: Result<bool, E>) -> bool {
        &&& after.len() == before.len()
        &&& match state {
            Payload::WriteFailed(e) => {
                let (at, bytes) = writes.last();
                &&& writes.len() > 0 && result == Err(e)
                &&& positioned_write(applied(before, writes.drop_last()), at, bytes, after, buffered, Err(e))
            }
            Payload::ReadFailed(_, _, e) => result == Err(e) && after == applied(before, writes),
            Payload::Ready => after == applied(before, writes),
            _ => false,
        }
    }

    // A later failed write must preserve every byte written by a disjoint first edit.
    proof fn earlier_edit_survives<E>(image: Seq<u8>, after: Seq<u8>, first: u64, first_bytes: Seq<u8>,
        second: u64, second_bytes: Seq<u8>, e: E, buffered: bool, r: Result<bool,E>, i: int)
        requires first as int + first_bytes.len() <= image.len(), 0 <= i < first_bytes.len(),
            first as int + first_bytes.len() <= second || second as int + second_bytes.len() <= first,
            payload_outcome(image, after, seq![(first,first_bytes),(second,second_bytes)], buffered, Payload::WriteFailed(e), r),
        ensures r == Err(e), after.len() == image.len(), after[first + i] == first_bytes[i],
    {
        reveal_with_fuel(Seq::fold_left, 3);
        let before_failure = overwrite(image, first as int, first_bytes);
        assert(before_failure[first + i] == first_bytes[i]);
        assert(after[first + i] == before_failure[first + i]);
    }

    pub(super) open spec fn observed(image: Seq<u8>, visits: Seq<Visit>) -> bool
        decreases visits.len(),
    {
        if visits.len() == 0 { true } else {
            let earlier = visits.drop_last();
            let before = applied(image, requested(earlier));
            let v = visits.last();
            &&& observed(image, earlier)
            &&& v.offset as int + v.before.len() <= before.len()
            &&& v.before == before.subrange(v.offset as int, v.offset as int + v.before.len())
        }
    }

    /// Every callback receives its section's bytes from the entry image.
    pub(super) open spec fn original_payloads(image: Seq<u8>, visits: Seq<Visit>) -> bool {
        forall|i:int| 0 <= i < visits.len() ==>
            crate::file_bytes::located(image, (#[trigger] visits[i]).offset as int, visits[i].before)
    }

    pub(super) open spec fn follows(visits: Seq<Visit>, ranges: Seq<(u64,u64)>) -> bool {
        &&& visits.len() <= ranges.len()
        &&& forall|i:int| 0 <= i < visits.len() ==> {
            let v = #[trigger] visits[i];
            &&& ranges[i].0 == v.offset && ranges[i].1 == v.before.len()
            &&& v.after.len() == v.before.len()
        }
    }
}

proof_trait! {
    trait Edits: Source {
        spec {
            /// In-bounds payload reads and writes succeed for the duration of this edit.
            spec fn payload_io_available(&self) -> bool;
            spec fn buffered(&self) -> bool;
            spec fn payload(&self) -> Payload<Self::Error>;
            spec fn visits(&self) -> Seq<Visit>;
        }
        fn read(&mut self, offset:u64, size:u64) -> (r:Result<Vec<u8>,Self::Error>) {
            requires old(self).payload() is Ready,
            ensures final(self).image() == old(self).image(), final(self).buffered() == old(self).buffered(),
                final(self).payload() == match r {
                    Err(e) => Payload::ReadFailed(offset,size,e), Ok(data) => Payload::Read(offset,data@),
                },
                old(self).payload_io_available() ==> final(self).payload_io_available(),
                old(self).payload_io_available() && offset as int + size <= old(self).image().len() ==> r is Ok,
                final(self).visits() == old(self).visits(),
                r matches Ok(data) ==> offset as int + size <= old(self).image().len() &&
                    data@ == old(self).image().subrange(offset as int, offset as int + size),
        }
        fn update(&mut self, data:&mut [u8]) -> (selected:bool) {
            requires old(self).payload() matches Payload::Read(_, bytes) && bytes == old(data)@,
            ensures final(self).payload() == if selected { Payload::AwaitingWrite } else { Payload::Ready },
                final(self).buffered() == old(self).buffered(),
                final(self).image() == old(self).image(), final(data)@.len() == old(data)@.len(),
                old(self).payload_io_available() ==> final(self).payload_io_available(),
                final(self).visits() == old(self).visits().push(Visit {
                offset: old(self).payload()->Read_0, before: old(data)@, after: final(data)@, selected,
            }),
        }
        fn write(&mut self, offset:u64, data:&[u8]) -> (r:Result<(),Self::Error>) {
            requires old(self).payload() is AwaitingWrite, offset as int + data.len() <= old(self).image().len(), old(self).visits().len() > 0, old(self).visits().last().selected,
                offset == old(self).visits().last().offset, data@ == old(self).visits().last().after,
            ensures final(self).buffered() == old(self).buffered(),
                final(self).payload() == match r { Err(e) => Payload::WriteFailed(e), Ok(()) => Payload::Ready },
                final(self).visits() == old(self).visits(),
                old(self).payload_io_available() ==> final(self).payload_io_available() && r is Ok,
                positioned_write(old(self).image(), offset, data@, final(self).image(), old(self).buffered(), r),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).visits().len() == 0, old(io).payload() is Ready,
    ensures original_payloads(old(io).image(), final(io).visits()), observed(old(io).image(), final(io).visits()),
        payload_outcome(old(io).image(), final(io).image(), issued(final(io)), old(io).buffered(), final(io).payload(), r),
        match elf::plan(old(io),name@) {
            Err(e) => r == Err(e) && *final(io) == *old(io),
            Ok(ranges) => {
                let n = final(io).visits().len();
                &&& follows(final(io).visits(),ranges)
                &&& final(io).payload() matches Payload::ReadFailed(at,len,_) ==> n < ranges.len() && ranges[n as int] == (at,len)
                &&& r matches Ok(changed) ==> n == ranges.len() &&
                    changed == (issued(final(io)).len() > 0)
                &&& (r is Ok) == (final(io).payload() is Ready)
                &&& old(io).payload_io_available() ==> r is Ok
            },
        },
))]
pub(super) fn edit<E: Edits>(io: &mut E, name: &[u8]) -> Result<bool, E::Error> {
    let layout = elf::load(io, name)?;
    let ranges = elf::editable_ranges(io, &layout)?;
    let mut i = 0;
    let mut changed = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant elf::plan(old(io),name@) == Ok(ranges@), elf::within(ranges@,old(io).image().len()),
            io.payload() is Ready, io.buffered() == old(io).buffered(),
            original_payloads(old(io).image(), io.visits()), observed(old(io).image(), io.visits()), io.image() == applied(old(io).image(), issued(io)),
            io.image().len() == old(io).image().len(), old(io).payload_io_available() ==> io.payload_io_available(),
            i == io.visits().len(), follows(io.visits(), ranges@),
            changed == (issued(io).len() > 0),
        decreases ranges.len() - i,
    ))]
    while i < ranges.len() {
        let (offset, size) = ranges[i];
        let mut bytes = io.read(offset, size)?;
        proof_decl! { let ghost prev = io.visits(); }
        let edit = io.update(&mut bytes);
        proof! {
            assert(io.visits().drop_last() =~= prev);
            elf::callbacks::after_visit(old(io), name@, ranges@, io.visits());
        }
        if edit {
            proof! { assert(requested(io.visits()).drop_last() =~= requested(prev)); }
            io.write(offset, &bytes)?;
            changed = true;
        }
        i += 1;
    }
    Ok(changed)
}
