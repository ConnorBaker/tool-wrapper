//! Apply a validated list of ELF section edits in section-table order.

use super::elf::{self, Source};
#[cfg(verus_keep_ghost)]
use crate::file_bytes::positioned_write;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The mode check can fail before a plan or callback exists.
macro_rules! edit_admitted {
    ($editor:expr, |$io:ident| $prepare:block) => {{
        let $io = $editor;
        $io.check_edit_mode()?;
        let plan = $prepare;
        sections::edit($io, plan)
    }};
}
pub(super) use edit_admitted;

verus! {
    pub(super) struct Visit {
        pub offset: u64, pub before: Seq<u8>, pub after: Seq<u8>, pub selected: bool,
    }

    #[verifier::prophetic]
    pub(super) open spec fn callable<F:FnMut(&mut [u8])->bool>(current:F) -> bool {
        &&& forall|f:&mut F,bytes:&mut [u8]| *f == current ==> #[trigger] f.requires((bytes,))
        &&& forall|f:&mut F,bytes:&mut [u8],selected:bool| *f == current && #[trigger] f.ensures((bytes,),selected)
            ==> final(bytes)@.len() == bytes@.len()
    }

    // The callback's state and the mutable slice cross the same call.
    #[verifier::prophetic]
    pub(super) open spec fn invoked<F:FnMut(&mut [u8])->bool>(before:F, after:F, v:Visit) -> bool {
        exists|f:&mut F, bytes:&mut [u8], selected:bool| #[trigger] f.ensures((bytes,),selected) && selected == v.selected
            && *f == before && *final(f) == after && bytes@ == v.before && final(bytes)@ == v.after
    }

    #[verifier::prophetic]
    pub(super) open spec fn callbacks<F:FnMut(&mut [u8])->bool>(initial:F, last:F, visits:Seq<Visit>) -> bool
        decreases visits.len(),
    {
        if visits.len() == 0 { initial == last } else {
            exists|prior:F| #[trigger] invoked(prior,last,visits.last()) &&
                callbacks(initial,prior,visits.drop_last())
        }
    }

    // The callback must accept each new slice after a prefix of its own calls.
    #[verifier::prophetic]
    pub(super) open spec fn accepts_visits<F:FnMut(&mut [u8])->bool>(initial:F) -> bool {
        forall|visits:Seq<Visit>,current:F| #[trigger] callbacks(initial,current,visits) ==> callable(current)
    }

    pub(super) open spec fn any_approved(visits: Seq<Visit>) -> bool {
        exists|i:int| 0 <= i < visits.len() && (#[trigger] visits[i]).selected
    }

    /// A selected callback enables exactly one write, even when its bytes are unchanged.
    pub(super) enum Payload<E> {
        Ready, Read(u64, Seq<u8>), AwaitingWrite, ReadFailed(u64, u64, E), WriteFailed(E),
    }

    pub(super) open spec fn prefix_at(image: Seq<u8>, visit: Visit, n: int) -> bool {
        0 <= n <= visit.after.len() && image.subrange(visit.offset as int,visit.offset + visit.before.len())
            == visit.after.take(n) + visit.before.skip(n)
    }

    pub(super) open spec fn approved(visits: Seq<Visit>, p: int) -> bool {
        exists|i:int| 0 <= i < visits.len() && (#[trigger] visits[i]).selected &&
            visits[i].offset <= p < visits[i].offset + visits[i].after.len()
    }

    /// Interpret edits by the caller's decisions and their original file coordinates.
    /// Every approved, completed replacement denotes the bytes at those coordinates.
    /// An unapproved byte retains its entry value, including on a later write failure.
    pub(super) open spec fn edit_image(before: Seq<u8>, after: Seq<u8>, visits: Seq<Visit>, complete: int) -> bool {
        &&& after.len() == before.len()
        &&& forall|p:int| 0 <= p < before.len() && !approved(visits,p) ==> #[trigger] after[p] == before[p]
        &&& forall|i:int| 0 <= i < visits.len() ==>
            crate::file_bytes::located(before, (#[trigger] visits[i]).offset as int, visits[i].before)
        &&& forall|i:int,k:int| 0 <= i < complete && visits[i].selected && 0 <= k < visits[i].after.len() ==>
            after[visits[i].offset + k] == #[trigger] visits[i].after[k]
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
            type Entry;
            type Callback: FnMut(&mut [u8])->bool;
            spec fn callback(&self) -> Self::Callback;
            spec fn entry(&self) -> Self::Entry;
            spec fn descriptor(&self) -> Option<(u32,int,int,bool)>;
            spec fn witnessed(&self) -> bool;
            /// Native replies so far meet the transfer conditions.
            spec fn advancing(&self) -> bool;
            spec fn buffered(&self) -> bool;
            spec fn payload(&self) -> Payload<Self::Error>;
            spec fn visits(&self) -> Seq<Visit>;
        }
        fn read(&mut self, offset:u64, size:u64) -> (r:Result<Vec<u8>,Self::Error>) {
            requires old(self).ready(), old(self).witnessed(), old(self).payload() is Ready,
                offset + size <= old(self).image().len(),
            ensures final(self).ready(), final(self).witnessed(), final(self).descriptor() == old(self).descriptor(),
                final(self).entry() == old(self).entry(), final(self).callback() == old(self).callback(),
                final(self).image() == old(self).image(), final(self).buffered() == old(self).buffered(),
                final(self).payload() == match r {
                    Err(e) => Payload::ReadFailed(offset,size,e), Ok(data) => Payload::Read(offset,data@),
                },
                size <= usize::MAX && final(self).advancing() ==> r is Ok,
                final(self).visits() == old(self).visits(),
                old(self).descriptor() is None && r is Err ==> r == Err(Self::allocation_error()),
                r matches Ok(data) ==> data@ == old(self).image().subrange(offset as int,offset+size),
        }
        fn update(&mut self, data:&mut [u8]) -> (selected:bool) {
            requires callable(old(self).callback()),
                old(self).ready(), old(self).witnessed(), old(self).payload() matches Payload::Read(_, bytes) && bytes == old(data)@,
            ensures final(self).ready(), final(self).witnessed(), final(self).descriptor() == old(self).descriptor(),
                final(self).entry() == old(self).entry(),
                invoked(old(self).callback(),final(self).callback(),final(self).visits().last()),
                final(self).payload() == if selected { Payload::AwaitingWrite } else { Payload::Ready },
                final(self).buffered() == old(self).buffered(),
                final(self).image() == old(self).image(), final(data)@.len() == old(data)@.len(),
                final(self).visits() == old(self).visits().push(Visit {
                offset: old(self).payload()->Read_0, before: old(data)@, after: final(data)@, selected,
            }),
        }
        fn write(&mut self, offset:u64, data:&[u8]) -> (r:Result<(),Self::Error>) {
            requires old(self).ready(), old(self).witnessed(), old(self).payload() is AwaitingWrite,
                offset + data.len() <= old(self).image().len(), old(self).visits().len() > 0, old(self).visits().last().selected,
                offset == old(self).visits().last().offset, data@ == old(self).visits().last().after,
            ensures final(self).ready(), final(self).witnessed(), final(self).descriptor() == old(self).descriptor(),
                final(self).entry() == old(self).entry(), final(self).callback() == old(self).callback(),
                final(self).buffered() == old(self).buffered(),
                final(self).payload() == match r { Err(e) => Payload::WriteFailed(e), Ok(()) => Payload::Ready },
                final(self).visits() == old(self).visits(),
                final(self).advancing() ==> r is Ok,
                old(self).descriptor() is None ==> r is Ok,
                positioned_write(old(self).image(), offset, data@, final(self).image(), old(self).buffered(), r),
        }
    }
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn edited<E: Edits>(before: &E, after: &E,
        plan: Result<Seq<(u64,u64)>, E::Error>, r: Result<bool,E::Error>,
    ) -> bool {
        &&& callbacks(before.callback(),after.callback(),after.visits())
        &&& after.ready() && after.witnessed() && after.descriptor() == before.descriptor()
        &&& after.buffered() == before.buffered()
        &&& edit_image(before.image(), after.image(), after.visits(),
            after.visits().len() - (if after.payload() is WriteFailed { 1int } else { 0int }))
        &&& match after.payload() {
            Payload::WriteFailed(e) => before.descriptor() is Some && r == Err(e) && after.visits().len() > 0 && after.visits().last().selected &&
                (before.buffered() ==> exists|n:int| #[trigger] prefix_at(after.image(),after.visits().last(),n)),
            Payload::ReadFailed(_,_,e) => r == Err(e) &&
                (before.descriptor() is None ==> e == E::allocation_error()),
            Payload::Ready => true,
            _ => false,
        }
        &&& match plan {
            Err(e) => r == Err(e) && after.image() == before.image() &&
                after.visits() == before.visits() && after.payload() == before.payload(),
            Ok(ranges) => {
                let n = after.visits().len();
                &&& follows(after.visits(),ranges)
                &&& after.payload() matches Payload::ReadFailed(at,len,_) ==> n < ranges.len() && ranges[n as int] == (at,len)
                &&& r matches Ok(changed) ==> n == ranges.len() &&
                    changed == any_approved(after.visits())
                &&& (r is Ok) == (after.payload() is Ready)
                &&& after.advancing() &&
                    (forall|i:int| 0 <= i < ranges.len() ==> (#[trigger] ranges[i]).1 <= usize::MAX)
                    ==> r is Ok
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires accepts_visits(old(io).callback()),
        old(io).ready(), old(io).witnessed(), old(io).visits().len() == 0, old(io).payload() is Ready,
        projected matches Ok(p) ==> elf::fits(p@,old(io).image().len()) && elf::disjoint(p@),
    ensures edited(old(io), final(io), elf::meaning(projected), r),
        final(io).entry() == old(io).entry(),
        projected is Err ==> *final(io) == *old(io),
))]
pub(super) fn edit<E: Edits>(
    io: &mut E,
    projected: Result<elf::Plan, E::Error>,
) -> Result<bool, E::Error> {
    proof! { assert(callbacks(io.callback(),io.callback(),io.visits())); }
    let plan = projected?;
    let ranges = plan.ranges();
    let mut i = 0;
    let mut changed = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant elf::meaning(projected) == Ok(ranges@),
            elf::fits(ranges@,old(io).image().len()), elf::disjoint(ranges@),
            io.ready(), io.witnessed(), io.descriptor() == old(io).descriptor(), io.entry() == old(io).entry(),
            callbacks(old(io).callback(),io.callback(),io.visits()),
            accepts_visits(old(io).callback()),
            io.payload() is Ready, io.buffered() == old(io).buffered(),
            edit_image(old(io).image(), io.image(), io.visits(), i as int),
            i == io.visits().len(), follows(io.visits(), ranges@),
            changed == any_approved(io.visits()),
        decreases ranges.len() - i,
    ))]
    while i < ranges.len() {
        let (offset, size) = ranges[i];
        let mut bytes = io.read(offset, size)?;
        proof_decl! { let ghost prev = io.visits(); }
        proof_decl! { let ghost before = io.image(); }
        proof_decl! { let ghost prior = io.callback(); }
        let edit = io.update(&mut bytes);
        proof! {
            assert(io.visits().drop_last() =~= prev);
            assert(callbacks(old(io).callback(),prior,prev));
            reveal_with_fuel(callbacks,2);
            assert(callbacks(old(io).callback(),io.callback(),io.visits()));
        }
        let written = if edit {
            io.write(offset, &bytes)
        } else {
            Ok(())
        };
        proof! { elf::callbacks::after_section(old(io), ranges@, before, io.image(), io.visits(), io.buffered(), written); }
        written?;
        changed |= edit;
        i += 1;
    }
    Ok(changed)
}
