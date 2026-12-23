//! Apply a validated list of ELF section edits in section-table order.

use super::elf;
#[cfg(verus_keep_ghost)]
use crate::{
    elf_exact_read::Allocator,
    elf_wire_admission::{
        advancing, delivered, effects, loaded_payload, retained, state, visit, visited,
    },
    native_artifact::{Artifact, Error, Kernel},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use {super::Artifact, std::io::Error};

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
    pub(super) enum Payload {
        Ready, ReadFailed(u64, u64, Error), WriteFailed(Error),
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

verus! {
    pub(super) open spec fn edited<K:Kernel,A:Allocator>(before:Seq<u8>, after:&Artifact<'_,K,A>,
        visits:Seq<Visit>, stop:Payload, ranges:Seq<(u64,u64)>, progressed:bool, r:Result<bool,Error>,
    ) -> bool {
        let n = visits.len();
        &&& follows(visits,ranges)
        &&& edit_image(before, after.image(), visits, n - (if stop is WriteFailed { 1int } else { 0int }))
        &&& match stop {
            Payload::WriteFailed(e) => after.descriptor() is Some && r == Err(e) && n > 0 && visits.last().selected &&
                (after.buffered() ==> exists|k:int| #[trigger] prefix_at(after.image(),visits.last(),k)),
            Payload::ReadFailed(at,len,e) => r == Err(e) && n < ranges.len() && ranges[n as int] == (at,len)
                && (after.descriptor() is None ==> e == Error::Allocation),
            Payload::Ready => n == ranges.len() && r == Ok(any_approved(visits)),
        }
        &&& progressed && (forall|i:int| 0 <= i < ranges.len() ==> (#[trigger] ranges[i]).1 <= usize::MAX)
            ==> r is Ok
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires accepts_visits(*old(update)), old(io).ready(), old(io).readable(old(alloc)),
        old(visits)@.len() == 0, old(stop)@ is Ready,
        elf::fits(plan@,old(io).image().len()), elf::disjoint(plan@),
    ensures final(io).ready(), final(io).readable(final(alloc)),
        final(io).descriptor() == old(io).descriptor(), final(io).buffered() == old(io).buffered(),
        callbacks(*old(update),*final(update),final(visits)@),
        ({
            let start = state(old(io),old(alloc));
            let end = state(final(io),final(alloc));
            &&& retained(start,end) && effects(start,end,final(visits)@,final(stop)@)
            &&& edited(old(io).image(),final(io),final(visits)@,final(stop)@,plan@,advancing(start,end),r)
        }),
))]
pub(super) fn edit<
    #[cfg(verus_keep_ghost)] K: Kernel,
    #[cfg(verus_keep_ghost)] A: Allocator,
    F: FnMut(&mut [u8]) -> bool,
>(
    io: &mut artifact!(),
    update: &mut F,
    plan: elf::Plan,
    #[cfg(verus_keep_ghost)] alloc: &mut Option<A>,
    #[cfg(verus_keep_ghost)] visits: &mut Ghost<Seq<Visit>>,
    #[cfg(verus_keep_ghost)] stop: &mut Ghost<Payload>,
) -> Result<bool, Error> {
    proof_decl! { let ghost start = state(io,alloc); }
    proof! { assert(callbacks(*update,*update,visits@)); }
    let ranges = plan.ranges();
    let mut i = 0;
    let mut changed = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ranges@ == plan@,
            elf::fits(ranges@,old(io).image().len()), elf::disjoint(ranges@),
            start == state(old(io),old(alloc)), retained(start,state(io,alloc)),
            effects(start,state(io,alloc),visits@,stop@), stop@ is Ready,
            io.ready(), io.readable(alloc), io.descriptor() == old(io).descriptor(), io.buffered() == old(io).buffered(),
            callbacks(*old(update),*update,visits@), accepts_visits(*old(update)),
            edit_image(old(io).image(), io.image(), visits@, i as int),
            i == visits@.len(), follows(visits@, ranges@), changed == any_approved(visits@),
        decreases ranges.len() - i,
    ))]
    while i < ranges.len() {
        let (offset, size) = ranges[i];
        proof_decl! { let ghost prior = state(io,alloc); }
        let data = io.read(
            #[cfg(verus_keep_ghost)]
            alloc,
            offset,
            size,
        );
        proof_decl! { let ghost read = state(io,alloc); }
        proof! {
            if io.memory() {
                let log = read.1.reservations();
                assert(log.last() == log[prior.1.reservations().len() as int]);
            }
            assert(loaded_payload(prior,read,offset,size,delivered(data)));
            assert(advancing(start,read) ==> advancing(prior,read));
            assert(retained(start,read));
            if let Err(e) = data {
                *stop = Ghost(Payload::ReadFailed(offset,size,e));
                assert(visit(prior,read,visits@,stop@));
            }
        }
        let mut bytes = data?;
        proof_decl! { let ghost prev = visits@; let ghost before = io.image(); }
        proof_decl! { let ghost callback = *update; let ghost original = bytes@; }
        proof! { assert(callable(*update)); }
        let edit = crate::invoke::one(&mut *update, bytes.as_mut_slice());
        proof! {
            *visits = Ghost(prev.push(Visit { offset, before: original, after: bytes@, selected: edit }));
            assert(visits@.drop_last() =~= prev);
            assert(invoked(callback,*update,visits@.last()));
            reveal_with_fuel(callbacks,2);
            assert(callbacks(*old(update),*update,visits@));
        }
        let written = if edit {
            io.write(offset, &bytes)
        } else {
            Ok(())
        };
        proof! {
            let end = state(io,alloc);
            if let Err(e) = written { *stop = Ghost(Payload::WriteFailed(e)); }
            visited(start,prior,read,end,prev,visits@.last(),written);
            assert(advancing(start,end) ==> advancing(read,end));
            elf::callbacks::after_section(old(io).image(), ranges@, before, io.image(), visits@, io.buffered(), written);
        }
        written?;
        changed |= edit;
        i += 1;
    }
    Ok(changed)
}
