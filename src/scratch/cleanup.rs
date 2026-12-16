//! Release a lease and remove the tree only while independently holding its lock.

use crate::file_identity::FileIdentity;

#[cfg(verus_keep_ghost)]
use crate::native_commit;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What happened to the scratch directory when its lease was released.
#[derive(Debug)]
pub enum ScratchRelease<E = std::io::Error> {
    /// Another open file description still holds the directory lock.
    InUse,
    /// The leased directory no longer occupies its original path.
    Detached,
    /// The directory and its descendants were removed.
    Removed,
    /// An observation failed before any removal was attempted.
    Unexamined(E),
    /// Recursive removal failed and may have removed some descendants.
    RemovalFailed(E),
}

#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures error == match *report {
        Some(ScratchRelease::RemovalFailed(e)) => Some(&e),
        _ => None,
    },
))]
pub(crate) fn removal_error<E>(report: &Option<ScratchRelease<E>>) -> Option<&E> {
    match report {
        Some(ScratchRelease::RemovalFailed(error)) => Some(error),
        _ => None,
    }
}

verus! {
    pub(super) type Tree = Set<Seq<Seq<u8>>>;

    // A failed recursive removal can leave a remainder of the same subtree.
    pub(super) open spec fn pruned<E>(before: Tree, after: Option<Tree>, reply: Result<(),E>) -> bool {
        after matches Some(tree) ==> reply is Err && tree.subset_of(before)
    }

    pub(super) struct Sample<K,T> { pub before:K, pub after:K, pub target:T }

    // The most recent observation determines the authorized next step.
    // A later observation is reachable only through the preceding successes.
    // Keep the one descriptor sample when later work advances the phase.
    pub(super) enum Observation<E,S> {
        Ready,
        Lock(Result<bool,E>),
        Open(Result<FileIdentity,E>, S),
        Path(Result<Option<FileIdentity>,E>, Option<Tree>, S),
        Remove(FileIdentity, Result<(),E>, Tree, Option<Tree>, S),
    }

    pub(super) enum LeasePhase<H,E,S> {
        Held,
        Reopened(H, Result<H,E>),
        Cleaning(H, H, Observation<E,S>),
        Finished(H, Result<(H, Observation<E,S>),E>),
    }

    pub(super) open spec fn outcome<E,S>(identity: FileIdentity, observed: Observation<E,S>, report: ScratchRelease<E>) -> bool {
        match observed {
            Observation::Lock(Err(e)) | Observation::Open(Err(e),_) | Observation::Path(Err(e),_,_) =>
                report == ScratchRelease::Unexamined(e),
            Observation::Lock(Ok(false)) => report == ScratchRelease::InUse,
            Observation::Path(Ok(binding),_,_) => binding != Some(identity) && report == ScratchRelease::Detached,
            Observation::Remove(target,reply,before,after,_) =>
                target == identity && pruned(before,after,reply) && match reply {
                    Ok(()) => report == ScratchRelease::Removed,
                    Err(e) => report == ScratchRelease::RemovalFailed(e),
                },
            _ => false,
        }
    }
}

proof_trait! {
    trait Release: Sized {
        spec {
            type Native: native_commit::Observations;
            spec fn native(&self) -> Self::Native;
            type Target;
            spec fn target(&self) -> Self::Target;
            spec fn inspected(sample:Sample<Self::Native,Self::Target>, file:Self::Handle, reply:Result<FileIdentity,Self::Error>) -> bool;
            spec fn identity(lease: Self::Handle) -> FileIdentity;
            spec fn slot(lease: Self::Handle) -> u32;
            spec fn description(lease: Self::Handle) -> int;
            spec fn slots(&self) -> crate::inheritance::DescriptorTable;
            spec fn coordinate(&self) -> Seq<u8>;
            spec fn ready(&self) -> bool;
            spec fn phase(&self) -> LeasePhase<Self::Handle,Self::Error,Sample<Self::Native,Self::Target>>;
            spec fn locked(&self, lease:Self::Handle) -> bool;

            open spec fn owns(&self, lease:Self::Handle) -> bool {
                owns_lease(self.slots(),Self::slot(lease),Self::description(lease))
            }

            open spec fn cleaning(&self, file:Self::Handle) -> bool {
                self.ready() && (self.phase() matches LeasePhase::Cleaning(old,reopened,_) &&
                    reopened == file && self.owns(file) && !self.owns(old) &&
                    Self::identity(file) == Self::identity(old) &&
                    Self::description(file) != Self::description(old))
            }
        }
        type Error;
        type Handle;

        fn independent(&mut self, lease: &Self::Handle) -> (r: Result<Self::Handle,Self::Error>) {
            requires old(self).ready(), old(self).phase() is Held, old(self).owns(*lease),
            ensures native_commit::retains(&old(self).native(),&final(self).native()),
                final(self).coordinate() == old(self).coordinate(), final(self).target()==old(self).target(), final(self).ready(),
                final(self).owns(*lease), final(self).phase() == LeasePhase::Reopened(*lease,r),
                match r {
                    Ok(file) => final(self).owns(file) && Self::slot(file) != Self::slot(*lease) &&
                        !old(self).slots().contains_key(Self::slot(file)) && Self::description(file) != Self::description(*lease) &&
                        Self::identity(file) == Self::identity(*lease) && !final(self).locked(file) &&
                        final(self).slots() == old(self).slots().insert(Self::slot(file),
                            crate::inheritance::Descriptor{description:Self::description(file),close_on_exec:true}),
                    Err(_) => final(self).slots() == old(self).slots(),
                },
        }
        fn relinquish(&mut self, lease: Self::Handle) -> (r: ()) {
            requires old(self).ready(), old(self).owns(lease), old(self).phase() is Reopened,
                old(self).phase()->Reopened_0 == lease,
                match old(self).phase()->Reopened_1 {
                    Ok(file) => old(self).owns(file) && !old(self).locked(file) && Self::slot(file) != Self::slot(lease) &&
                        Self::description(file) != Self::description(lease) && Self::identity(file) == Self::identity(lease),
                    Err(_) => true,
                },
            ensures native_commit::retains(&old(self).native(),&final(self).native()),
                final(self).coordinate() == old(self).coordinate(), final(self).target()==old(self).target(),
                final(self).slots() == old(self).slots().remove(Self::slot(lease)), !final(self).owns(lease),
                match old(self).phase()->Reopened_1 {
                    Ok(file) => final(self).cleaning(file) && !final(self).locked(file) &&
                        final(self).phase() == LeasePhase::Cleaning(lease,file,Observation::Ready),
                    Err(e) => final(self).phase() == LeasePhase::Finished(lease,Err(e)),
                },
        }
        fn try_lock(&mut self, file: &Self::Handle) -> (r: Result<bool,Self::Error>) {
            requires old(self).cleaning(*file), old(self).phase()->Cleaning_2 is Ready, !old(self).locked(*file),
            ensures native_commit::retains(&old(self).native(),&final(self).native()),
                final(self).coordinate() == old(self).coordinate(), final(self).target()==old(self).target(), final(self).slots() == old(self).slots(),
                final(self).cleaning(*file), final(self).locked(*file) == (r == Ok(true)),
                final(self).phase() == LeasePhase::Cleaning(old(self).phase()->Cleaning_0,*file,Observation::Lock(r)),
        }
        fn opened_identity(&mut self, file: &Self::Handle) -> (r: Result<FileIdentity,Self::Error>) {
            requires old(self).cleaning(*file), old(self).locked(*file), old(self).phase()->Cleaning_2 == Observation::Lock(Ok(true)),
            ensures native_commit::retains(&old(self).native(),&final(self).native()),
                final(self).coordinate() == old(self).coordinate(), final(self).slots() == old(self).slots(),
                final(self).cleaning(*file), final(self).locked(*file), r is Ok ==> r == Ok(Self::identity(*file)),
                {
                    let sample=Sample{before:old(self).native(),after:final(self).native(),target:old(self).target()};
                    Self::inspected(sample,*file,r) &&
                    final(self).phase()==LeasePhase::Cleaning(old(self).phase()->Cleaning_0,*file,Observation::Open(r,sample))
                },
        }
        fn path_identity(&mut self, file: &Self::Handle) -> (r: Result<Option<FileIdentity>,Self::Error>) {
            requires old(self).cleaning(*file), old(self).locked(*file),
                old(self).phase()->Cleaning_2 matches Observation::Open(Ok(id),_) && id==Self::identity(*file),
            ensures native_commit::retains(&old(self).native(),&final(self).native()),
                final(self).coordinate() == old(self).coordinate(), final(self).slots() == old(self).slots(),
                final(self).cleaning(*file), final(self).locked(*file),
                final(self).phase() matches LeasePhase::Cleaning(owner,reopened,Observation::Path(answer,tree,sample)) &&
                    sample == old(self).phase()->Cleaning_2->Open_1 &&
                    owner == old(self).phase()->Cleaning_0 && reopened == *file && answer == r &&
                    (r == Ok(Some(Self::identity(*file))) ==> tree is Some),
        }
        fn remove(self, file: &Self::Handle) -> (r: (Self,Result<(),Self::Error>)) {
            requires self.cleaning(*file), self.locked(*file),
                self.phase()->Cleaning_2 matches Observation::Path(Ok(Some(id)),Some(_),_) && id == Self::identity(*file),
            ensures native_commit::retains(&self.native(),&r.0.native()),
                r.0.coordinate() == self.coordinate(), r.0.slots() == self.slots(),
                r.0.cleaning(*file), r.0.locked(*file),
                r.0.phase() matches LeasePhase::Cleaning(owner,reopened,Observation::Remove(id,reply,before,after,sample)) &&
                    sample == self.phase()->Cleaning_2->Path_2 &&
                    owner == self.phase()->Cleaning_0 && reopened == *file && id == Self::identity(*file) &&
                    reply == r.1 && before == self.phase()->Cleaning_2->Path_1->Some_0 && pruned(before,after,reply),
        }
        fn retire(&mut self, file: Self::Handle) -> (r: ()) {
            requires old(self).cleaning(file),
            ensures native_commit::retains(&old(self).native(),&final(self).native()),
                final(self).coordinate() == old(self).coordinate(),
                final(self).slots() == old(self).slots().remove(Self::slot(file)), !final(self).owns(file),
                !final(self).owns(old(self).phase()->Cleaning_0),
                final(self).phase() == LeasePhase::Finished(old(self).phase()->Cleaning_0,Ok((file,old(self).phase()->Cleaning_2))),
        }
    }
}

verus! {
    pub(super) open spec fn owns_lease(slots:crate::inheritance::DescriptorTable, slot:u32, description:int) -> bool {
        slots.contains_key(slot) && slots[slot].description == description
    }

    pub(super) open spec fn sampled<R:Release>(
        start:R::Native,end:R::Native,target:R::Target,file:R::Handle,observed:Observation<R::Error,Sample<R::Native,R::Target>>,
    )->bool {
        let sample=match observed {
            Observation::Open(r,s) => Some((s,r)),
            Observation::Path(_,_,s) | Observation::Remove(_,_,_,_,s) => Some((s,Ok(R::identity(file)))),
            _ => None,
        };
        sample matches Some((s,reply)) ==> s.target==target && R::inspected(s,file,reply) &&
            native_commit::retains(&start,&s.before) && native_commit::retains(&s.after,&end)
    }

    pub(super) open spec fn finished<R:Release>(
        start:R::Native,end:R::Native,target:R::Target,slots:crate::inheritance::DescriptorTable,
        phase:LeasePhase<R::Handle,R::Error,Sample<R::Native,R::Target>>,
        lease:R::Handle, report:ScratchRelease<R::Error>,
    ) -> bool {
        &&& !owns_lease(slots,R::slot(lease),R::description(lease))
        &&& match phase {
            LeasePhase::Finished(owner,Err(e)) => owner == lease && report == ScratchRelease::Unexamined(e),
            LeasePhase::Finished(owner,Ok((file,observed))) => owner == lease &&
                !owns_lease(slots,R::slot(file),R::description(file)) && R::description(file) != R::description(lease) &&
                R::identity(file) == R::identity(lease) &&
                sampled::<R>(start,end,target,file,observed) && outcome(R::identity(file),observed,report),
            _ => false,
        }
    }

    pub(super) open spec fn consumed<R:Release>(start:R,state:R, lease:R::Handle, report:ScratchRelease<R::Error>) -> bool {
        finished::<R>(start.native(),state.native(),start.target(),state.slots(),state.phase(),lease,report)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires io.cleaning(*file), io.phase()->Cleaning_2 is Ready, !io.locked(*file),
    ensures native_commit::retains(&io.native(),&r.0.native()),
        r.0.coordinate() == io.coordinate(), r.0.slots() == io.slots(),
        r.0.cleaning(*file), r.0.phase()->Cleaning_0 == io.phase()->Cleaning_0,
        sampled::<R>(io.native(),r.0.native(),io.target(),*file,r.0.phase()->Cleaning_2),
        outcome(R::identity(*file),r.0.phase()->Cleaning_2,r.1),
))]
fn cleanup<R: Release>(mut io: R, file: &R::Handle) -> (R, ScratchRelease<R::Error>) {
    proof_decl! { let ghost start = io.native(); }
    match io.try_lock(file) {
        Err(e) => return (io, ScratchRelease::Unexamined(e)),
        Ok(false) => return (io, ScratchRelease::InUse),
        Ok(true) => {}
    }
    proof_decl! { let ghost locked = io.native(); }
    let identity = io.opened_identity(file);
    proof! { native_commit::retain(&start,&locked,&io.native()); }
    let opened = match identity {
        Err(e) => return (io, ScratchRelease::Unexamined(e)),
        Ok(id) => id,
    };
    proof_decl! { let ghost opened_cut = io.native(); }
    let binding = io.path_identity(file);
    proof! { native_commit::retain(&start,&opened_cut,&io.native()); }
    match binding {
        Err(e) => (io, ScratchRelease::Unexamined(e)),
        Ok(id) if id == Some(opened) => {
            proof_decl! { let ghost bound = io.native(); }
            let (io, reply) = io.remove(file);
            proof! { native_commit::retain(&start,&bound,&io.native()); }
            let report = match reply {
                Ok(()) => ScratchRelease::Removed,
                Err(e) => ScratchRelease::RemovalFailed(e),
            };
            (io, report)
        }
        Ok(_) => (io, ScratchRelease::Detached),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires io.ready(), io.phase() is Held, io.owns(lease),
    ensures native_commit::retains(&io.native(),&r.0.native()),
        r.0.coordinate() == io.coordinate(), consumed(io,r.0,lease,r.1),
        r.0.slots() == io.slots().remove(R::slot(lease)),
))]
fn release<R: Release>(mut io: R, lease: R::Handle) -> (R, ScratchRelease<R::Error>) {
    proof_decl! { let ghost start = io.native(); }
    let independent = io.independent(&lease);
    proof_decl! { let ghost reopened = io.native(); }
    io.relinquish(lease);
    proof! { native_commit::retain(&start,&reopened,&io.native()); }
    match independent {
        Ok(file) => {
            proof_decl! { let ghost relinquished = io.native(); }
            let (mut io, report) = cleanup(io, &file);
            proof! { native_commit::retain(&start,&relinquished,&io.native()); }
            proof_decl! { let ghost cleaned = io.native(); }
            io.retire(file);
            proof! { native_commit::retain(&start,&cleaned,&io.native()); }
            (io, report)
        }
        Err(e) => (io, ScratchRelease::Unexamined(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(slot) matches Some(lease) ==> io.ready() && io.phase() is Held && io.owns(lease),
    ensures *final(slot) is None, native_commit::retains(&io.native(),&r.0.native()),
        r.0.coordinate() == io.coordinate(), match *old(slot) {
        Some(lease) => r.1 matches Some(report) && consumed(io,r.0,lease,report) &&
            r.0.slots() == io.slots().remove(R::slot(lease)),
        None => r.1 is None && r.0 == io,
    },
))]
pub(super) fn release_owned<R: Release>(
    io: R,
    slot: &mut Option<R::Handle>,
) -> (R, Option<ScratchRelease<R::Error>>) {
    let Some(lease) = slot.take() else {
        return (io, None);
    };
    let (io, report) = release(io, lease);
    (io, Some(report))
}
