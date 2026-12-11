//! Release a lease and remove the tree only while independently holding its lock.

use crate::file_identity::FileIdentity;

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

verus! {
    pub(super) type Tree = Set<Seq<Seq<u8>>>;

    // A failed recursive removal can leave a remainder of the same subtree.
    pub(super) open spec fn pruned<E>(before: Tree, after: Option<Tree>, reply: Result<(),E>) -> bool {
        after matches Some(tree) ==> reply is Err && tree.subset_of(before)
    }

    // The most recent observation determines the authorized next step.
    // A later observation is reachable only through the preceding successes.
    pub(super) enum Observation<E> {
        Ready,
        Lock(Result<bool,E>),
        Open(Result<FileIdentity,E>),
        Path(Result<Option<FileIdentity>,E>, Option<Tree>),
        Remove(FileIdentity, Result<(),E>, Tree, Option<Tree>),
    }

    pub(super) open spec fn released<C: Cleanup>(dir: C, report: ScratchRelease<C::Error>) -> bool {
        match dir.observation() {
            Observation::Lock(Err(e)) | Observation::Open(Err(e)) | Observation::Path(Err(e),_) =>
                report == ScratchRelease::Unexamined(e),
            Observation::Lock(Ok(false)) => report == ScratchRelease::InUse,
            Observation::Path(Ok(binding),_) =>
                dir.locked() && binding != Some(dir.identity()) && report == ScratchRelease::Detached,
            Observation::Remove(target,reply,before,after) => {
                &&& dir.locked() && target == dir.identity()
                &&& pruned(before,after,reply)
                &&& match reply {
                    Ok(()) => report == ScratchRelease::Removed,
                    Err(e) => report == ScratchRelease::RemovalFailed(e),
                }
            },
            _ => false,
        }
    }
}

proof_trait! {
    trait Cleanup {
        spec {
            spec fn identity(&self) -> FileIdentity;
            spec fn description(&self) -> int;
            spec fn observation(&self) -> Observation<Self::Error>;
            // An independent, exclusive lock excludes a still-live inherited lease.
            spec fn locked(&self) -> bool;
            spec fn bound(&self) -> bool;
        }
        type Error;

        fn try_lock(&mut self) -> (r: Result<bool,Self::Error>) {
            requires old(self).observation() is Ready, !old(self).locked(),
            ensures final(self).description() == old(self).description(), final(self).identity() == old(self).identity(),
                final(self).observation() == Observation::Lock(r), final(self).locked() == (r == Ok(true)),
        }
        fn opened_identity(&mut self) -> (r: Result<FileIdentity,Self::Error>) {
            requires old(self).observation() == Observation::Lock(Ok(true)), old(self).locked(),
            ensures final(self).description() == old(self).description(), final(self).identity() == old(self).identity(),
                final(self).locked(), final(self).observation() == Observation::Open(r),
                r is Ok ==> r == Ok(final(self).identity()),
        }
        fn path_identity(&mut self) -> (r: Result<Option<FileIdentity>,Self::Error>) {
            requires old(self).observation() == Observation::Open(Ok(old(self).identity())), old(self).locked(),
            ensures final(self).description() == old(self).description(), final(self).identity() == old(self).identity(), final(self).locked(),
                final(self).observation() matches Observation::Path(answer,tree) && answer == r &&
                    (r == Ok(Some(final(self).identity())) ==> tree is Some && final(self).bound()),
        }
        // The successful lookup remains current under the stable-binding assumption.
        fn remove(&mut self) -> (r: Result<(),Self::Error>) {
            requires old(self).locked(), old(self).bound(),
                old(self).observation() matches Observation::Path(Ok(Some(id)),Some(_)) && id == old(self).identity(),
            ensures final(self).description() == old(self).description(), final(self).identity() == old(self).identity(), final(self).locked(),
                final(self).observation() matches Observation::Remove(target,reply,before,after) &&
                    target == old(self).identity() && reply == r && before == old(self).observation()->Path_1->Some_0 &&
                    pruned(before,after,r),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).observation() is Ready, !old(io).locked(),
        handoff.phase() == LeasePhase::Released(old(io).identity(),Ok(())),
    ensures final(io).description() == old(io).description(), final(io).identity() == old(io).identity(), released(*final(io),r),
))]
fn cleanup<R: Reopen>(
    io: &mut R::Directory,
    #[cfg(verus_keep_ghost)] handoff: &R,
) -> ScratchRelease<<R::Directory as Cleanup>::Error> {
    match io.try_lock() {
        Err(e) => return ScratchRelease::Unexamined(e),
        Ok(false) => return ScratchRelease::InUse,
        Ok(true) => {}
    }
    let opened = match io.opened_identity() {
        Err(e) => return ScratchRelease::Unexamined(e),
        Ok(id) => id,
    };
    match io.path_identity() {
        Err(e) => ScratchRelease::Unexamined(e),
        Ok(id) if id == Some(opened) => match io.remove() {
            Ok(()) => ScratchRelease::Removed,
            Err(e) => ScratchRelease::RemovalFailed(e),
        },
        Ok(_) => ScratchRelease::Detached,
    }
}

verus! {
    pub(super) enum LeasePhase<E> {
        Held,
        Reopened(FileIdentity, Result<(),E>),
        Released(FileIdentity, Result<(),E>),
    }
}

proof_trait! {
    trait Reopen {
        spec {
            spec fn identity(lease: Self::Lease) -> FileIdentity;
            spec fn description(lease:Self::Lease) -> int;
            spec fn owns(&self, lease:Self::Lease) -> bool;
            spec fn phase(&self) -> LeasePhase<<Self::Directory as Cleanup>::Error>;
        }
        type Lease;
        type Directory: Cleanup;

        fn independent(&mut self, lease: &Self::Lease) -> (r: Result<Self::Directory,<Self::Directory as Cleanup>::Error>) {
            requires old(self).phase() is Held, old(self).owns(*lease),
            ensures final(self).owns(*lease), final(self).phase() == LeasePhase::Reopened(Self::identity(*lease),match r {Ok(_) => Ok(()), Err(e) => Err(e)}),
                r matches Ok(d) ==> d.description() != Self::description(*lease) && d.identity() == Self::identity(*lease) && d.observation() is Ready && !d.locked(),
        }
        fn relinquish(&mut self, lease: Self::Lease) -> (r: ()) {
            requires old(self).owns(lease), old(self).phase() matches LeasePhase::Reopened(id, _) && id == Self::identity(lease),
            ensures !final(self).owns(lease), final(self).phase() == LeasePhase::Released(Self::identity(lease),old(self).phase()->Reopened_1),
        }
    }
}

verus! {
    pub(super) open spec fn consumed<R:Reopen>(state:R, lease:R::Lease, r:ScratchRelease<<R::Directory as Cleanup>::Error>) -> bool {
        !state.owns(lease) && match state.phase() {
            LeasePhase::Released(id,Err(e)) => id == R::identity(lease) && r == ScratchRelease::Unexamined(e),
            LeasePhase::Released(id,Ok(())) => id == R::identity(lease) &&
                exists|d:R::Directory| d.description() != R::description(lease) && d.identity() == id && #[trigger] released(d,r),
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).phase() is Held, old(io).owns(lease),
    ensures consumed(*final(io),lease,r),
))]
pub(super) fn release<R: Reopen>(
    io: &mut R,
    lease: R::Lease,
) -> ScratchRelease<<R::Directory as Cleanup>::Error> {
    let independent = io.independent(&lease);
    io.relinquish(lease);
    match independent {
        Ok(mut directory) => cleanup::<R>(
            &mut directory,
            #[cfg(verus_keep_ghost)]
            io,
        ),
        Err(e) => ScratchRelease::Unexamined(e),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(slot) matches Some(lease) ==> old(io).phase() is Held && old(io).owns(lease),
    ensures *final(slot) is None, match *old(slot) {
        Some(lease) => r matches Some(report) && consumed(*final(io),lease,report),
        None => r is None && *final(io) == *old(io),
    },
))]
pub(super) fn release_owned<R: Reopen>(
    io: &mut R,
    slot: &mut Option<R::Lease>,
) -> Option<ScratchRelease<<R::Directory as Cleanup>::Error>> {
    let lease = slot.take()?;
    Some(release(io, lease))
}
