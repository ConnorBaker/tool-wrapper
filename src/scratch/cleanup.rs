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

    // An arbitrary environment supplies potential answers for this release.
    // Only the requested answers are observed; the binding is sampled under
    // the independent lock, not frozen when the original lease was acquired.
    pub(super) struct World<E> {
        pub directory: FileIdentity,
        pub lock: Result<bool,E>,
        pub opened: Result<FileIdentity,E>,
        pub binding: Result<Option<FileIdentity>,E>,
        pub removal: Result<(),E>,
    }

    pub(super) struct Removal {
        pub target: FileIdentity,
        pub before: Tree,
        pub after: Option<Tree>,
    }

    pub(super) open spec fn authority<E>(w: World<E>) -> bool {
        w.lock == Ok(true) && w.opened == Ok(w.directory) && w.binding == Ok(Some(w.directory))
    }

    pub(super) open spec fn outcome<E>(w: World<E>) -> ScratchRelease<E> {
        match (w.lock,w.opened,w.binding) {
            (Err(e),_,_) | (Ok(true),Err(e),_) | (Ok(true),Ok(_),Err(e)) => ScratchRelease::Unexamined(e),
            (Ok(false),_,_) => ScratchRelease::InUse,
            _ => if authority(w) { match w.removal {
                Ok(()) => ScratchRelease::Removed, Err(e) => ScratchRelease::RemovalFailed(e),
            } } else { ScratchRelease::Detached },
        }
    }

    pub(super) open spec fn released<C: Cleanup>(dir: C, report: ScratchRelease<C::Error>) -> bool {
        let w = dir.world();
        let removed = dir.removed();
        &&& report == outcome(w)
        &&& dir.probes() == if w.lock != Ok(true) { 1nat } else if w.opened is Err { 2 } else { 3 }
        &&& removed is Some ==> dir.locked() && !dir.inherited_lease()
        &&& removed is Some <==> authority(w)
        &&& removed matches Some(m) ==> m.target == w.directory && match w.removal {
            Ok(()) => m.after is None,
            Err(_) => m.after matches Some(tree) ==> tree.subset_of(m.before),
        }
    }
}

proof_trait! {
    trait Cleanup {
        spec {
            spec fn world(&self) -> World<Self::Error>;
            spec fn probes(&self) -> nat;
            spec fn locked(&self) -> bool;
            spec fn binding(&self) -> Option<FileIdentity>;
            spec fn descendants(&self) -> Option<Tree>;
            spec fn inherited_lease(&self) -> bool;
            spec fn removed(&self) -> Option<Removal>;
        }
        type Error;

        fn try_lock(&mut self) -> (r: Result<bool,Self::Error>) {
            requires old(self).probes() == 0, !old(self).locked(), old(self).removed() is None,
            ensures final(self).world() == old(self).world(), r == old(self).world().lock,
                final(self).probes() == 1, final(self).removed() is None,
                final(self).locked() == (r == Ok(true)), final(self).locked() ==> !final(self).inherited_lease(),
        }
        fn opened_identity(&mut self) -> (r: Result<FileIdentity,Self::Error>) {
            requires old(self).probes() == 1, old(self).locked(), !old(self).inherited_lease(),
            ensures final(self).world() == old(self).world(), r == old(self).world().opened,
                r is Ok ==> r == Ok(old(self).world().directory),
                final(self).probes() == 2, final(self).removed() == old(self).removed(), final(self).locked(), !final(self).inherited_lease(),
        }
        fn path_identity(&mut self) -> (r: Result<Option<FileIdentity>,Self::Error>) {
            requires old(self).probes() == 2, old(self).world().opened is Ok, old(self).locked(), !old(self).inherited_lease(),
            ensures final(self).world() == old(self).world(), r == old(self).world().binding,
                r is Ok ==> r == Ok(final(self).binding()),
                r == Ok(Some(old(self).world().directory)) ==> final(self).descendants() is Some,
                final(self).probes() == 3, final(self).removed() == old(self).removed(), final(self).locked(), !final(self).inherited_lease(),
        }
        // The caller stabilizes the pathname through recursive removal. Linux
        // supplies the subtree at the removal boundary and the remaining tree.
        fn remove(&mut self) -> (r: Result<(),Self::Error>) {
            requires old(self).probes() == 3, old(self).locked(), !old(self).inherited_lease(), old(self).removed() is None,
                old(self).binding() == Some(old(self).world().directory), old(self).descendants() is Some,
            ensures final(self).world() == old(self).world(), r == old(self).world().removal,
                final(self).probes() == 3, final(self).locked(), !final(self).inherited_lease(),
                final(self).removed() matches Some(m) && m.target == old(self).world().directory &&
                    m.before == old(self).descendants()->Some_0 && m.after == final(self).descendants() &&
                    (r is Ok ==> m.after is None) && (m.after matches Some(tree) ==> tree.subset_of(m.before)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).probes() == 0, !old(io).locked(), old(io).removed() is None,
    ensures final(io).world() == old(io).world(), released(*final(io),r),
))]
fn cleanup<C: Cleanup>(io: &mut C) -> ScratchRelease<C::Error> {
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
            spec fn phase(&self) -> LeasePhase<<Self::Directory as Cleanup>::Error>;
        }
        type Lease;
        type Directory: Cleanup;

        fn independent(&mut self, lease: &Self::Lease) -> (r: Result<Self::Directory,<Self::Directory as Cleanup>::Error>) {
            requires old(self).phase() is Held,
            ensures final(self).phase() == LeasePhase::Reopened(Self::identity(*lease),match r {Ok(_) => Ok(()), Err(e) => Err(e)}),
                r matches Ok(d) ==> d.world().directory == Self::identity(*lease) && d.probes() == 0 && !d.locked() && d.removed() is None,
        }
        fn relinquish(&mut self, lease: Self::Lease) -> (r: ()) {
            requires old(self).phase() matches LeasePhase::Reopened(id, _) && id == Self::identity(lease),
            ensures final(self).phase() == LeasePhase::Released(Self::identity(lease),old(self).phase()->Reopened_1),
        }
    }
}

pub(super) type Receipt<C> = (Option<C>, ScratchRelease<<C as Cleanup>::Error>);

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).phase() is Held,
    ensures match r.0 {
        None => final(io).phase() matches LeasePhase::Released(id, Err(e)) && id == R::identity(lease) && r.1 == ScratchRelease::Unexamined(e),
        Some(d) => final(io).phase() == LeasePhase::Released(R::identity(lease), Ok(()))
            && d.world().directory == R::identity(lease) && released(d,r.1),
    },
))]
pub(super) fn release<R: Reopen>(io: &mut R, lease: R::Lease) -> Receipt<R::Directory> {
    let independent = io.independent(&lease);
    io.relinquish(lease);
    match independent {
        Ok(mut directory) => {
            let result = cleanup(&mut directory);
            (Some(directory), result)
        }
        Err(e) => (None, ScratchRelease::Unexamined(e)),
    }
}
