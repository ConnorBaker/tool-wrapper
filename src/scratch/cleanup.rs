//! Reopen the leased directory and check its current pathname before recursive removal.

use crate::file_identity::FileIdentity;

#[cfg(verus_keep_ghost)]
use {
    crate::trace::{Trace, consume, end, event, start},
    vstd::prelude::*,
};

verus! {
    pub(super) type Tree = Set<Seq<Seq<u8>>>;

    pub(super) enum Event<E> {
        Lock(bool),
        Opened(Option<FileIdentity>),
        Binding(Option<FileIdentity>),
        Remove(FileIdentity, Tree, Option<Tree>, Result<(), E>),
    }

    pub(super) open spec fn completed<E>(log: Seq<Event<E>>, id: FileIdentity, result: Result<(),E>) -> bool {
        let t = start(log,result);
        let skipped = |tail: Trace<Event<E>,E>| tail.events.len() == 0 && tail.result is Ok;
        event(t) matches Event::Lock(held) && consume(t, |t| if !held { skipped(t) } else {
            event(t) matches Event::Opened(opened) && consume(t, |t| match opened {
                None => skipped(t),
                Some(opened) => opened == id && (event(t) matches Event::Binding(binding) &&
                    consume(t, |t| if binding != Some(opened) { skipped(t) }
                    else {
                        event(t) matches Event::Remove(target,before,after,reply) && target == opened &&
                        consume(t, |tail| end(tail,reply)) && match reply {
                            Ok(()) => after is None,
                            Err(_) => after matches Some(tree) ==> tree.subset_of(before),
                        }
                    })),
            })
        })
    }
}

proof_trait! {
    trait Cleanup {
        spec {
            spec fn directory(&self) -> FileIdentity;
            spec fn locked(&self) -> bool;
            spec fn inherited_lease(&self) -> bool;
            spec fn binding(&self) -> Option<FileIdentity>;
            spec fn descendants(&self) -> Option<Tree>;
            spec fn log(&self) -> Seq<Event<Self::Error>>;
        }
        type Error;

        fn try_lock(&mut self) -> (ok: bool) {
            requires !old(self).locked(), old(self).log().len() == 0,
            ensures final(self).locked() == ok, final(self).log() == old(self).log().push(Event::Lock(ok)),
                final(self).directory() == old(self).directory(),
                ok ==> !final(self).inherited_lease(),
        }

        fn opened_identity(&mut self) -> (id: Option<FileIdentity>) {
            requires old(self).locked(),
            ensures id matches Some(identity) ==> identity == old(self).directory(),
                final(self).locked(), final(self).inherited_lease() == old(self).inherited_lease(),
                final(self).directory() == old(self).directory(), final(self).log() == old(self).log().push(Event::Opened(id)),
        }

        fn path_identity(&mut self) -> (id: Option<FileIdentity>) {
            requires old(self).locked(),
            ensures id is Some ==> id == final(self).binding(),
                final(self).locked(), final(self).inherited_lease() == old(self).inherited_lease(),
                final(self).directory() == old(self).directory(), final(self).log() == old(self).log().push(Event::Binding(id)),
                id == Some(final(self).directory()) ==> final(self).descendants() is Some,
        }

        // Callers keep pathname bindings stable between lstat and removal and
        // throughout recursion. Linux supplies the observed removal outcome.
        fn remove(&mut self) -> (result: Result<(), Self::Error>) {
            requires old(self).locked(), !old(self).inherited_lease(), old(self).descendants() is Some,
                old(self).binding() == Some(old(self).directory()),
            ensures final(self).locked(), !final(self).inherited_lease(), final(self).directory() == old(self).directory(),
                final(self).log() == old(self).log().push(Event::Remove(old(self).directory(),
                    old(self).descendants()->Some_0, final(self).descendants(), result)),
                result is Ok ==> final(self).descendants() is None,
                final(self).descendants() matches Some(tree) ==> tree.subset_of(old(self).descendants()->Some_0),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires !old(io).locked(), old(io).log().len() == 0,
    ensures final(io).directory() == old(io).directory(), completed(final(io).log(), old(io).directory(), result),
        final(io).log().len() == 4 ==> final(io).locked() && !final(io).inherited_lease(),
))]
pub(super) fn cleanup<C: Cleanup>(io: &mut C) -> Result<(), C::Error> {
    if !io.try_lock() {
        return Ok(());
    }
    let Some(opened) = io.opened_identity() else {
        return Ok(());
    };
    if io.path_identity() == Some(opened) {
        return io.remove();
    }
    Ok(())
}

verus! {
    pub(super) enum LeasePhase {
        Held,
        Reopened(FileIdentity, bool),
        Released(FileIdentity, bool),
    }
}

proof_trait! {
    trait Reopen {
        spec {
            spec fn identity(lease: Self::Lease) -> FileIdentity;
            spec fn phase(&self) -> LeasePhase;
        }
        type Lease;
        type Directory: Cleanup;

        // openat(lease, ".", ...) yields an independent open file description.
        fn independent(&mut self, lease: &Self::Lease) -> (r: Option<Self::Directory>) {
            requires old(self).phase() is Held,
            ensures final(self).phase() == LeasePhase::Reopened(Self::identity(*lease), r is Some),
                r matches Some(d) ==> d.directory() == Self::identity(*lease) && d.log().len() == 0 && !d.locked(),
        }
        fn relinquish(&mut self, lease: Self::Lease) -> (r: ()) {
            requires old(self).phase() matches LeasePhase::Reopened(id, _) && id == Self::identity(lease),
            ensures final(self).phase() == LeasePhase::Released(Self::identity(lease), old(self).phase()->Reopened_1),
        }
    }
}

pub(super) type CleanupResult<C> = (C, Result<(), <C as Cleanup>::Error>);

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).phase() is Held,
    ensures final(io).phase() == LeasePhase::Released(R::identity(lease), r is Some),
        r matches Some((dir, result)) ==> dir.directory() == R::identity(lease)
            && completed(dir.log(), R::identity(lease), result),
))]
pub(super) fn release<R: Reopen>(
    io: &mut R,
    lease: R::Lease,
) -> Option<CleanupResult<R::Directory>> {
    let independent = io.independent(&lease);
    io.relinquish(lease);
    let mut directory = independent?;
    let result = cleanup(&mut directory);
    Some((directory, result))
}
