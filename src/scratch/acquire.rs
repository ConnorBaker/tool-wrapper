//! Acquire the lock on the expected private directory before preparing its contents.

use super::prepare::{self, Entries};
use crate::file_identity::{FileIdentity, same_identity};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) struct Directory {
    pub identity: FileIdentity,
    pub uid: u32,
    pub mode: u32,
}

verus! {
    pub(super) struct Preparation<E> {
        pub initial: prepare::Contents,
        pub listing: prepare::Listing<E>,
        pub result: Result<(), E>,
    }

    pub(super) open spec fn prepared<E>(p: Preparation<E>, id: FileIdentity, name: Seq<u8>) -> bool {
        &&& p.listing.context.directory == id && p.listing.context.marker_name == name
        &&& prepare::history(p.initial, p.listing.contents, p.listing.removals, id, name)
        &&& p.result is Ok ==> p.listing.marker == prepare::Marker::Valid && p.listing.contents.dom().is_empty()
    }
}

proof_trait! {
    trait Acquire {
        spec {
            spec fn observed(&self, handle: Self::Handle) -> Directory;
            spec fn locked(&self) -> Option<Self::Handle>;
            spec fn binding(&self) -> Option<FileIdentity>;
            spec fn initial_contents(&self, h: Self::Handle) -> prepare::Contents;
            // Number of opens remaining until a stable binding or a terminal error.
            spec fn attempts(&self) -> nat;
        }
        type Handle;
        type Error;
        type Listing: Entries<Error = Self::Error>;

        fn open(&mut self) -> (result: Result<Option<Self::Handle>, Self::Error>) {
            ensures final(self).locked() is None,
                result is Ok ==> final(self).attempts() < old(self).attempts(),
        }

        fn metadata(&self, h: &Self::Handle) -> (result: Result<Directory, Self::Error>) {
            ensures result matches Ok(d) ==> d == self.observed(*h),
        }

        fn denied(&self) -> (error: Self::Error) {}

        fn lock(&mut self, h: &Self::Handle) -> (result: Result<(), Self::Error>) {
            requires old(self).locked() is None,
            ensures final(self).observed(*h) == old(self).observed(*h),
                result is Ok ==> final(self).locked() == Some(*h),
                final(self).attempts() <= old(self).attempts(),
        }

        fn path_identity(&self) -> (result: Result<Option<FileIdentity>, Self::Error>) {
            requires self.locked() is Some,
            ensures result matches Ok(binding) ==> binding == self.binding(),
        }

        fn invalid_marker(&self) -> (error: Self::Error) {}

        fn entries(&self, h: &Self::Handle, owner: u32, marker: &[u8]) -> (result: Result<Self::Listing, Self::Error>) {
            requires self.locked() == Some(*h),
                self.binding() == Some(self.observed(*h).identity), self.observed(*h).uid == owner,
                self.observed(*h).mode & 0o777 == 0o700, prepare::component(marker@),
            ensures result matches Ok(list) ==> list@.context.directory == self.observed(*h).identity &&
                list@.context.marker_name == marker@ && list@.context.owner == owner && list@.pending == list@.contents.dom() &&
                list@.contents == self.initial_contents(*h) && list@.removals.len() == 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(receipt)@ is None,
    ensures result matches Ok(h) ==> final(io).locked() == Some(h) && prepare::component(marker@)
        && final(io).binding() == Some(final(io).observed(h).identity)
        && final(io).observed(h).uid == owner && final(io).observed(h).mode & 0o777 == 0o700
        && (final(receipt)@ matches Some(p) && p.result is Ok && prepared(p, final(io).observed(h).identity, marker@)),
        final(receipt)@ matches Some(p) ==> prepared(p, p.listing.context.directory, marker@) &&
            match result { Ok(_) => p.result is Ok, Err(e) => p.result == Err(e) },
        !prepare::component(marker@) ==> result is Err && *final(io) == *old(io),
))]
pub(super) fn acquire<A: Acquire>(
    io: &mut A,
    owner: u32,
    marker: &[u8],
    // Record the completed listing even when cleanup ends in an error.
    #[cfg(verus_keep_ghost)] receipt: &mut Ghost<Option<Preparation<A::Error>>>,
) -> Result<A::Handle, A::Error> {
    if !prepare::marker_component(marker) {
        return Err(io.invalid_marker());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant prepare::component(marker@), receipt@ is None, decreases io.attempts()))]
    loop {
        let Some(dir) = io.open()? else {
            continue;
        };
        let metadata = io.metadata(&dir)?;
        if metadata.uid != owner || metadata.mode & 0o777 != 0o700 {
            return Err(io.denied());
        }
        io.lock(&dir)?;
        let Some(binding) = io.path_identity()? else {
            continue;
        };
        if same_identity(metadata.identity, binding) {
            let mut entries = io.entries(&dir, owner, marker)?;
            let result = prepare::prepare(&mut entries, marker, owner);
            proof! {
                *receipt = Ghost(Some(Preparation {
                    initial: io.initial_contents(dir), listing: entries@, result,
                }));
            }
            result?;
            return Ok(dir);
        }
    }
}
