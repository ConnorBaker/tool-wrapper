//! Acquire the lock on the expected private directory before preparing its contents.

use super::prepare::{self, Entries, ScratchFailure};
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
        pub result: Result<(), ScratchFailure<E>>,
    }

    pub(super) open spec fn prepared<E>(p: Preparation<E>, id: FileIdentity, name: Seq<u8>) -> bool {
        &&& p.listing.context.directory == id && p.listing.context.marker_name == name
        &&& prepare::history(p.initial, p.listing.contents, p.listing.removals, id, name)
        &&& p.result is Ok ==> p.listing.marker == prepare::Marker::Valid && p.listing.contents.dom().is_empty()
    }

    pub(super) open spec fn cuts(path: Seq<u8>, start: int, end: int) -> bool {
        &&& 0 <= start <= end <= path.len()
        &&& (end == 0 || path[end - 1] != b'/')
        &&& (start == 0 || path[start - 1] == b'/')
        &&& forall|i: int| end <= i < path.len() ==> #[trigger] path[i] == b'/'
        &&& forall|i: int| start <= i < end ==> #[trigger] path[i] != b'/'
    }

    proof fn unique(path: Seq<u8>, start: int, end: int, other_start: int, other_end: int)
        requires cuts(path,start,end), cuts(path,other_start,other_end),
        ensures (start,end) == (other_start,other_end),
    {
        if end > other_end { assert(path[end-1] == b'/'); }
        if other_end > end { assert(path[other_end-1] == b'/'); }
        if start > other_start { assert(path[start-1] != b'/'); }
        if other_start > start { assert(path[other_start-1] != b'/'); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Some(bytes) => exists|start: int, end: int| #[trigger] cuts(path@,start,end)
        && bytes@ == path@.take(end) && prepare::component(path@.subrange(start,end)),
    None => forall|start: int, end: int| #[trigger] cuts(path@,start,end) ==>
        !prepare::component(path@.subrange(start,end)),
},))]
pub(super) fn directory_entry(path: &[u8]) -> Option<&[u8]> {
    let mut end = path.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant end <= path.len(),
        forall|i: int| end <= i < path.len() ==> #[trigger] path@[i] == b'/', decreases end,))]
    while end > 0 && path[end - 1] == b'/' {
        end -= 1;
    }
    let mut start = end;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= end <= path.len(),
        forall|i: int| start <= i < end ==> #[trigger] path@[i] != b'/', decreases start,))]
    while start > 0 && path[start - 1] != b'/' {
        start -= 1;
    }
    let named = prepare::marker_component(&path[start..end]);
    proof! {
        assert(cuts(path@, start as int, end as int));
        if !named {
            assert forall|s: int, e: int| #[trigger] cuts(path@,s,e) implies
                !prepare::component(path@.subrange(s,e)) by {
                unique(path@, start as int, end as int, s, e);
            }
        }
    }
    if named { Some(&path[..end]) } else { None }
}

proof_trait! {
    trait Acquire: Sized {
        spec {
            spec fn anchor_reply(&self) -> Result<(),ScratchFailure<Self::Error>>;
            spec fn anchored(&self) -> bool;
            spec fn spelling(&self) -> Seq<u8>;
            spec fn anchor_path(&self) -> Seq<u8>;
            spec fn observed(&self, handle: Self::Handle) -> Directory;
            spec fn status(&self, handle:Self::Handle) -> Result<Directory,Self::Error>;
            spec fn lock_reply(&self, handle:Self::Handle) -> Result<(),Self::Error>;
            spec fn locked(&self) -> Option<Self::Handle>;
            spec fn binding(&self) -> Option<FileIdentity>;
            spec fn initial_contents(&self, h: Self::Handle) -> prepare::Contents;
            // Number of opens remaining until a stable binding or a terminal error.
            spec fn attempts(&self) -> nat;
        }
        type Handle;
        type Error;
        type Listing: Entries<Error = Self::Error>;

        fn anchor(&mut self) -> (r: Result<(),ScratchFailure<Self::Error>>) {
            ensures r == old(self).anchor_reply(), r is Ok ==> final(self).anchored() && final(self).spelling()==old(self).anchor_path(),
                r matches Err(e) ==> *final(self) == *old(self) && (e is InvalidDirectoryPath || e is Io),
        }

        fn open(&mut self) -> (result: Result<Option<Self::Handle>, Self::Error>) {
            requires old(self).anchored(),
            ensures final(self).anchored(), final(self).spelling()==old(self).spelling(), final(self).locked() is None,
                result is Ok ==> final(self).attempts() < old(self).attempts(),
        }

        fn metadata(&self, h: &Self::Handle) -> (result: Result<Directory, Self::Error>) {
            ensures result == self.status(*h), result matches Ok(d) ==> d == self.observed(*h),
        }

        fn lock(&mut self, h: &Self::Handle) -> (result: Result<(), Self::Error>) {
            requires old(self).locked() is None,
            ensures result == old(self).lock_reply(*h), final(self).anchored() == old(self).anchored(),
                final(self).spelling()==old(self).spelling(),
                result is Ok ==> final(self).locked() == Some(*h),
                final(self).attempts() <= old(self).attempts(),
        }

        fn path_identity(&self) -> (result: Result<Option<FileIdentity>, Self::Error>) {
            requires self.locked() is Some,
            ensures result matches Ok(binding) ==> binding == self.binding(),
        }

        fn entries(&self, h: &Self::Handle, owner: u32, marker: &[u8]) -> (result: Result<Self::Listing, Self::Error>) {
            requires self.locked() == Some(*h),
                self.binding() == Some(self.observed(*h).identity), self.observed(*h).uid == owner,
                self.observed(*h).mode & 0o777 == 0o700, prepare::component(marker@),
            ensures result matches Ok(list) ==> list.failed() is None && list@.context.directory == self.observed(*h).identity &&
                list@.context.marker_name == marker@ && list@.context.owner == owner && list@.selected is None &&
                list@.contents == self.initial_contents(*h) && list@.removals.len() == 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(permitted), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (directory.uid == owner && directory.mode & 0o777 == 0o700),
))]
pub(super) fn private(directory: &Directory, owner: u32) -> bool {
    directory.uid == owner && directory.mode & 0o777 == 0o700
}

// An unsafe observation refuses the directory immediately. The blocking
// call separates two independent status samples of the same handle.
verus! {
    spec fn admission<E>(before:Result<Directory,E>, lock:Result<(),E>, after:Result<Directory,E>, owner:u32)
        -> Result<Directory,ScratchFailure<E>> {
        match (before,lock,after) {
            (Err(e),_,_) => Err(ScratchFailure::Io(e)),
            (Ok(d),_,_) if !permitted(&d,owner) => Err(ScratchFailure::UnsafeDirectory),
            (_,Err(e),_) | (_,Ok(()),Err(e)) => Err(ScratchFailure::Io(e)),
            (_,_,Ok(d)) if !permitted(&d,owner) => Err(ScratchFailure::UnsafeDirectory),
            (_,_,Ok(d)) => Ok(d),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).anchored(), old(io).locked() is None,
    ensures r == admission(old(io).status(*dir),old(io).lock_reply(*dir),final(io).status(*dir),owner),
        final(io).anchored(), final(io).spelling()==old(io).spelling(), final(io).attempts() <= old(io).attempts(),
        r matches Ok(d) ==> final(io).locked() == Some(*dir) && d == final(io).observed(*dir) && permitted(&d,owner),
        r == Err(ScratchFailure::UnsafeDirectory) ==> !permitted(&final(io).observed(*dir),owner),
        !(old(io).status(*dir) matches Ok(d) && permitted(&d,owner)) ==> *final(io) == *old(io),
))]
fn lock_private<A: Acquire>(
    io: &mut A,
    dir: &A::Handle,
    owner: u32,
) -> Result<Directory, ScratchFailure<A::Error>> {
    if !private(&io.metadata(dir)?, owner) {
        return Err(ScratchFailure::UnsafeDirectory);
    }
    io.lock(dir)?;
    let metadata = io.metadata(dir)?;
    if !private(&metadata, owner) {
        return Err(ScratchFailure::UnsafeDirectory);
    }
    Ok(metadata)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(receipt)@ is None,
    ensures final(io).spelling() == if prepare::component(marker@) && old(io).anchor_reply() is Ok {
                old(io).anchor_path()
            } else {old(io).spelling()},
        result matches Ok(h) ==> final(io).anchored() && final(io).locked() == Some(h) && prepare::component(marker@)
        && final(io).binding() == Some(final(io).observed(h).identity)
        && final(io).observed(h).uid == owner && final(io).observed(h).mode & 0o777 == 0o700
        && (final(receipt)@ matches Some(p) && p.result is Ok && prepared(p, final(io).observed(h).identity, marker@)),
        final(receipt)@ matches Some(p) ==> prepared(p, p.listing.context.directory, marker@) &&
            match result { Ok(_) => p.result is Ok, Err(e) => p.result == Err(e) },
        (result == Err(ScratchFailure::InvalidMarkerName)) == !prepare::component(marker@),
        !prepare::component(marker@) ==> *final(io) == *old(io),
        old(io).anchor_reply() matches Err(e) ==> prepare::component(marker@) ==>
            result == Err(e) && *final(io) == *old(io) && final(receipt)@ is None,
        result == Err(ScratchFailure::InvalidDirectoryPath) ==>
            old(io).anchor_reply() == Err(ScratchFailure::InvalidDirectoryPath) && final(receipt)@ is None,
        result == Err(ScratchFailure::UnsafeDirectory) ==> exists|h:A::Handle| {
            let d = #[trigger] final(io).observed(h);
            d.uid != owner || d.mode & 0o777 != 0o700
        },
        result == Err(ScratchFailure::InvalidMarker) || result == Err(ScratchFailure::UnmarkedContents)
            ==> final(receipt)@ is Some,
))]
pub(super) fn acquire<A: Acquire>(
    io: &mut A,
    owner: u32,
    marker: &[u8],
    // Record the completed listing even when cleanup ends in an error.
    #[cfg(verus_keep_ghost)] receipt: &mut Ghost<Option<Preparation<A::Error>>>,
) -> Result<A::Handle, ScratchFailure<A::Error>> {
    if !prepare::marker_component(marker) {
        return Err(ScratchFailure::InvalidMarkerName);
    }
    io.anchor()?;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(io).anchor_reply() is Ok, io.anchored(), io.spelling()==old(io).anchor_path(), prepare::component(marker@), receipt@ is None, decreases io.attempts()))]
    loop {
        let Some(dir) = io.open()? else {
            continue;
        };
        let metadata = lock_private(io, &dir, owner)?;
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
