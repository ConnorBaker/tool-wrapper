//! Prepare a locked scratch directory from its marker and enumerated names.

#[cfg(verus_keep_ghost)]
use super::cleanup::{Tree, pruned};
#[cfg(verus_keep_ghost)]
use crate::file_identity::FileIdentity;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Why acquisition of the requested scratch directory failed.
#[derive(Debug)]
pub enum ScratchFailure<E = std::io::Error> {
    /// The marker name was not a single ordinary pathname component.
    InvalidMarkerName,
    /// The requested directory path had no final ordinary component.
    InvalidDirectoryPath,
    /// The opened directory had the wrong owner or permissions.
    UnsafeDirectory,
    /// An existing marker had the wrong type, owner, link count or size.
    InvalidMarker,
    /// An unmarked directory already contained entries.
    UnmarkedContents,
    /// An operating-system operation failed, possibly during recursive cleanup.
    Io(E),
}

impl<E> ScratchFailure<E> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures match (self, r) {
        (Self::InvalidMarkerName, Ok(text)) => text@ == "invalid marker name"@,
        (Self::InvalidDirectoryPath, Ok(text)) => text@ == "scratch path must name a directory entry"@,
        (Self::UnsafeDirectory, Ok(text)) => text@ == "not a private directory owned by the caller"@,
        (Self::InvalidMarker, Ok(text)) => text@ == "invalid scratch marker"@,
        (Self::UnmarkedContents, Ok(text)) => text@ == "contains files but has no scratch marker"@,
        (Self::Io(cause), Err(error)) => *cause == *error,
        _ => false,
    },))]
    pub(super) fn presentation(&self) -> Result<&'static str, &E> {
        Ok(match self {
            Self::InvalidMarkerName => "invalid marker name",
            Self::InvalidDirectoryPath => "scratch path must name a directory entry",
            Self::UnsafeDirectory => "not a private directory owned by the caller",
            Self::InvalidMarker => "invalid scratch marker",
            Self::UnmarkedContents => "contains files but has no scratch marker",
            Self::Io(error) => return Err(error),
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> From<E> for ScratchFailure<E> {
    fn from(error: E) -> Self {
        Self::Io(error)
    }
}

pub(super) enum Marker {
    Valid,
    Missing,
    Invalid,
}

#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub(super) struct MarkerFile {
    pub regular: bool,
    pub uid: u32,
    pub links: u64,
    pub size: u64,
}

verus! {
    impl<E> vstd::std_specs::convert::FromSpecImpl<E> for ScratchFailure<E> {
        open spec fn obeys_from_spec() -> bool { true }
        open spec fn from_spec(error: E) -> Self { Self::Io(error) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(classification), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == classification(stat, owner), (r is Missing) == (stat is None),
        (r is Valid) == (stat matches Some(m) && m.regular && (m.uid,m.links,m.size) == (owner,1u64,0u64)),
))]
pub(super) fn classify(stat: Option<MarkerFile>, owner: u32) -> Marker {
    match stat {
        None => Marker::Missing,
        Some(m) if m.regular && m.uid == owner && m.links == 1 && m.size == 0 => Marker::Valid,
        Some(_) => Marker::Invalid,
    }
}

verus! {
    #[verus::trusted]
    pub open spec fn component(name: Seq<u8>) -> bool {
        name.len() > 0 && !name.contains(b'/') && !name.contains(0u8) && !(name.len() == 1 && name[0] == b'.') &&
            !(name.len() == 2 && name[0] == b'.' && name[1] == b'.')
    }

    pub(super) struct Node {
        pub directory: bool,
        // Relative paths below this top-level entry in a stable tree with
        // disjoint subtrees. Other aliases and inode metadata are outside this view.
        pub descendants: Tree,
    }
    pub(super) type Contents = Map<Seq<u8>, Node>;

    pub(super) struct DirectoryContext {
        pub directory: FileIdentity, pub owner: u32, pub marker_name: Seq<u8>,
    }

    pub(super) struct Removal<E> {
        pub parent: FileIdentity,
        pub name: Seq<u8>,
        pub recursive: bool,
        pub result: Result<(), E>,
    }

    pub(super) open spec fn confined<E>(e: Removal<E>, original: Node, after: Contents) -> bool {
        &&& e.recursive == original.directory
        &&& after.contains_key(e.name) ==> {
            let surviving = after[e.name];
            if original.directory {
                surviving.directory && pruned(original.descendants,Some(surviving.descendants),e.result)
            } else { e.result is Err && surviving == original }
        }
    }

    // Every successful operation removes its entry. Only the final attempt can
    // fail, and its effects are confined to descendants of that selected name.
    pub(super) open spec fn history<E>(initial: Contents, current: Contents, log: Seq<Removal<E>>,
        parent: FileIdentity, marker: Seq<u8>) -> bool
        decreases log.len(),
    {
        if log.len() == 0 { current == initial } else {
            let e = log.last();
            // Earlier successful removals leave this original entry untouched.
            let original = initial[e.name];
            &&& e.parent == parent && component(e.name) && e.name != marker
            &&& initial.contains_key(e.name) && confined(e,original,current)
            &&& log.len() > 1 ==> log[log.len()-2].result is Ok
            &&& history(initial, current.insert(e.name,original), log.drop_last(), parent, marker)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == component(name@),))]
pub(super) fn marker_component(name: &[u8]) -> bool {
    !name.is_empty()
        && !name.contains(&b'/')
        && !name.contains(&0)
        && !matches!(name, [b'.'] | [b'.', b'.'])
}

verus! {
    pub(super) struct Listing<E> {
        pub context: DirectoryContext,
        pub marker: Marker,
        // A cursor selects one existing non-marker entry for inspection or removal.
        pub contents: Contents,
        pub selected: Option<Seq<u8>>,
        pub remaining: nat,
        pub removals: Seq<Removal<E>>,
    }

    pub(super) open spec fn allowed<E>(io: Listing<E>, parent: FileIdentity, name: Seq<u8>, recursive: bool) -> bool {
        &&& parent == io.context.directory && io.marker == Marker::Valid && name != io.context.marker_name
        &&& io.selected == Some(name) && io.contents.contains_key(name) && io.contents[name].directory == recursive
    }

    pub(super) open spec fn removed<E>(io: Listing<E>, after: Listing<E>, parent: FileIdentity, name: Seq<u8>,
        recursive: bool, result: Result<(),E>) -> bool {
        let event = Removal { parent, name, recursive, result };
        &&& confined(event,io.contents[name],after.contents)
        &&& io.contents == after.contents.insert(name,io.contents[name])
        &&& after == (Listing { contents: after.contents, selected: None, removals: io.removals.push(event), ..io })
    }
}

pub(super) type NextEntry<K, E> = Result<Option<(K, Vec<u8>)>, E>;

proof_trait! {
    trait Entries: Sized {
        spec {
            spec fn view(&self) -> Listing<Self::Error>;
            spec fn connected(&self) -> bool;
            type Cursor;
            spec fn cursor(&self) -> Self::Cursor;
            spec fn selected_key(&self, key:Self::Key) -> bool;
            spec fn parent(key: Self::Key) -> FileIdentity;
            spec fn name(key: Self::Key) -> Seq<u8>;
            // The first failed primitive ends preparation. Previous removals remain visible.
            spec fn failed(&self) -> Option<Self::Error>;
        }
        type Key;
        type Error;
        fn inspect(&mut self, name: &[u8]) -> (r: Result<Option<MarkerFile>,Self::Error>) {
            requires old(self).connected(), old(self).failed() is None, name@ == old(self)@.context.marker_name,
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self)@ == old(self)@, final(self).failed() == r.err(),
                r matches Ok(stat) ==> classification(stat, old(self)@.context.owner) == old(self)@.marker,
        }
        fn next(&mut self) -> (r: NextEntry<Self::Key, Self::Error>) {
            requires old(self).connected(), old(self).failed() is None, old(self)@.selected is None,
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).failed() == r.err(), final(self)@ == (Listing { selected: final(self)@.selected, remaining: final(self)@.remaining, ..old(self)@ }),
                match r {
                    Err(_) => final(self)@.selected is None,
                    Ok(None) => final(self)@.selected is None && old(self)@.contents.dom().is_empty(),
                    Ok(Some((key,bytes))) => {
                        let name = bytes@;
                        &&& final(self)@.remaining < old(self)@.remaining
                        &&& Self::parent(key) == old(self)@.context.directory && Self::name(key) == name && component(name)
                        &&& if name == old(self)@.context.marker_name {
                            old(self)@.marker != Marker::Missing && final(self)@.selected is None
                        } else { old(self)@.contents.contains_key(name) && final(self)@.selected == Some(name) && final(self).selected_key(key) }
                    },
                },
        }
        fn is_directory(&mut self, key: &Self::Key) -> (r: Result<bool,Self::Error>) {
            requires old(self).connected(), old(self).failed() is None, Self::parent(*key) == old(self)@.context.directory, old(self)@.contents.contains_key(Self::name(*key)),
                old(self)@.selected == Some(Self::name(*key)), old(self).selected_key(*key),
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).selected_key(*key), final(self)@ == old(self)@, final(self).failed() == r.err(), r matches Ok(b) ==> b == old(self)@.contents[Self::name(*key)].directory,
        }
        fn remove(&mut self, key: Self::Key, recursive: bool) -> (r: Result<(),Self::Error>) {
            requires old(self).connected(), old(self).failed() is None, allowed(old(self)@, Self::parent(key), Self::name(key), recursive), old(self).selected_key(key),
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).failed() == r.err(), removed(old(self)@, final(self)@, Self::parent(key), Self::name(key), recursive, r),
        }
        fn create(&mut self, name: &[u8]) -> (r: Result<MarkerFile,Self::Error>) {
            requires old(self).connected(), old(self).failed() is None, name@ == old(self)@.context.marker_name, old(self)@.marker == Marker::Missing, old(self)@.contents.dom().is_empty(),
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).failed() == r.err(), final(self)@.contents == old(self)@.contents, final(self)@.removals == old(self)@.removals,
                final(self)@.context == old(self)@.context,
                r matches Ok(stat) ==> final(self)@.marker == classification(Some(stat),old(self)@.context.owner),
        }
    }
}

verus! {
    pub(super) open spec fn prepared<E>(before: Listing<E>, after: Listing<E>, r: Result<(), ScratchFailure<E>>) -> bool {
        &&& after.context == before.context
        &&& history(before.contents, after.contents, after.removals, before.context.directory, before.context.marker_name)
        &&& after.removals.len() > 0 && after.removals.last().result is Err
            ==> r == Err(ScratchFailure::Io(after.removals.last().result->Err_0))
        &&& r is Ok ==> after.marker == Marker::Valid && after.contents.dom().is_empty()
        &&& r == Err(ScratchFailure::InvalidMarker) ==> before.marker == Marker::Invalid ||
            (before.marker == Marker::Missing && before.contents.dom().is_empty() && after.marker == Marker::Invalid)
        &&& r == Err(ScratchFailure::UnmarkedContents) ==> before.marker == Marker::Missing && !before.contents.dom().is_empty()
        &&& r != Err(ScratchFailure::InvalidMarkerName) && r != Err(ScratchFailure::InvalidDirectoryPath)
            && r != Err(ScratchFailure::UnsafeDirectory)
        &&& before.marker == Marker::Valid ==> after.marker == Marker::Valid
        &&& before.marker == Marker::Invalid || (before.marker == Marker::Missing && !before.contents.dom().is_empty()) ==>
            after.contents == before.contents && after.marker == before.marker && r is Err
        &&& before.marker != Marker::Valid ==> after.removals.len()==0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).connected(), old(io).failed() is None, old(io)@.context.owner == owner, old(io)@.selected is None, old(io)@.context.marker_name == marker@,
        component(marker@), old(io)@.removals.len() == 0,
    ensures final(io).connected(), final(io).cursor()==old(io).cursor(), final(io).failed() == match r {Err(ScratchFailure::Io(e)) => Some(e), _ => None},
        prepared(old(io)@,final(io)@,r),
))]
pub(super) fn prepare<A: Entries>(
    io: &mut A,
    marker: &[u8],
    owner: u32,
) -> Result<(), ScratchFailure<A::Error>> {
    match classify(io.inspect(marker)?, owner) {
        Marker::Invalid => Err(ScratchFailure::InvalidMarker),
        Marker::Missing => {
            if io.next()?.is_some() {
                return Err(ScratchFailure::UnmarkedContents);
            }
            let created = io.create(marker)?;
            match classify(Some(created), owner) {
                Marker::Valid => Ok(()),
                _ => Err(ScratchFailure::InvalidMarker),
            }
        }
        Marker::Valid =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant io.connected(), io.cursor()==old(io).cursor(), io.failed() is None, old(io)@.marker == Marker::Valid, io@.marker == Marker::Valid,
                    io@.contents.submap_of(old(io)@.contents), io@.selected is None, io@.context == old(io)@.context, marker@ == io@.context.marker_name,
                    history(old(io)@.contents, io@.contents, io@.removals, io@.context.directory, marker@),
                    io@.removals.len() > 0 ==> io@.removals.last().result is Ok,
                decreases io@.remaining,
            ))]
            loop {
                let Some((key, name)) = io.next()? else {
                    return Ok(());
                };
                if name.as_slice() == marker {
                    proof! { assert(name@ == marker@); }
                    continue;
                }
                proof_decl! { let ghost previous = io@; }
                let recursive = io.is_directory(&key)?;
                let result = io.remove(key, recursive);
                proof! {
                    assert(io@.removals.drop_last() =~= previous.removals);
                    assert(old(io)@.contents.dom().contains(name@));
                    assert(history(old(io)@.contents, io@.contents, io@.removals, io@.context.directory, marker@));
                }
                result?;
                proof! {
                    vstd::map_lib::lemma_submap_of_trans(io@.contents,previous.contents,old(io)@.contents);
                }
            }
        }
    }
}
