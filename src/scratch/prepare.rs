//! Prepare a locked scratch directory from its marker and enumerated names.

#[cfg(not(verus_keep_ghost))]
use super::cursor;
#[cfg(verus_keep_ghost)]
use crate::{file_identity::FileIdentity, scratch_cursor as cursor, std_path::spelling};
#[cfg(verus_keep_ghost)]
use crate::{
    native_unlink::{Entries as Bindings, Name},
    scratch_lease::{
        CoordinateScope,
        traversal::{inside, inside_submap, raw_outside},
    },
};
use std::{
    fs::{Metadata, ReadDir},
    io,
    os::unix::{ffi::OsStringExt, fs::MetadataExt},
    path::Path,
};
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

verus! {
    impl<E> vstd::std_specs::convert::FromSpecImpl<E> for ScratchFailure<E> {
        open spec fn obeys_from_spec() -> bool { true }
        open spec fn from_spec(error: E) -> Self { Self::Io(error) }
    }
}

verus! {
    pub(super) open spec fn recognized(marker:Option<Metadata>, owner:u32) -> bool {
        marker matches Some(m) && ({
            let s=crate::file_identity::metadata::metadata_fields(&m);
            crate::native_metadata::regular(&s) && (s.uid,s.links,s.size)==(owner,1u64,0u64)
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if recognized(Some(*m),owner) { Ok(()) } else { Err(ScratchFailure::InvalidMarker) },
))]
fn validate(m: &Metadata, owner: u32) -> Result<(), ScratchFailure> {
    if m.is_file() && m.uid() == owner && m.nlink() == 1 && m.len() == 0 {
        Ok(())
    } else {
        Err(ScratchFailure::InvalidMarker)
    }
}

verus! {
    #[verus::trusted]
    pub open spec fn component(name: Seq<u8>) -> bool {
        name.len() > 0 && !name.contains(b'/') && !name.contains(0u8) && !(name.len() == 1 && name[0] == b'.') &&
            !(name.len() == 2 && name[0] == b'.' && name[1] == b'.')
    }

    #[verus::trusted]
    pub(super) struct DirectoryContext {
        pub directory: FileIdentity,
        pub parent: nat,
        pub coordinates: CoordinateScope,
        pub owner: u32,
        pub marker_name: Seq<u8>,
    }

    #[verus::trusted]
    pub(super) struct Removal<E> {
        pub name: Seq<u8>,
        pub result: Result<(), E>,
    }

    pub(super) open spec fn directory(place: DirectoryContext, frame: Bindings, name: Seq<u8>) -> bool {
        place.coordinates.directories.contains(frame[(place.parent,name)])
    }

    pub(super) open spec fn covers(place:DirectoryContext,frame:Bindings,name:Seq<u8>,key:Name) -> bool {
        let root=(place.parent,name);
        root==key || (directory(place,frame,name) && inside(place.coordinates,frame,root,key))
    }

    #[verus::trusted]
    pub(super) open spec fn confined<E>(
        scope: CoordinateScope, root: Name, recursive: bool, before: Bindings, after: Bindings, reply: Result<(),E>,
    ) -> bool {
        &&& after.submap_of(before)
        &&& reply is Ok ==> !after.contains_key(root)
        &&& if recursive { raw_outside(scope,after,root) == raw_outside(scope,before,root) }
            else { after.remove(root) == before.remove(root) }
    }

    pub(super) open spec fn only_marker(place: DirectoryContext, frame: Bindings) -> bool {
        forall|key:Name| key.0 == place.parent && #[trigger] frame.contains_key(key) ==> key.1 == place.marker_name
    }

    // The authorizing roots come from the reached removals. Namespace changes
    // outside those roots, including unprojected bindings, are forbidden.
    pub(super) open spec fn history<E>(
        place: DirectoryContext, initial: Bindings, current: Bindings, log: Seq<Removal<E>>,
    ) -> bool {
        &&& current.submap_of(initial)
        &&& forall|i:int| 0 <= i < log.len() ==> {
            let e = #[trigger] log[i];
            &&& e.name != place.marker_name && component(e.name)
            &&& initial.contains_key((place.parent,e.name))
            &&& e.result is Ok ==> !current.contains_key((place.parent,e.name))
            &&& e.result is Err ==> i == log.len() - 1
        }
        &&& forall|key:Name| #[trigger] current.get(key) != initial.get(key) ==>
            exists|e:Removal<E>| #[trigger] log.contains(e) && covers(place,initial,e.name,key)
    }

    proof fn extend<E>(place: DirectoryContext, initial: Bindings, current: Bindings, after: Bindings,
        log: Seq<Removal<E>>, event: Removal<E>)
        requires history(place,initial,current,log), component(event.name), event.name != place.marker_name,
            current.contains_key((place.parent,event.name)),
            log.len() > 0 ==> log.last().result is Ok,
            confined(place.coordinates,(place.parent,event.name),directory(place,current,event.name),current,after,event.result),
        ensures history(place,initial,after,log.push(event)),
    {
        vstd::map_lib::lemma_submap_of_trans(after,current,initial);
        let root:Name=(place.parent,event.name);
        assert(initial.dom().contains(root));
        assert(current[root]==initial[root]);
        assert forall|key:Name| #[trigger] after.get(key)!=initial.get(key)
            implies exists|e:Removal<E>| #[trigger] log.push(event).contains(e) && covers(place,initial,e.name,key) by {
            if after.get(key)!=current.get(key) {
                if key!=root {
                    assert(after.remove(root).get(key)!=current.remove(root).get(key));
                    if !inside(place.coordinates,current,root,key) {
                        assert(raw_outside(place.coordinates,current,root).get(key)==current.get(key));
                        assert(raw_outside(place.coordinates,after,root).get(key)!=current.get(key));
                    }
                    inside_submap(place.coordinates,current,initial,root,key);
                }
                assert(log.push(event)[log.len() as int] == event);
                assert(log.push(event).contains(event));
                assert(covers(place,initial,event.name,key));
            } else {
                let old_event=choose|e:Removal<E>| #[trigger] log.contains(e) && covers(place,initial,e.name,key);
                let i=choose|i:int| 0<=i<log.len() && log[i]==old_event;
                assert(log.push(event)[i]==old_event);
                assert(log.push(event).contains(old_event));
            }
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
    #[verus::trusted]
    pub(super) struct Listing {
        pub context: DirectoryContext,
        pub root: Seq<u8>,
        pub marker: Option<Metadata>,
        pub failed: Option<io::Error>,
        pub frame: Bindings,
        pub removals: Seq<Removal<io::Error>>,
    }

    // The external listing obligation refers to the installed iterator.
    // Advancing past a child is valid only in the namespace after its removal.
    pub(super) closed spec fn readable(stream:&ReadDir, place:DirectoryContext, frame:Bindings) -> bool
        decreases cursor::left(stream),
    {
        forall|after:ReadDir,reply| #[trigger] cursor::observed_next(stream,&after,reply) ==> match reply {
            None => only_marker(place,frame),
            Some(Err(_)) => true,
            Some(Ok(entry)) => {
                let name = cursor::entry_name(&entry);
                let root = (place.parent,name);
                let recursive = directory(place,frame,name);
                &&& cursor::left(&after) < cursor::left(stream)
                &&& frame.contains_key(root)
                &&& if name == place.marker_name { readable(&after,place,frame) }
                    else {
                        &&& recursive == cursor::directory_entry(&entry)
                        &&& forall|remaining:Bindings| #[trigger] confined::<io::Error>(
                            place.coordinates,root,recursive,frame,remaining,Ok(()))
                            ==> readable(&after,place,remaining)
                    }
            },
        }
    }

    pub(super) open spec fn opened(stream:&ReadDir, path:Seq<u8>, list:Listing,
        sample:io::Result<Option<Metadata>>, owner:u32, marker:Seq<u8>) -> bool {
        let place=list.context;
        &&& place.owner==owner && place.marker_name==marker && component(marker)
        &&& list.marker==match sample {Ok(m)=>m, Err(_)=>None}
        &&& list.removals.len()==0 && list.failed==sample.err()
        &&& list.root==path && cursor::origin(stream)==path && readable(stream,place,list.frame)
        &&& sample matches Ok(stat) ==> (stat is Some) == list.frame.contains_key((place.parent,marker))
    }

    pub(super) open spec fn prepared(list:Listing, initial:Bindings, r:Result<(),ScratchFailure>) -> bool {
        let Listing {context:place,marker,frame:final_frame,removals,failed,..}=list;
        let mark:Name=(place.parent,place.marker_name);
        &&& failed==match r { Err(ScratchFailure::Io(e))=>Some(e), _=>None }
        &&& r is Ok ==> recognized(marker,place.owner) && only_marker(place,final_frame)
        &&& (r==Err(ScratchFailure::InvalidMarker)) == (marker is Some && !recognized(marker,place.owner))
        &&& r==Err(ScratchFailure::UnmarkedContents) ==> !initial.contains_key(mark) && !only_marker(place,initial)
        &&& r != Err(ScratchFailure::InvalidMarkerName) && r != Err(ScratchFailure::InvalidDirectoryPath)
            && r != Err(ScratchFailure::UnsafeDirectory)
        &&& if initial.contains_key(mark) {
            &&& history(place,initial,final_frame,removals)
            &&& !recognized(marker,place.owner) ==> final_frame==initial && removals.len()==0
            &&& removals.len()>0 && removals.last().result is Err
                ==> r==Err(ScratchFailure::Io(removals.last().result->Err_0))
        } else {
            &&& removals.len()==0 && final_frame.remove(mark)==initial.remove(mark)
            &&& !only_marker(place,initial) ==> final_frame==initial
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires opened(old(entries), old(state)@.root, old(state)@, sample, owner, marker@),
        spelling(path) == crate::unix_path::prefix(old(state)@.root)+marker@,
    ensures cursor::origin(final(entries))==old(state)@.root, final(state)@.context==old(state)@.context,
        final(state)@.root == old(state)@.root,
        prepared(final(state)@,old(state)@.frame,r),
        sample matches Ok(Some(m)) ==> final(state)@.marker == Some(m),
))]
pub(super) fn prepare(
    #[cfg(verus_keep_ghost)] state: &mut Ghost<Listing>,
    entries: &mut ReadDir,
    path: &Path,
    sample: io::Result<Option<Metadata>>,
    marker: &[u8],
    owner: u32,
) -> Result<(), ScratchFailure> {
    proof! { reveal_with_fuel(readable,1); }
    let Some(existing) = sample? else {
        if let Some(entry) = <ReadDir as Iterator>::next(entries) {
            proof! { *state = Ghost(Listing { failed:entry.err(), ..state@ }); }
            entry?;
            return Err(ScratchFailure::UnmarkedContents);
        }
        let created = with_actor!(state, cursor::create(path));
        proof! {
            assert(only_marker(state@.context,state@.frame)) by {
                let key=(state@.context.parent,marker@);
                assert forall|k:Name| k.0==key.0 && #[trigger] state@.frame.contains_key(k) implies k.1==marker@ by {
                    if k!=key {assert(state@.frame.remove(key).contains_key(k));}
                }
            }
            *state = Ghost(Listing { failed:created.err(), ..state@ });
        }
        let observed = created?;
        proof! { *state = Ghost(Listing { marker:Some(observed), ..state@ }); }
        return validate(&observed, owner);
    };
    validate(&existing, owner)?;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            state@.context == old(state)@.context, marker@ == state@.context.marker_name,
            sample==Ok(Some(existing)), state@.marker == Some(existing), recognized(state@.marker,state@.context.owner),
            state@.failed is None, state@.root==old(state)@.root,
            old(state)@.frame.contains_key((state@.context.parent,marker@)),
            cursor::origin(entries)==old(state)@.root, readable(entries,state@.context,state@.frame),
            history(state@.context,old(state)@.frame,state@.frame,state@.removals),
            state@.removals.len() > 0 ==> state@.removals.last().result is Ok,
        decreases cursor::left(entries),
    ))]
    loop {
        proof! { reveal_with_fuel(readable,1); }
        let Some(next) = <ReadDir as Iterator>::next(entries) else {
            return Ok(());
        };
        proof! { *state = Ghost(Listing { failed:next.err(), ..state@ }); }
        let entry = next?;
        let name = entry.file_name().into_vec();
        if name.as_slice() == marker {
            proof! { assert(name@ == marker@); }
            continue;
        }
        proof_decl! { let ghost previous = state@; }
        let result = with_actor!(state, cursor::clear(entry));
        proof! {
            if state@ != previous {
                extend(state@.context,old(state)@.frame,previous.frame,state@.frame,previous.removals,
                    Removal{name:name@,result});
            }
            *state = Ghost(Listing { failed:result.err(), ..state@ });
        }
        result?;
    }
}
