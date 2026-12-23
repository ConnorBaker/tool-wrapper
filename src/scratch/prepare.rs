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
use std::{fs::ReadDir, io, path::Path};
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

    #[verus::trusted]
    pub(super) struct DirectoryContext {
        pub directory: FileIdentity,
        pub parent: nat,
        pub coordinates: CoordinateScope,
        pub owner: u32,
        pub marker_name: Seq<u8>,
    }

    pub(super) struct Removal<E> {
        pub name: Seq<u8>,
        pub result: Result<(), E>,
    }

    pub(super) open spec fn directory(place: DirectoryContext, frame: Bindings, name: Seq<u8>) -> bool {
        place.coordinates.directories.contains(frame[(place.parent,name)])
    }

    #[verus::trusted]
    pub(super) open spec fn covers(scope: CoordinateScope, frame: Bindings, root: Name, recursive: bool, key: Name) -> bool {
        root == key || (recursive && inside(scope,frame,root,key))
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
            exists|i:int| 0 <= i < log.len() && {
                let name = #[trigger] log[i].name;
                covers(place.coordinates,initial,(place.parent,name),directory(place,initial,name),key)
            }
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
        assert(current[root] == initial[root]);
        assert forall|key:Name| #[trigger] after.get(key) != initial.get(key)
            implies exists|i:int| 0 <= i < log.len()+1 && {
                let name = #[trigger] log.push(event)[i].name;
                covers(place.coordinates,initial,(place.parent,name),directory(place,initial,name),key)
            } by {
            if after.get(key) == current.get(key) {
                let i = choose|i:int| 0 <= i < log.len() && {
                    let name = #[trigger] log[i].name;
                    covers(place.coordinates,initial,(place.parent,name),directory(place,initial,name),key)
                };
                assert(log.push(event)[i] == log[i]);
            } else {
                let recursive = directory(place,current,event.name);
                if key != root {
                    if !recursive {
                        assert(after.remove(root).get(key) != current.remove(root).get(key));
                    }
                    if !inside(place.coordinates,current,root,key) {
                        let outside=raw_outside(place.coordinates,current,root);
                        assert(current.dom().contains(key));
                        assert(outside.get(key)==current.get(key));
                        assert(raw_outside(place.coordinates,after,root).get(key)!=current.get(key));
                        assert(false);
                    }
                    inside_submap(place.coordinates,current,initial,root,key);
                }
                assert(log.push(event)[log.len() as int] == event);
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
    pub(super) struct Listing {
        pub context: DirectoryContext,
        pub root: Seq<u8>,
        pub marker: Option<Marker>,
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
        sample:io::Result<Option<MarkerFile>>, owner:u32, marker:Seq<u8>) -> bool {
        let place=list.context;
        &&& place.owner==owner && place.marker_name==marker && component(marker)
        &&& list.marker is None && list.removals.len()==0 && list.failed==sample.err()
        &&& list.root==path && cursor::origin(stream)==path && readable(stream,place,list.frame)
        &&& sample matches Ok(stat) ==> (stat is Some) == list.frame.contains_key((place.parent,marker))
    }

    pub(super) open spec fn prepared(list:Listing, initial:Bindings, r:Result<(),ScratchFailure>) -> bool {
        let Listing {context:place,marker,frame:final_frame,removals,failed,..}=list;
        let mark:Name=(place.parent,place.marker_name);
        &&& failed==match r { Err(ScratchFailure::Io(e))=>Some(e), _=>None }
        &&& r is Ok ==> marker==Some(Marker::Valid) && only_marker(place,final_frame)
        &&& r==Err(ScratchFailure::InvalidMarker) ==> marker==Some(Marker::Invalid)
        &&& r==Err(ScratchFailure::UnmarkedContents) ==> !initial.contains_key(mark) && !only_marker(place,initial)
        &&& r != Err(ScratchFailure::InvalidMarkerName) && r != Err(ScratchFailure::InvalidDirectoryPath)
            && r != Err(ScratchFailure::UnsafeDirectory)
        &&& if initial.contains_key(mark) {
            &&& history(place,initial,final_frame,removals)
            &&& marker!=Some(Marker::Valid) ==> final_frame==initial && removals.len()==0
            &&& removals.len()>0 && removals.last().result is Err
                ==> r==Err(ScratchFailure::Io(removals.last().result->Err_0))
        } else {
            &&& removals.len()==0 && final_frame.remove(mark)==initial.remove(mark)
            &&& !only_marker(place,initial) ==> final_frame==initial
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires opened(old(entries), spelling(path), old(state)@, sample, owner, marker@),
    ensures cursor::origin(final(entries))==spelling(path), final(state)@.context==old(state)@.context,
        final(state)@.root == spelling(path),
        prepared(final(state)@,old(state)@.frame,r),
))]
pub(super) fn prepare(
    #[cfg(verus_keep_ghost)] state: &mut Ghost<Listing>,
    entries: &mut ReadDir,
    path: &Path,
    sample: io::Result<Option<MarkerFile>>,
    marker: &[u8],
    owner: u32,
) -> Result<(), ScratchFailure> {
    let status = classify(sample?, owner);
    proof! {
        reveal_with_fuel(readable,1);
        *state = Ghost(Listing { marker:Some(status), ..state@ });
    }
    match status {
        Marker::Invalid => Err(ScratchFailure::InvalidMarker),
        Marker::Missing => {
            let next = cursor::next(entries);
            proof! { *state = Ghost(Listing { failed:next.err(), ..state@ }); }
            if next?.is_some() {
                return Err(ScratchFailure::UnmarkedContents);
            }
            #[cfg(verus_keep_ghost)]
            let mut frame = verus_exec_expr!(Ghost(state@.frame));
            let created = with_actor!(
                (
                    verus_exec_expr!(Ghost(state@.root)),
                    verus_exec_expr!(Ghost(state@.context.parent)),
                    &mut frame
                ),
                cursor::create(path, marker)
            );
            proof! {
                assert(only_marker(state@.context,frame@)) by {
                    let key=(state@.context.parent,marker@);
                    assert forall|k:Name| k.0==key.0 && #[trigger] frame@.contains_key(k) implies k.1==marker@ by {
                        if k!=key {assert(frame@.remove(key).contains_key(k));}
                    }
                }
                *state = Ghost(Listing { failed:created.err(), frame:frame@, ..state@ });
            }
            let observed = classify(Some(cursor::marker_file(created?)), owner);
            proof! { *state = Ghost(Listing { marker:Some(observed), ..state@ }); }
            match observed {
                Marker::Valid => Ok(()),
                _ => Err(ScratchFailure::InvalidMarker),
            }
        }
        Marker::Valid =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    state@.context == old(state)@.context, marker@ == state@.context.marker_name,
                    state@.marker == Some(Marker::Valid), state@.failed is None, state@.root==spelling(path),
                    old(state)@.frame.contains_key((state@.context.parent,marker@)),
                    cursor::origin(entries)==spelling(path), readable(entries,state@.context,state@.frame),
                    history(state@.context,old(state)@.frame,state@.frame,state@.removals),
                    state@.removals.len() > 0 ==> state@.removals.last().result is Ok,
                decreases cursor::left(entries),
            ))]
            loop {
                proof! { reveal_with_fuel(readable,1); }
                let next = cursor::next(entries);
                proof! { *state = Ghost(Listing { failed:next.err(), ..state@ }); }
                let Some((entry, name)) = next? else {
                    return Ok(());
                };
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
    }
}
