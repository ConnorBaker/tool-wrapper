//! Prepare a locked scratch directory from its marker and enumerated names.

#[cfg(verus_keep_ghost)]
use crate::file_identity::FileIdentity;
#[cfg(verus_keep_ghost)]
use crate::{
    native_unlink::{Entries as Bindings, Name},
    scratch_lease::{
        CoordinateScope,
        traversal::{inside, inside_submap, raw_outside},
    },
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
    pub(super) struct Listing<E> {
        pub context: DirectoryContext,
        pub marker: Option<Marker>,
        // A cursor selects one existing non-marker entry for inspection or removal.
        pub frame: Bindings,
        pub selected: Option<Seq<u8>>,
        pub remaining: nat,
        pub removals: Seq<Removal<E>>,
    }

    pub(super) open spec fn allowed<E>(io: Listing<E>, parent: FileIdentity, name: Seq<u8>, recursive: bool) -> bool {
        &&& parent == io.context.directory && io.marker == Some(Marker::Valid) && name != io.context.marker_name
        &&& io.selected == Some(name) && io.frame.contains_key((io.context.parent,name)) && directory(io.context,io.frame,name) == recursive
    }

    pub(super) open spec fn removed<E>(io: Listing<E>, after: Listing<E>, parent: FileIdentity, name: Seq<u8>,
        recursive: bool, result: Result<(),E>) -> bool {
        let event = Removal { name, result };
        &&& confined(io.context.coordinates,(io.context.parent,name),recursive,io.frame,after.frame,result)
        &&& after == (Listing { frame: after.frame, selected: None, removals: io.removals.push(event), ..io })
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
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).failed() == r.err(),
                final(self)@ == (Listing { marker:match r { Ok(stat)=>Some(classification(stat,old(self)@.context.owner)), Err(_)=>None }, ..old(self)@ }),
                r matches Ok(stat) ==> (stat is None) == !old(self)@.frame.contains_key((old(self)@.context.parent,name@)),
        }
        fn next(&mut self) -> (r: NextEntry<Self::Key, Self::Error>) {
            requires old(self).connected(), old(self).failed() is None, old(self)@.selected is None,
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).failed() == r.err(), final(self)@ == (Listing { selected: final(self)@.selected, remaining: final(self)@.remaining, ..old(self)@ }),
                match r {
                    Err(_) => final(self)@.selected is None,
                    Ok(None) => final(self)@.selected is None && only_marker(old(self)@.context,old(self)@.frame),
                    Ok(Some((key,bytes))) => {
                        let name = bytes@;
                        &&& final(self)@.remaining < old(self)@.remaining
                        &&& Self::parent(key) == old(self)@.context.directory && Self::name(key) == name && component(name)
                        &&& old(self)@.frame.contains_key((old(self)@.context.parent,name))
                        &&& if name == old(self)@.context.marker_name { final(self)@.selected is None }
                            else { final(self)@.selected == Some(name) && final(self).selected_key(key) && !only_marker(old(self)@.context,old(self)@.frame) }
                    },
                },
        }
        fn clear(&mut self, key: Self::Key) -> (r: Result<(),Self::Error>) {
            requires old(self).connected(), old(self).failed() is None,
                allowed(old(self)@, Self::parent(key), Self::name(key), directory(old(self)@.context,old(self)@.frame,Self::name(key))),
                old(self).selected_key(key),
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).failed()==r.err(),
                (r is Err && final(self)@ == old(self)@) ||
                    removed(old(self)@, final(self)@, Self::parent(key), Self::name(key),
                        directory(old(self)@.context,old(self)@.frame,Self::name(key)), r),
        }
        fn create(&mut self, name: &[u8]) -> (r: Result<MarkerFile,Self::Error>) {
            requires old(self).connected(), old(self).failed() is None, name@ == old(self)@.context.marker_name, old(self)@.marker == Some(Marker::Missing), !old(self)@.frame.contains_key((old(self)@.context.parent,name@)), only_marker(old(self)@.context,old(self)@.frame),
            ensures final(self).connected(), final(self).cursor()==old(self).cursor(), final(self).failed() == r.err(), final(self)@.frame.remove((old(self)@.context.parent,name@)) == old(self)@.frame.remove((old(self)@.context.parent,name@)), final(self)@.removals == old(self)@.removals,
                final(self)@.context == old(self)@.context, only_marker(final(self)@.context,final(self)@.frame),
                final(self)@.marker == match r { Ok(stat)=>Some(classification(Some(stat),old(self)@.context.owner)), Err(_)=>None },
                r is Ok ==> final(self)@.frame.contains_key((old(self)@.context.parent,name@)),
        }
    }
}

verus! {
    pub(super) open spec fn prepared<E>(
        place:DirectoryContext, initial:Bindings, final_frame:Bindings, marker:Option<Marker>,
        removals:Seq<Removal<E>>, r:Result<(),ScratchFailure<E>>,
    )->bool {
        let mark:Name=(place.parent,place.marker_name);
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
    requires old(io).connected(), old(io).failed() is None, old(io)@.context.owner == owner, old(io)@.selected is None, old(io)@.context.marker_name == marker@,
        component(marker@), old(io)@.marker is None, old(io)@.removals.len() == 0,
    ensures final(io).connected(), final(io).cursor()==old(io).cursor(), final(io).failed() == match r {Err(ScratchFailure::Io(e)) => Some(e), _ => None},
        final(io)@.context==old(io)@.context,
        prepared(old(io)@.context,old(io)@.frame,final(io)@.frame,
            final(io)@.marker,final(io)@.removals,r),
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
                invariant io.connected(), io.cursor()==old(io).cursor(), io.failed() is None, io@.marker == Some(Marker::Valid),
                    old(io)@.frame.contains_key((old(io)@.context.parent,marker@)),
                    io@.selected is None, io@.context == old(io)@.context, marker@ == io@.context.marker_name,
                    history(io@.context, old(io)@.frame, io@.frame, io@.removals),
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
                let result = io.clear(key);
                proof! {
                    if io@ != previous {
                        extend(io@.context,old(io)@.frame,previous.frame,io@.frame,previous.removals,
                            Removal{name:name@,result});
                    }
                }
                result?;
            }
        }
    }
}
