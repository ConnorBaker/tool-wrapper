//! Compose the reservation law with returning directory operations.

use crate::{
    native_artifact::Error,
    native_commit::{self, Abi, Call as StatCall, Reply as StatReply},
    native_direct_output::PathIo,
    native_dirstream::DirectoryScope,
    native_fcntl::Target,
    native_metadata::Stat,
    native_mkdir,
    native_named_entry::{self, CurrentRoot},
    native_publication_io::{initial, initial_observation, initially_examined},
    path_coordinates::{
        ResolveError, WorkingDirectory, coordinates, cwd_effect, file_name, name_bytes, parent,
        parent_bytes, resolve_output, resolved_bytes, same_name, spelled_parts, staged_coordinates,
    },
    publication::{
        self, Lookup, PublicationError, PublicationOperation::*, PublicationPath, UnpublishedCause,
    },
    reservation::{
        self, DOUBLE_DOT_PREFIX, Event, Reservation, Reserved, child_named, chosen,
        directory_spelling,
    },
    scratch_lease::{
        named_admitted,
        named_cleanup::{NamedRemoval, ready, retired},
        named_outside, named_tree, run_named,
    },
    unix_path::{directory_prefix, prefix},
};
use vstd::prelude::*;

pub(super) struct TempDir {
    pub(super) path: Vec<u8>,
    pub(super) disable_cleanup: bool,
}

verus! {
    const MAX_CANDIDATES:u32 = 65536;

    pub(super) open spec fn letter(b: u8) -> bool {
        b'0' <= b <= b'9' || b'a' <= b <= b'z' || b'A' <= b <= b'Z'
    }

    spec fn generated(name: Seq<u8>, stem: Seq<u8>, count: nat) -> bool {
        &&& name.len() == stem.len() + count
        &&& name.take(stem.len() as int) == stem
        &&& forall|i: int| stem.len() <= i < name.len() ==> letter(#[trigger] name[i])
    }

    pub(super) open spec fn component(name: Seq<u8>) -> bool {
        name.len() > 0 && !name.contains(b'/')
    }

    spec fn candidate(path: Seq<u8>, parent: Seq<u8>, stem: Seq<u8>) -> bool {
        let root = prefix(parent);
        let name = path.skip(root.len() as int);
        path.len() >= root.len() && path.take(root.len() as int) == root
            && component(name) && generated(name,stem,6)
    }

    pub(super) trait Create: native_mkdir::Kernel {
        spec fn native_target(&self) -> Target;
        fn target(&self) -> (r:Target)
            ensures r == self.native_target();
        // Returning Tempfile Builder::tempdir_in with this prefix and mode.
        fn reserve_directory(&mut self,parent:&[u8],stem:&[u8],mode:u32) -> (r:Result<TempDir,Error>)
            requires old(self).mkdirs().len() == 0, parent.len() > 0, parent@[0] == b'/',
                component(stem@), !parent@.contains(0), !stem@.contains(0),
            ensures created(final(self).mkdirs(),parent@,stem@,old(self).native_target(),mode,r),
                final(self).native_target() == old(self).native_target(),
                native_commit::unchanged_history(old(self),final(self)),
                r is Ok ==> native_mkdir::at_latest(final(self));
    }

    pub(super) type Call = native_mkdir::Observation;

    spec fn retry(raw:i64) -> bool {
        raw == -(native_mkdir::EEXIST as i64) || raw == -(native_mkdir::EADDRINUSE as i64)
    }

    spec fn attempted(event:Call, parent:Seq<u8>, stem:Seq<u8>, target:Target, mode:u32) -> bool {
        event.request == native_mkdir::arguments(target.abi(),mode) && candidate(event.path,parent,stem)
            && !event.path.contains(0)
    }

    spec fn rejected(event:Call, parent:Seq<u8>, stem:Seq<u8>, target:Target, mode:u32) -> bool {
        attempted(event,parent,stem,target,mode) && retry(event.raw)
    }

    pub(super) closed spec fn created(calls:Seq<Call>, parent:Seq<u8>, stem:Seq<u8>,
        target:Target, mode:u32, result:Result<TempDir,Error>) -> bool {
        &&& 0 < calls.len() <= MAX_CANDIDATES
        &&& forall|i:int| 0 <= i < calls.len()-1 ==> rejected(#[trigger] calls[i],parent,stem,target,mode)
        &&& attempted(calls.last(),parent,stem,target,mode)
        &&& match result {
            Err(Error::StagingNamesExhausted { parent: base }) =>
                base@ == parent && calls.len() == MAX_CANDIDATES && retry(calls.last().raw),
            Ok(owner) => owner.path@ == calls.last().path && !owner.disable_cleanup && calls.last().raw == 0,
            Err(Error::StagingPath { source,path }) => path@ == calls.last().path
                && native_mkdir::result(calls.last().raw) == Err(source) && !retry(calls.last().raw),
            _ => false,
        }
    }

}

#[verus_spec(r => ensures r@ == bytes@,)]
pub(super) fn copy_path(bytes: &[u8]) -> Vec<u8> {
    let mut path = Vec::new();
    path.extend_from_slice(bytes);
    path
}

#[verus_spec(r => requires !name@.contains(b'/'), ensures r@ == prefix(base@) + name@,)]
pub(super) fn join(base: &[u8], name: &[u8]) -> Vec<u8> {
    let mut path = directory_prefix(base);
    path.extend_from_slice(name);
    path
}

verus! {

pub(super) struct NativeCleanup<K> {
    pub observed: K,
    // The lookup failure ends removal. Success keeps both observations.
    pub result: Result<(Stat,Result<(),i32>),i32>,
}

pub(super) open spec fn cleanup_result<K>(path:Seq<u8>, attempt:NativeCleanup<K>)
    -> Result<(),crate::native_artifact::Error> {
    match attempt.result {
        Ok((_,Ok(()))) => Ok(()),
        Ok((_,Err(errno))) | Err(errno) => Err(Error::StagingPath { source:native_mkdir::Error::Os(errno), path:Ghost(path) }),
    }
}

pub(super) closed spec fn cleaned<K:CurrentRoot>(
    before:&K, after:&K, target:Target, path:Seq<u8>, attempt:NativeCleanup<K>,
) -> bool {
    let r = match attempt.result { Ok((s,_)) => Ok(s), Err(e) => Err(e) };
    &&& native_named_entry::received(before,&attempt.observed,target,path,r)
    &&& native_commit::retains(before,after)
    &&& after.slots() == before.slots() && after.allocations() == before.allocations()
    &&& after.frame().unlinks.take(before.frame().unlinks.len() as int) == before.frame().unlinks
    &&& match attempt.result {
        Err(_) => *after == attempt.observed,
        Ok((info,r)) => {
            &&& native_named_entry::current_binding(&attempt.observed,path,info)
            &&& named_admitted(&attempt.observed,path)
            &&& named_outside(after) == named_outside(&attempt.observed)
            &&& crate::cleanup::pruned(named_tree(&attempt.observed).unwrap(),named_tree(after),r)
        },
    }
}

pub(super) proof fn cleanup_retains<K:CurrentRoot>(
    before:&K, after:&K, target:Target, path:Seq<u8>, attempt:NativeCleanup<K>,
)
    requires cleaned(before,after,target,path,attempt),
    ensures native_commit::retains(before,after),
{}


fn remove_staged<K:CurrentRoot>(mut io:K,target:Target,path:&[u8]) -> (r:(K,Result<(),i32>,Ghost<NativeCleanup<K>>))
    requires !path@.contains(0u8), io.represents_root(path@),
    ensures cleaned(&io,&r.0,target,path@,r.2@),
        r.1 == match r.2@.result { Err(e) => Err(e), Ok((_,reply)) => reply },
{
    let ghost before = io;
    let result = native_named_entry::probe(&mut io,target,path);
    let ghost observed = io;
    assert(native_named_entry::received(&before,&observed,target,path@,result));
    match result {
        Err(e) => {
            assert(observed.frame().unlinks.take(before.frame().unlinks.len() as int) =~= before.frame().unlinks);
            (io,Err(e),Ghost(NativeCleanup { observed, result:Err(e) }))
        },
        Ok(s) => {
            proof { native_named_entry::admit_current(&before,&observed,target,path@,s); }
            let (io,reply) = run_named(io,target,path,Ok(s));
            proof { native_commit::retain(&before,&observed,&io); }
            (io,reply,Ghost(NativeCleanup { observed, result:Ok((s,reply)) }))
        },
    }
}

impl TempDir {
    pub(super) fn path(&self) -> (r: &[u8]) ensures r@ == self.path@, { self.path.as_slice() }

    pub(super) fn drop<I:NamedRemoval>(self, io:&mut I)
        requires self.disable_cleanup || ready(old(io),self.path@),
        ensures if self.disable_cleanup { *final(io) == *old(io) } else {
            retired(old(io),final(io),self.path@)
        },
    { if !self.disable_cleanup { let _ = io.remove_dir_all(self.path()); } }

    pub(super) fn drop_native<K:CurrentRoot>(self,io:K,target:Target)
        -> (r:(K,Ghost<Option<NativeCleanup<K>>>))
        requires self.disable_cleanup || (!self.path@.contains(0u8) && io.represents_root(self.path@)),
        ensures r.0.slots() == io.slots(),
            if self.disable_cleanup { r.0 == io && r.1@ is None } else {
                r.1@ matches Some(attempt) && cleaned(&io,&r.0,target,self.path@,attempt)
            },
    {
        if self.disable_cleanup {
            (io,Ghost(None))
        } else {
            let (after,_,attempt) = remove_staged(io,target,self.path());
            (after,Ghost(Some(attempt@)))
        }
    }

    pub(super) fn close_native<K:CurrentRoot>(self,io:K,target:Target)
        -> (r:(K,Result<(),crate::native_artifact::Error>,Ghost<NativeCleanup<K>>))
        requires !self.path@.contains(0u8), io.represents_root(self.path@),
        ensures cleaned(&io,&r.0,target,self.path@,r.2@), r.0.slots() == io.slots(),
            r.1 == cleanup_result(self.path@,r.2@),
    {
        let (after,raw,attempt) = remove_staged(io,target,self.path());
        let reply = match raw {
            Ok(()) => Ok(()),
            Err(errno) => Err(Error::StagingPath { source:native_mkdir::Error::Os(errno), path:Ghost(self.path@) }),
        };
        (after,reply,attempt)
    }
}

}

#[verus_spec(r => requires old(io).mkdirs().len() == 0, parent.len() > 0, parent@[0] == b'/', component(stem@),
        !parent@.contains(0), !stem@.contains(0),
    ensures created(final(io).mkdirs(),parent@,stem@,old(io).native_target(),mode,r),
        final(io).native_target() == old(io).native_target(),
        native_commit::unchanged_history(old(io),final(io)),
        r is Ok ==> native_mkdir::at_latest(final(io)),
        r matches Ok(owner) ==> !owner.disable_cleanup && !owner.path@.contains(0) &&
            child_named(owner.path@,parent@,stem@),)]
pub(super) fn create<I: Create>(
    io: &mut I,
    parent: &[u8],
    stem: &[u8],
    mode: u32,
) -> Result<TempDir, Error> {
    let result = io.reserve_directory(parent, stem, mode);
    proof! {
        if let Ok(ref owner) = result {
            let path = owner.path@;
            let root = prefix(parent@);
            assert(candidate(path,parent@,stem@));
            assert(path =~= root + path.skip(root.len() as int));
        }
    }
    result
}

#[verus_spec(r => ensures r@ == directory.path@,)]
fn directory_path(directory: &TempDir) -> &[u8] {
    directory.path()
}

verus! {
pub(super) type ReservedOutput = Result<Reserved<Vec<u8>,TempDir>,PublicationError<Error>>;

spec fn converted(seen:Lookup<bool,i32>) -> Lookup<bool,Error> {
    match seen {
        Lookup::Present(value) => Lookup::Present(value),
        Lookup::Missing(errno) => Lookup::Missing(Error::Os(errno)),
        Lookup::Failed(errno) => Lookup::Failed(Error::Os(errno)),
    }
}

fn inspect<I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:Lookup<bool,Error>)
    ensures initially_examined(abi,path@,old(io).history(),final(io).history()),
        r == converted(initial_observation(path@,final(io).history())),
        path@.contains(0) ==> r == Lookup::Failed(Error::Os(22)),
{
    match initial(io,abi,path) {
        Lookup::Present(value) => Lookup::Present(value),
        Lookup::Missing(errno) => Lookup::Missing(Error::Os(errno)),
        Lookup::Failed(errno) => Lookup::Failed(Error::Os(errno)),
    }
}

spec fn resolution_error(error:ResolveError<i32>) -> Error {
    match error {
        ResolveError::EmptyPath => Error::EmptyDestination,
        ResolveError::CurrentDirectory(errno) => Error::Os(errno),
    }
}

fn resolve<W:WorkingDirectory<Error=i32>>(io:&mut W,input:&[u8]) -> (r:Result<Vec<u8>,Error>)
    requires old(io).observations().len() == 0, !directory_spelling(input@),
    ensures resolved_bytes(input@,final(io).observations()) matches Some(answer) &&
        match answer {
            Ok(path) => r matches Ok(absolute) && absolute@ == path,
            Err(error) => r == Err(resolution_error(error)),
        },
        cwd_effect(*old(io),*final(io)),
        r matches Ok(path) ==> same_name(input@,path@),
{
    match resolve_output(io,input) {
        Ok(path) => Ok(path),
        Err(ResolveError::EmptyPath) => Err(Error::EmptyDestination),
        Err(ResolveError::CurrentDirectory(errno)) => Err(Error::Os(errno)),
    }
}

pub(super) closed spec fn reserved(input:Seq<u8>, target:Target,
    cwd:Seq<Result<Seq<u8>,i32>>, stat:Seq<(StatCall,StatReply)>, attempts:Seq<Call>, r:ReservedOutput,
) -> bool {
    if directory_spelling(input) {
        cwd.len() == 0 && stat.len() == 0 && attempts.len() == 0 &&
            r == Err(PublicationError::NotPublished(UnpublishedCause::InvalidPath))
    } else {
        match resolved_bytes(input,cwd) {
            Some(Err(e)) => stat.len() == 0 && attempts.len() == 0 &&
                r == publication::io_result(ResolveDestination,Err(resolution_error(e))),
            Some(Ok(path)) => {
                let (parent,name) = coordinates(path);
                &&& same_name(input,path)
                &&& initially_examined(target.abi(),path,Seq::empty(),stat)
                &&& match publication::destination_ok(InspectDestination,converted(initial_observation(path,stat))) {
                    Err(e) => attempts.len() == 0 && r == Err(e),
                    Ok(mode) => match r {
                        Err(PublicationError::NotPublished(UnpublishedCause::Io(
                            CreateStagingDirectory,e))) =>
                            created(attempts,parent,chosen(name),target,0o700,Err(e)),
                        Ok(value) => {
                            let dir = value._directory;
                            &&& created(attempts,parent,chosen(name),target,0o700,Ok(dir))
                            &&& value.mode == mode && value.destination@ == path && dir.path@ != path
                            &&& !dir.path@.contains(0)
                            &&& child_named(dir.path@,parent,chosen(name))
                            &&& value.staged@ == prefix(dir.path@) + name
                        },
                        _ => false,
                    },
                }
            },
            None => false,
        }
    }
}

pub(super) proof fn reserved_paths(
    input:Seq<u8>,target:Target,cwd:Seq<Result<Seq<u8>,i32>>,stat:Seq<(StatCall,StatReply)>,
    attempts:Seq<Call>,stage:Reserved<Vec<u8>,TempDir>,
)
    requires reserved(input,target,cwd,stat,attempts,Ok(stage)),
    ensures !stage._directory.disable_cleanup, !stage._directory.path@.contains(0u8),
        same_name(stage.destination@,stage.destination@), same_name(stage.staged@,stage.staged@),
        coordinates(stage.staged@) == (stage._directory.path@,coordinates(stage.destination@).1),
{
    staged_coordinates(input,stage.destination@,stage._directory.path@,stage.staged@);
}

pub(super) proof fn reserved_binding<M:Create>(
    input:Seq<u8>, target:Target, cwd:Seq<Result<Seq<u8>,i32>>, stat:Seq<(StatCall,StatReply)>,
    io:&M, stage:Reserved<Vec<u8>,TempDir>,
)
    requires reserved(input,target,cwd,stat,io.mkdirs(),Ok(stage)),
        native_mkdir::at_latest(io), io.mkdirs().last().local,
    ensures ({
        let mkdir = io.mkdirs().last();
        &&& mkdir.path == stage._directory.path@
        &&& mkdir.request == native_mkdir::arguments(target.abi(),0o700)
        &&& native_mkdir::inserted(mkdir)
        &&& mkdir.after == io.frame().entries
        &&& io.frame().scope.root(stage._directory.path@) == Some((mkdir.path,mkdir.selected.unwrap()))
        &&& io.frame().scope.directories().contains(mkdir.after[mkdir.selected.unwrap()])
    }),
{}

impl PublicationPath for Vec<u8> {
    closed spec fn bytes(&self) -> Seq<u8> { self@ }
    closed spec fn parts(bytes:Seq<u8>) -> Option<(Seq<u8>,Seq<u8>)> {
        match (parent_bytes(bytes),name_bytes(bytes)) {
            (Some(dir),Some(name)) if publication::component(name) => Some((dir,name)),
            _ => None,
        }
    }
    fn split(&self) -> Option<(&[u8],&[u8])> {
        let path = self.as_slice();
        let name = file_name(path)?;
        if name.is_empty() || name.contains(&b'/') || crate::bytes::equal(name,b".") || crate::bytes::equal(name,b"..") {
            return None;
        }
        Some((parent(path)?,name))
    }
}

struct Adapter<W,S,M> {
    cwd: W,
    stat: S,
    mkdir: M,
    abi: Abi,
    log: Ghost<Seq<Event<Vec<u8>,TempDir,Error>>>,
    origin: Ghost<(W,M)>,
}

spec fn resolution_matches(input:Seq<u8>,samples:Seq<Result<Seq<u8>,i32>>,reply:Result<Vec<u8>,Error>) -> bool {
    match resolved_bytes(input,samples) {
        Some(Ok(bytes)) => reply matches Ok(p) && p@ == bytes && same_name(input,bytes),
        Some(Err(e)) => reply == Err(resolution_error(e)),
        None => false,
    }
}

impl<W:WorkingDirectory<Error=i32>,S:PathIo,M:Create> Reservation for Adapter<W,S,M> {
    type Path = Vec<u8>;
    type Directory = TempDir;
    type Error = Error;
    type Origin = (W,M);

    closed spec fn origin(&self) -> (W,M) { self.origin@ }
    closed spec fn events(&self) -> Seq<Event<Vec<u8>,TempDir,Error>> { self.log@ }
    closed spec fn owned(directory:TempDir) -> Seq<u8> { directory.path@ }

    closed spec fn recorded(&self) -> bool {
        let log = self.log@;
        let cwd = self.cwd.observations();
        let stat = self.stat.history();
        let calls = self.mkdir.mkdirs();
        &&& cwd_effect(self.origin@.0,self.cwd)
        &&& native_commit::unchanged_history(&self.origin@.1,&self.mkdir)
        &&& self.abi == self.mkdir.native_target().abi()
        &&& self.origin@.1.native_target() == self.mkdir.native_target()
        &&& self.origin@.0.observations().len() == 0
        &&& if log.len() == 0 { cwd.len() == 0 } else {
            log[0] matches Event::Resolve(input,r) && resolution_matches(input,cwd,r)
        }
        &&& if log.len() < 2 { stat.len() == 0 } else {
            log[1] matches Event::Lookup(path,r)
                && initially_examined(self.abi,path@,Seq::empty(),stat)
                && r == converted(initial_observation(path@,stat))
        }
        &&& if log.len() < 3 { calls.len() == 0 } else {
            log[2] matches Event::Create(at,stem,mode,r)
                && (if at.contains(0) {
                    calls.len() == 0 && r == Err(Error::StagingPath {
                        source:native_mkdir::Error::InvalidPath, path:Ghost(at),
                    })
                } else {
                    created(calls,at,stem,self.mkdir.native_target(),mode,r)
                        && (r is Ok ==> native_mkdir::at_latest(&self.mkdir))
                })
        }
    }

    fn resolve(&mut self,input:&[u8]) -> Result<Vec<u8>,Error> {
        let answer = resolve(&mut self.cwd,input);
        proof {
            if let Ok(path) = &answer { spelled_parts(input@,path@); }
        }
        self.log = Ghost(self.log@.push(Event::Resolve(input@,answer)));
        answer
    }

    fn lookup(&mut self,path:&Vec<u8>) -> Lookup<bool,Error> {
        proof { assert(self.stat.history() =~= Seq::<(StatCall,StatReply)>::empty()); }
        let answer = inspect(&mut self.stat,self.abi,path.as_slice());
        self.log = Ghost(self.log@.push(Event::Lookup(*path,answer)));
        answer
    }

    fn create(&mut self,parent_path:&[u8],stem:&[u8],mode:u32) -> Result<TempDir,Error> {
        let ghost prior = self.mkdir;
        let result = if parent_path.contains(&0) {
            Err(Error::StagingPath { source:native_mkdir::Error::InvalidPath, path:Ghost(parent_path@) })
        } else {
            proof {
                assert(!DOUBLE_DOT_PREFIX@.contains(0) && !DOUBLE_DOT_PREFIX@.contains(b'/')) by (compute);
                assert(stem.len() > 0 && !stem@.contains(0) && component(stem@));
            }
            create(&mut self.mkdir,parent_path,stem,mode)
        };
        proof {
            native_commit::carry_slots(&self.origin@.1,&prior,&self.mkdir);
            if let Ok(directory) = &result {
                let parent = parent_path@;
                let child = directory.path@.skip(prefix(parent).len() as int);
                reservation::fixed_dots(stem@,child);
                crate::path_coordinates::reserved_child(parent,directory.path@,child);
                crate::path_coordinates::named_parent(directory.path@);
            }
        }
        self.log = Ghost(self.log@.push(Event::Create(parent_path@,stem@,mode,result)));
        result
    }

    fn directory_path(directory:&TempDir) -> &[u8] { directory.path() }
    fn from_bytes(bytes:Vec<u8>) -> Vec<u8> { bytes }
}

pub(super) fn reserve_native<W:WorkingDirectory<Error=i32>,S:PathIo,M:Create>(
    cwd:W,stat:S,mkdir:M,abi:Abi,input:&[u8],
) -> (r:(W,S,M,ReservedOutput))
    requires cwd.observations().len() == 0, stat.history().len() == 0, mkdir.mkdirs().len() == 0,
        abi == mkdir.native_target().abi(),
    ensures reserved(input@,mkdir.native_target(),r.0.observations(),r.1.history(),r.2.mkdirs(),r.3),
        native_commit::unchanged_history(&mkdir,&r.2),
        r.3 is Ok ==> native_mkdir::at_latest(&r.2),
        cwd_effect(cwd,r.0),
{
    let ghost origin = (cwd,mkdir);
    let mut adapter = Adapter { cwd,stat,mkdir,abi, log:Ghost(Seq::empty()), origin:Ghost(origin) };
    let result = reservation::reserve(&mut adapter,input);
    proof {
        let log = adapter.events();
        let samples = adapter.cwd.observations();
        let seen = adapter.stat.history();
        let attempts = adapter.mkdir.mkdirs();
        let target = adapter.mkdir.native_target();
        assert(adapter.origin() == origin);
        if !directory_spelling(input@) {
            if let Event::Resolve(_,Ok(path)) = log[0] {
                spelled_parts(input@,path@);
                if path@.contains(0) {
                    crate::native_publication_io::invalid_initial_path(path@,seen);
                } else {
                    crate::path_coordinates::named_parent(path@);
                }
            }
        }
        assert(reserved(input@,target,samples,seen,attempts,result));
    }
    (adapter.cwd,adapter.stat,adapter.mkdir,result)
}
}
