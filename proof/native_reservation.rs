//! Compose the reservation law with returning directory operations.

use crate::unix_path::{file_name, parent};
use std::os::unix::ffi::OsStrExt;
pub(super) use tempfile::TempDir;
use crate::{
    native_artifact::Error,
    native_commit::{self, Abi, Call as StatCall, Reply as StatReply},
    native_direct_output::PathIo,
    native_dirstream::DirectoryScope,
    native_fcntl::Target,
    native_mkdir,
    native_named_entry,
    native_path_status::{self, History},
    native_unlink::Namespace,
    installed_tempdir::{Removal, cleanup_enabled, owner_path},
    native_publication_io::{initial, initial_observation, initially_examined},
    path_coordinates::{
        ResolveError, WorkingDirectory, coordinates, cwd_effect, name_bytes, parent_bytes,
        resolve_output, resolved_bytes, same_name, spelled_parts,
    },
    publication::{
        self, Lookup, PublicationError, PublicationOperation::*, PublicationPath, UnpublishedCause,
    },
    reservation::{
        self, DOUBLE_DOT_PREFIX, Event, Reservation, Reserved, child_named, chosen,
        directory_spelling,
    },
    scratch_lease::{CoordinateScope, named_admitted, named_outside, named_tree},
    unix_path::{directory_prefix, prefix},
};
use vstd::prelude::*;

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
            Ok(owner) => owner_path(&owner) == calls.last().path && cleanup_enabled(&owner) && calls.last().raw == 0,
            Err(Error::StagingPath { source,path }) => path@ == calls.last().path
                && native_mkdir::result(calls.last().raw) == Err(source) && !retry(calls.last().raw),
            _ => false,
        }
    }

}

#[verus_spec(r => requires !name@.contains(b'/'), ensures r@ == prefix(base@) + name@,)]
pub(super) fn join(base: &[u8], name: &[u8]) -> Vec<u8> {
    let mut path = directory_prefix(base);
    path.extend_from_slice(name);
    path
}

verus! {

// The pinned removal implementation first checks the final pathname component.
// The cut preserves the observations and namespace before recursive effects.
pub(super) trait CleanupScope: History + Namespace<Scope=CoordinateScope> {}
impl<I:History+Namespace<Scope=CoordinateScope>> CleanupScope for I {}

pub(super) struct NativeCleanup<K> {
    pub observed: K,
    pub removal: Removal,
}

pub(super) open spec fn cleanup_result<K>(attempt:NativeCleanup<K>) -> Result<(),Error> {
    match attempt.removal.returned {
        Ok(()) => Ok(()),
        Err(error) => Err(Error::Cleanup(Ghost(error))),
    }
}

pub(super) closed spec fn cleaned<K:CleanupScope>(
    before:&K, after:&K, target:Target, path:Seq<u8>, attempt:NativeCleanup<K>,
) -> bool {
    let observed = &attempt.observed;
    let status = before.status_history();
    let lookup = observed.status_history().last().report;
    &&& attempt.removal.path == path
    &&& native_commit::unchanged_history(before,observed)
    &&& observed.slots() == before.slots() && observed.allocations() == before.allocations()
    &&& before.frame().entries == observed.frame().entries
    &&& before.frame().unlinks == observed.frame().unlinks
    &&& observed.status_history() == status.push(native_path_status::Observation {
        subject: native_path_status::Subject::NoFollowPath(path), report: lookup,
    })
    &&& observed.status_history().is_prefix_of(after.status_history())
    &&& native_commit::retains(before,after)
    &&& after.history() == before.history().push((StatCall::StageCleanup(path),native_commit::unit_reply(attempt.removal.raw)))
    &&& after.slots() == before.slots() && after.allocations() == before.allocations()
    &&& after.returning_context() == observed.returning_context()
    &&& after.frame().scope == observed.frame().scope
    &&& after.frame().stable == observed.frame().stable
    &&& after.frame().entries.submap_of(before.frame().entries)
    &&& before.frame().unlinks.is_prefix_of(after.frame().unlinks)
    &&& match lookup {
        Err(errno) => {
            &&& attempt.removal.raw == Err(errno)
            &&& after.frame() == observed.frame()
            &&& after.status_history() == observed.status_history()
        },
        Ok(info) => {
            &&& native_named_entry::current_binding(observed,path,info)
            &&& named_admitted(observed,path)
            &&& named_outside(after) == named_outside(observed)
            &&& crate::cleanup::pruned(named_tree(observed).unwrap(),named_tree(after),attempt.removal.raw)
        },
    }
}

pub(super) proof fn cleanup_retains<K:CleanupScope>(
    before:&K, after:&K, target:Target, path:Seq<u8>, attempt:NativeCleanup<K>,
)
    requires cleaned(before,after,target,path,attempt),
    ensures native_commit::retains(before,after), after.slots() == before.slots(),
{}

}

#[verus_spec(r => requires old(io).mkdirs().len() == 0, parent.len() > 0, parent@[0] == b'/', component(stem@),
        !parent@.contains(0), !stem@.contains(0),
    ensures created(final(io).mkdirs(),parent@,stem@,old(io).native_target(),mode,r),
        final(io).native_target() == old(io).native_target(),
        native_commit::unchanged_history(old(io),final(io)),
        r is Ok ==> native_mkdir::at_latest(final(io)),
        r matches Ok(owner) ==> cleanup_enabled(&owner) && !owner_path(&owner).contains(0) &&
            child_named(owner_path(&owner),parent@,stem@),)]
pub(super) fn create<I: Create>(
    io: &mut I,
    parent: &[u8],
    stem: &[u8],
    mode: u32,
) -> Result<TempDir, Error> {
    let result = io.reserve_directory(parent, stem, mode);
    proof! {
        if let Ok(ref owner) = result {
            let path = owner_path(owner);
            let root = prefix(parent@);
            assert(candidate(path,parent@,stem@));
            assert(path =~= root + path.skip(root.len() as int));
        }
    }
    result
}

#[verus_spec(r => ensures r@ == owner_path(directory),)]
fn directory_path(directory: &TempDir) -> &[u8] {
    directory.path().as_os_str().as_bytes()
}

verus! {
pub(super) type ReservedOutput = Result<Reserved<Vec<u8>,TempDir>,PublicationError<Error>>;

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
                &&& match publication::destination_ok(InspectDestination,initial_observation(path,stat)) {
                    Err(e) => attempts.len() == 0 && r == Err(e),
                    Ok(mode) => match r {
                        Err(PublicationError::NotPublished(UnpublishedCause::Io(
                            CreateStagingDirectory,e))) =>
                            created(attempts,parent,chosen(name),target,0o700,Err(e)),
                        Ok(value) => {
                            let dir = value._directory;
                            &&& created(attempts,parent,chosen(name),target,0o700,Ok(dir))
                            &&& value.mode == mode && value.staged.destination() == (parent,name) && owner_path(&dir) != path
                            &&& !owner_path(&dir).contains(0)
                            &&& child_named(owner_path(&dir),parent,chosen(name))
                            &&& value.staged.path_value()@ == prefix(owner_path(&dir)) + name
                        },
                        _ => false,
                    },
                }
            },
            None => false,
        }
    }
}

pub(super) proof fn reserved_owner(
    input:Seq<u8>,target:Target,cwd:Seq<Result<Seq<u8>,i32>>,stat:Seq<(StatCall,StatReply)>,
    attempts:Seq<Call>,stage:Reserved<Vec<u8>,TempDir>,
)
    requires reserved(input,target,cwd,stat,attempts,Ok(stage)),
    ensures cleanup_enabled(&stage._directory), !owner_path(&stage._directory).contains(0u8),
{}

pub(super) proof fn reserved_binding<M:Create>(
    input:Seq<u8>, target:Target, cwd:Seq<Result<Seq<u8>,i32>>, stat:Seq<(StatCall,StatReply)>,
    io:&M, stage:Reserved<Vec<u8>,TempDir>,
)
    requires reserved(input,target,cwd,stat,io.mkdirs(),Ok(stage)),
        native_mkdir::at_latest(io), io.mkdirs().last().local,
    ensures ({
        let mkdir = io.mkdirs().last();
        &&& mkdir.path == owner_path(&stage._directory)
        &&& mkdir.request == native_mkdir::arguments(target.abi(),0o700)
        &&& native_mkdir::inserted(mkdir)
        &&& mkdir.after == io.frame().entries
        &&& io.frame().scope.root(owner_path(&stage._directory)) == Some((mkdir.path,mkdir.selected.unwrap()))
        &&& io.frame().scope.directories().contains(mkdir.after[mkdir.selected.unwrap()])
    }),
{}

impl PublicationPath for Vec<u8> {
    fn as_bytes(&self) -> (bytes: &[u8])
        ensures bytes@ == self@,
    {
        let bytes = self.as_slice();
        assert(self.bytes() == self@);
        assert(bytes@ =~= self@);
        bytes
    }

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
    closed spec fn owned(directory:TempDir) -> Seq<u8> { owner_path(&directory) }

    closed spec fn recorded(&self) -> bool {
        let log = self.log@;
        let cwd = self.cwd.observations();
        let stat = self.stat.history();
        let calls = self.mkdir.mkdirs();
        &&& cwd_effect(self.origin@.0,self.cwd)
        &&& native_commit::unchanged_history(&self.origin@.1,&self.mkdir)
        &&& self.abi == self.mkdir.native_target().abi() && self.abi == crate::installed_open::abi()
        &&& self.origin@.1.native_target() == self.mkdir.native_target()
        &&& self.origin@.0.observations().len() == 0
        &&& if log.len() == 0 { cwd.len() == 0 } else {
            log[0] matches Event::Resolve(input,r) && resolution_matches(input,cwd,r)
        }
        &&& if log.len() < 2 { stat.len() == 0 } else {
            log[1] matches Event::Lookup(path,r)
                && initially_examined(self.abi,path@,Seq::empty(),stat)
                && r == initial_observation(path@,stat)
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
        let answer = initial(&mut self.stat,path.as_slice());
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
                let child = owner_path(directory).skip(prefix(parent).len() as int);
                reservation::fixed_dots(stem@,child);
                crate::path_coordinates::reserved_child(parent,owner_path(directory),child);
                crate::path_coordinates::named_parent(owner_path(directory));
            }
        }
        self.log = Ghost(self.log@.push(Event::Create(parent_path@,stem@,mode,result)));
        result
    }

    fn directory_path(directory:&TempDir) -> &[u8] { directory_path(directory) }
    fn from_bytes(bytes:Vec<u8>) -> Vec<u8> { bytes }
}

pub(super) fn reserve_native<W:WorkingDirectory<Error=i32>,S:PathIo,M:Create>(
    cwd:W,stat:S,mkdir:M,abi:Abi,input:&[u8],
) -> (r:(W,S,M,ReservedOutput))
    requires cwd.observations().len() == 0, stat.history().len() == 0, mkdir.mkdirs().len() == 0,
        abi == mkdir.native_target().abi(), abi == crate::installed_open::abi(),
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
