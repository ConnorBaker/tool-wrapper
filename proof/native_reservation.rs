//! Compose the reservation law with returning directory operations.

use crate::{
    installed_tempdir::{Removal, cleanup_enabled, owner_path},
    native_artifact::Error,
    native_commit::{self, Call as StatCall, Reply as StatReply},
    native_dirstream::DirectoryScope,
    native_fcntl::Target,
    native_mkdir, native_named_entry,
    native_path_status::{self, History},
    native_publication_io::{initial_observation, initially_examined},
    native_unlink::Namespace,
    path_coordinates::{ResolveError, coordinates, output_name, resolved_bytes, same_name},
    public_files::{Samples, sampled},
    publication::{self, PublicationError, PublicationOperation::*, UnpublishedCause},
    reservation::{Reserved, child_named, chosen, directory_spelling},
    scratch_lease::{CoordinateScope, named_admitted, traversal::pruned},
    unix_path::prefix,
};
pub(super) use tempfile::TempDir;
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
    &&& observed.allocations() == before.allocations()
    &&& before.frame().entries == observed.frame().entries
    &&& observed.status_history() == status.push(native_path_status::Observation {
        subject: native_path_status::Subject::NoFollowPath(path), report: lookup,
    })
    &&& observed.status_history().is_prefix_of(after.status_history())
    &&& native_commit::retains(before,after)
    &&& after.history() == before.history().push((StatCall::StageCleanup(path),native_commit::unit_reply(attempt.removal.raw)))
    &&& native_commit::current_slots(after) == native_commit::current_slots(before) && after.allocations() == before.allocations()
    &&& after.returning_context() == observed.returning_context()
    &&& after.frame().scope == observed.frame().scope
    &&& after.frame().stable == observed.frame().stable
    &&& after.frame().entries.submap_of(before.frame().entries)
    &&& match lookup {
        Err(errno) => {
            &&& attempt.removal.raw == Err(errno)
            &&& after.frame() == observed.frame()
            &&& after.status_history() == observed.status_history()
        },
        Ok(info) => {
            &&& native_named_entry::current_binding(observed,path,info)
            &&& named_admitted(observed,path)
            &&& pruned(observed,after,attempt.removal.raw)
        },
    }
}

pub(super) proof fn cleanup_retains<K:CleanupScope>(
    before:&K, after:&K, target:Target, path:Seq<u8>, attempt:NativeCleanup<K>,
)
    requires cleaned(before,after,target,path,attempt),
    ensures native_commit::retains(before,after), native_commit::current_slots(after) == native_commit::current_slots(before),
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

verus! {
pub(super) type ReservedOutput = Result<Reserved,PublicationError<Error>>;

pub(super) closed spec fn resolution_error(error:ResolveError<i32>) -> Error {
    match error {
        ResolveError::EmptyPath => Error::EmptyDestination,
        ResolveError::CurrentDirectory(errno) => Error::Os(errno),
    }
}

pub(super) fn resolve(io:&mut Ghost<Samples>,input:&[u8]) -> (r:Result<Vec<u8>,Error>)
    requires !directory_spelling(input@),
    ensures resolved_bytes(input@,final(io)@) matches Some(answer) &&
        match answer {
            Ok(path) => r matches Ok(absolute) && absolute@ == path,
            Err(error) => r == Err(resolution_error(error)),
        },
        sampled(final(io)@),
        r matches Ok(path) ==> same_name(input@,path@),
{
    let result = crate::unix_path::absolute_bytes(input,io);
    proof { output_name(input@,io@,match &result {Ok(p)=>Ok(p@),Err(e)=>Err(*e)}); }
    match result {
        Ok(path) => Ok(path),
        Err(error) => match error.raw_os_error() {
            Some(errno) => Err(Error::Os(errno)),
            None => Err(Error::EmptyDestination),
        },
    }
}

#[verifier::opaque]
pub(super) open spec fn reserved(input:Seq<u8>, target:Target,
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
                            let dir = value.directory;
                            &&& created(attempts,parent,chosen(name),target,0o700,Ok(dir))
                            &&& value.mode == mode && value.staged.destination() == (parent,name) && owner_path(&dir) != path
                            &&& !owner_path(&dir).contains(0)
                            &&& child_named(owner_path(&dir),parent,chosen(name))
                            &&& ({
                                let child = owner_path(&dir).skip(prefix(parent).len() as int);
                                crate::reservation::one_dot(child) != crate::reservation::one_dot(name) && child != name
                            })
                            &&& value.staged.path_bytes() == prefix(owner_path(&dir)) + name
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
    attempts:Seq<Call>,stage:Reserved,
)
    requires reserved(input,target,cwd,stat,attempts,Ok(stage)),
    ensures cleanup_enabled(&stage.directory), !owner_path(&stage.directory).contains(0u8),
{ reveal(reserved); }

pub(super) proof fn reserved_binding<M:Create>(
    input:Seq<u8>, target:Target, cwd:Seq<Result<Seq<u8>,i32>>, stat:Seq<(StatCall,StatReply)>,
    io:&M, stage:Reserved,
)
    requires reserved(input,target,cwd,stat,io.mkdirs(),Ok(stage)),
        native_mkdir::at_latest(io), io.mkdirs().last().local,
    ensures ({
        let mkdir = io.mkdirs().last();
        &&& mkdir.path == owner_path(&stage.directory)
        &&& mkdir.request == native_mkdir::arguments(target.abi(),0o700)
        &&& native_mkdir::inserted(mkdir)
        &&& mkdir.after == io.frame().entries
        &&& io.frame().scope.root(owner_path(&stage.directory)) == Some((mkdir.path,mkdir.selected.unwrap()))
        &&& io.frame().scope.directories().contains(mkdir.after[mkdir.selected.unwrap()])
    }),
{ reveal(reserved); }
}
