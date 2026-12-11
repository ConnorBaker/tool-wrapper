//! Refine the pinned tempfile builder and owner used by the reservation adapter.

use crate::{
    native_commit::{self, Abi, Call as StatCall, Reply as StatReply},
    native_direct_output::PathIo,
    native_dirstream::DirectoryScope,
    native_fcntl::Target,
    native_metadata::Stat,
    native_mkdir, native_named_entry,
    native_path_status::{self as status, Kernel as PathStatus},
    native_publication_io::{initial, initial_observation, initially_examined},
    path_coordinates::{
        ResolveError, WorkingDirectory, coordinates, cwd_effect, resolve_output, resolved_bytes,
        same_name, split_output,
    },
    publication::{self, Lookup, PublicationError, PublicationOperation::*, UnpublishedCause},
    reservation::{
        Reserved, child_named, chosen, directory_spelling, directory_target, fixed_dots, one_dot,
        staging_prefix,
    },
    scratch_lease::{
        Branch, named_admitted,
        named_cleanup::{NamedRemoval, ready, retired},
        named_outside, named_tree, run_named, same_named_scope,
    },
    unix_path::{directory_prefix, entry_spelling, prefix},
};
use vstd::prelude::*;

include!(concat!(env!("NATIVE_RESERVATION"), "/constants.rs"));

macro_rules! pinned {
    ($file:literal) => {
        include!(concat!(env!("NATIVE_RESERVATION"), "/", $file))
    };
}

pub(super) struct TempDir {
    pub(super) path: Vec<u8>,
    pub(super) disable_cleanup: bool,
}

struct Builder<'a> {
    prefix: &'a [u8],
    suffix: &'a [u8],
    random_len: usize,
    append: bool,
    permissions: Option<u32>,
    disable_cleanup: bool,
}

pub(super) enum Error {
    AtPath(native_mkdir::Error, Vec<u8>),
    Exhausted(Vec<u8>),
}

pub(super) enum ReservationIo<E> {
    Resolve(ResolveError<E>),
    Os(i32),
    Create(Error),
}

verus! {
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
            && component(name) && generated(name,stem,NUM_RAND_CHARS as nat)
    }

    proof fn generated_component(name: Seq<u8>, stem: Seq<u8>, count: nat)
        requires generated(name,stem,count), component(stem), !stem.contains(0),
        ensures component(name), !name.contains(0),
    {
        if name.contains(b'/') || name.contains(0) {
            let i = choose|i: int| 0 <= i < name.len() && (name[i] == b'/' || name[i] == 0);
            if i < stem.len() {
                assert(name.take(stem.len() as int)[i] == name[i]);
                assert(stem.contains(name[i]));
            } else {
                assert(letter(name[i]));
            }
        }
    }

    pub(super) trait Create: native_mkdir::Kernel {
        spec fn native_target(&self) -> Target;
        fn target(&self) -> (r:Target)
            ensures r == self.native_target();
        fn initial_seed(&mut self) -> u64
            ensures final(self).mkdirs() == old(self).mkdirs(),
                final(self).native_target() == old(self).native_target();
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
        &&& 0 < calls.len() <= NUM_RETRIES
        &&& forall|i:int| 0 <= i < calls.len()-1 ==> rejected(#[trigger] calls[i],parent,stem,target,mode)
        &&& attempted(calls.last(),parent,stem,target,mode)
        &&& match result {
            Err(Error::Exhausted(base)) => base@ == parent && calls.len() == NUM_RETRIES && retry(calls.last().raw),
            Ok(owner) => owner.path@ == calls.last().path && !owner.disable_cleanup && calls.last().raw == 0,
            Err(Error::AtPath(cause,entry)) => entry@ == calls.last().path
                && native_mkdir::result(calls.last().raw) == Err(cause) && !retry(calls.last().raw),
        }
    }

    fn collision(error:&Error) -> (r:bool)
        ensures r == (*error matches Error::AtPath(native_mkdir::Error::Os(n),_) && n == native_mkdir::EEXIST),
    { matches!(error, Error::AtPath(native_mkdir::Error::Os(n),_) if *n == native_mkdir::EEXIST) }

    fn in_use(error:&Error) -> (r:bool)
        ensures r == (*error matches Error::AtPath(native_mkdir::Error::Os(n),_) && n == native_mkdir::EADDRINUSE),
    { matches!(error, Error::AtPath(native_mkdir::Error::Os(n),_) if *n == native_mkdir::EADDRINUSE) }

}

#[verus_spec(r => ensures r@ == bytes@,)]
pub(super) fn copy_path(bytes: &[u8]) -> Vec<u8> {
    let mut path = Vec::new();
    path.extend_from_slice(bytes);
    path
}

#[verus_spec(r => requires component(name@), ensures r@ == prefix(base@) + name@,)]
pub(super) fn join(base: &[u8], name: &[u8]) -> Vec<u8> {
    pinned!("join.rs")
}

#[verus_spec(r => requires suffix.len() == 0,
    ensures generated(r@,stem@,count as nat),)]
fn tmpname(state: &mut u64, stem: &[u8], suffix: &[u8], count: usize) -> Vec<u8> {
    let prefix = stem;
    let mut buf = pinned!("name-initial.rs");
    proof! { assert(buf@ =~= stem@); assert(buf@.take(stem.len() as int) =~= stem@); }
    #[verus_spec(iter => invariant generated(buf@,stem@,iter.index() as nat),)]
    for _ in 0..count {
        let c = crate::reservation_names::alphanumeric(state);
        pinned!("name-push.rs");
        proof! {
            assert(buf@.take(stem.len() as int) =~= stem@);
        }
    }
    proof_decl! { let ghost prior = buf@; }
    pinned!("name-end.rs");
    proof! { assert(buf@ =~= prior); }
    buf
}

#[verus_spec(r => requires !path@.contains(0),
    ensures ({
        let observation = final(io).mkdirs().last();
        let raw = observation.raw;
        &&& native_mkdir::returned(old(io),final(io),
            native_mkdir::arguments(target.abi(),permissions.unwrap_or(0o777)),path@,raw)
        &&& observation.path == path@
        &&& observation.request == native_mkdir::arguments(target.abi(),permissions.unwrap_or(0o777))
        &&& match r {
            Ok(owner) => raw == 0 && owner.path@ == path@ && owner.disable_cleanup == disable_cleanup,
            Err(Error::AtPath(error,entry)) => native_mkdir::result(raw) == Err(error) && entry@ == path@,
            _ => false,
        }
    }),)]
fn make_dir<I: Create>(
    io: &mut I,
    target: Target,
    path: Vec<u8>,
    permissions: Option<u32>,
    disable_cleanup: bool,
) -> Result<TempDir, Error> {
    let mut mode = 0o777;
    if let Some(p) = permissions {
        pinned!("set-mode.rs");
    }
    proof! { assert(mode == permissions.unwrap_or(0o777)); }
    let raw = native_mkdir::create(io, target, path.as_slice(), mode);
    pinned!("mkdir.rs")
}

#[verus_spec(r => requires old(io).mkdirs().len() == 0, base.len() > 0, base@[0] == b'/',
        !base@.contains(0), !prefix@.contains(0), suffix.len() == 0, random_len == NUM_RAND_CHARS,
        !disable_cleanup, component(prefix@),
    ensures created(final(io).mkdirs(),base@,prefix@,old(io).native_target(),permissions.unwrap_or(0o777),r),
        r is Ok ==> native_mkdir::at_latest(final(io)),)]
fn create_helper<I: Create>(
    io: &mut I,
    base: &[u8],
    prefix: &[u8],
    suffix: &[u8],
    random_len: usize,
    permissions: Option<u32>,
    disable_cleanup: bool,
) -> Result<TempDir, Error> {
    let num_retries = pinned!("retries.rs");
    let target = io.target();
    let mode = permissions.unwrap_or(0o777);
    let mut state = pinned!("rng-init.rs");
    #[verus_spec(iter => invariant
        io.mkdirs().len() == iter.index(), target == old(io).native_target(), suffix.len() == 0, !disable_cleanup,
        random_len == NUM_RAND_CHARS, num_retries == NUM_RETRIES, component(prefix@), mode == permissions.unwrap_or(0o777),
        !base@.contains(0), !prefix@.contains(0),
        forall|i:int| 0 <= i < io.mkdirs().len() ==>
            rejected(#[trigger] io.mkdirs()[i],base@,prefix@,target,mode),)]
    for _ in 0..num_retries {
        let name = tmpname(&mut state, prefix, suffix, random_len);
        proof! { generated_component(name@,prefix@,random_len as nat); }
        let path = pinned!("candidate.rs");
        proof! {
            let root = crate::unix_path::prefix(base@);
            assert(path@.take(root.len() as int) =~= root);
            assert(path@.skip(root.len() as int) =~= name@);
            assert(candidate(path@,base@,prefix@));
            if path@.contains(0) {
                let i = choose|i:int| 0 <= i < path.len() && path@[i] == 0;
                if i < base.len() {
                    assert(base@[i] == 0);
                    assert(base@.contains(0));
                } else if i < root.len() {
                    assert(path@[i] == b'/');
                } else {
                    assert(name@[i - root.len() as int] == 0);
                    assert(name@.contains(0));
                }
            }
        }
        proof_decl! { let ghost before = io.mkdirs(); }
        let reply = make_dir(io, target, path, permissions, disable_cleanup);
        proof! {
            assert(io.mkdirs().drop_last() =~= before);
            assert forall|i:int| 0 <= i < io.mkdirs().len() - 1 implies
                rejected(#[trigger] io.mkdirs()[i],base@,prefix@,target,mode) by {
                assert(io.mkdirs()[i] == before[i]);
            }
            assert(attempted(io.mkdirs().last(),base@,prefix@,target,mode));
        }
        pinned!("reply.rs");
    }
    Err(Error::Exhausted(copy_path(base)))
}

verus! {

impl<'a> Builder<'a> {
    fn new() -> (r: Self)
        ensures r.random_len == NUM_RAND_CHARS, r.suffix.len() == 0, !r.disable_cleanup,
    { pinned!("builder.rs") }

    fn prefix(&mut self, prefix: &'a [u8]) -> (r: &mut Self)
        ensures (*r).prefix@ == prefix@, (*r).suffix@ == old(self).suffix@,
            (*r).random_len == old(self).random_len, (*r).disable_cleanup == old(self).disable_cleanup,
    { pinned!("prefix.rs") }

    fn permissions(&mut self, permissions: u32) -> (r: &mut Self)
        ensures (*r).permissions == Some(permissions), (*r).prefix@ == old(self).prefix@,
            (*r).suffix@ == old(self).suffix@, (*r).random_len == old(self).random_len,
            (*r).disable_cleanup == old(self).disable_cleanup,
    { pinned!("permissions.rs") }

    fn tempdir_in<I: Create>(&self, io: &mut I, dir: &[u8]) -> (r: Result<TempDir, Error>)
        requires old(io).mkdirs().len() == 0, dir.len() > 0, dir@[0] == b'/', !dir@.contains(0),
            self.suffix.len() == 0, self.random_len == NUM_RAND_CHARS, !self.disable_cleanup,
            component(self.prefix@), !self.prefix@.contains(0),
        ensures created(final(io).mkdirs(),dir@,self.prefix@,old(io).native_target(),self.permissions.unwrap_or(0o777),r),
            r is Ok ==> native_mkdir::at_latest(final(io)),
    { pinned!("tempdir.rs") }
}

pub(super) struct NativeCleanup<K> {
    pub observed: K,
    // The lookup failure ends removal. Success keeps both observations.
    pub result: Result<(Stat,Result<(),i32>),i32>,
}

pub(super) open spec fn cleanup_result<K>(path:Seq<u8>, attempt:NativeCleanup<K>)
    -> Result<(),crate::native_artifact::Error> {
    match attempt.result {
        Ok((_,Ok(()))) => Ok(()),
        Ok((_,Err(errno))) | Err(errno) => Err(crate::native_artifact::Error::StagingRemoval { errno, path:Ghost(path) }),
    }
}

spec fn probe_received<K:PathStatus>(
    before:&K, after:&K, target:Target, path:Seq<u8>, r:Result<Stat,i32>,
) -> bool {
    &&& status::unchanged(before,after)
    &&& before.status_history().is_prefix_of(after.status_history())
    &&& status::observed(target,before.linked(),path,after.status_history().skip(before.status_history().len() as int),r)
}

pub(super) closed spec fn admits_cleanup<K:Branch+PathStatus>(
    io:&K, target:Target, path:Seq<u8>,
) -> bool {
    // A successful lookup inherits the current physical scope. An error
    // needs no scope, including when the pathname is absent.
    named_admitted(io,path) ||
        !(exists|at:K,s:Stat| #[trigger] probe_received(io,&at,target,path,Ok(s)))
}

pub(super) closed spec fn cleaned<K:Branch+PathStatus>(
    before:&K, after:&K, target:Target, path:Seq<u8>, attempt:NativeCleanup<K>,
) -> bool {
    let r = match attempt.result { Ok((s,_)) => Ok(s), Err(e) => Err(e) };
    &&& probe_received(before,&attempt.observed,target,path,r)
    &&& native_commit::retains(before,after)
    &&& after.slots() == before.slots() && after.allocations() == before.allocations()
    &&& after.frame().unlinks.take(before.frame().unlinks.len() as int) == before.frame().unlinks
    &&& match attempt.result {
        Err(_) => *after == attempt.observed,
        Ok((_,r)) => {
            &&& named_admitted(&attempt.observed,path)
            &&& named_outside(after) == named_outside(&attempt.observed)
            &&& crate::cleanup::pruned(named_tree(&attempt.observed).unwrap(),named_tree(after),r)
        },
    }
}

pub(super) proof fn cleanup_retains<K:Branch+PathStatus>(
    before:&K, after:&K, target:Target, path:Seq<u8>, attempt:NativeCleanup<K>,
)
    requires cleaned(before,after,target,path,attempt),
    ensures native_commit::retains(before,after),
{}


fn remove_staged<K:Branch+PathStatus>(mut io:K,target:Target,path:&[u8]) -> (r:(K,Result<(),i32>,Ghost<NativeCleanup<K>>))
    requires !path@.contains(0u8), admits_cleanup(&io,target,path@),
    ensures cleaned(&io,&r.0,target,path@,r.2@),
        r.1 == match r.2@.result { Err(e) => Err(e), Ok((_,reply)) => reply },
{
    let ghost before = io;
    let result = native_named_entry::probe(&mut io,target,path);
    let ghost observed = io;
    assert(probe_received(&before,&observed,target,path@,result));
    match result {
        Err(e) => {
            assert(observed.frame().unlinks.take(before.frame().unlinks.len() as int) =~= before.frame().unlinks);
            (io,Err(e),Ghost(NativeCleanup { observed, result:Err(e) }))
        },
        Ok(s) => {
            proof {
                assert(named_admitted(&before,path@));
                same_named_scope(&before,&observed,path@);
            }
            let (io,reply) = run_named(io,target,path,Ok(s));
            proof { native_commit::retain(&before,&observed,&io); }
            (io,reply,Ghost(NativeCleanup { observed, result:Ok((s,reply)) }))
        },
    }
}

impl TempDir {
    pub(super) fn path(&self) -> (r: &[u8]) ensures r@ == self.path@, { pinned!("owner-path.rs") }

    pub(super) fn drop<I:NamedRemoval>(self, io:&mut I)
        requires self.disable_cleanup || ready(old(io),self.path@),
        ensures if self.disable_cleanup { *final(io) == *old(io) } else {
            retired(old(io),final(io),self.path@)
        },
    { pinned!("owner-drop.rs") }

    pub(super) fn drop_native<K:Branch+PathStatus>(self,io:K,target:Target)
        -> (r:(K,Ghost<Option<NativeCleanup<K>>>))
        requires self.disable_cleanup || (!self.path@.contains(0u8) && admits_cleanup(&io,target,self.path@)),
        ensures r.0.slots() == io.slots(),
            if self.disable_cleanup { r.0 == io && r.1@ is None } else {
                r.1@ matches Some(attempt) && cleaned(&io,&r.0,target,self.path@,attempt)
            },
    { pinned!("owner-drop-native.rs") }

    pub(super) fn close_native<K:Branch+PathStatus>(self,io:K,target:Target)
        -> (r:(K,Result<(),crate::native_artifact::Error>,Ghost<NativeCleanup<K>>))
        requires !self.path@.contains(0u8), admits_cleanup(&io,target,self.path@),
        ensures cleaned(&io,&r.0,target,self.path@,r.2@), r.0.slots() == io.slots(),
            r.1 == cleanup_result(self.path@,r.2@),
    { pinned!("owner-close.rs") }
}

}

#[verus_spec(r => requires old(io).mkdirs().len() == 0, parent.len() > 0, parent@[0] == b'/', component(stem@),
        !parent@.contains(0), !stem@.contains(0),
    ensures created(final(io).mkdirs(),parent@,stem@,old(io).native_target(),mode,r),
        r is Ok ==> native_mkdir::at_latest(final(io)),
        r matches Ok(owner) ==> !owner.disable_cleanup && !owner.path@.contains(0) &&
            child_named(owner.path@,parent@,stem@),)]
pub(super) fn create<I: Create>(
    io: &mut I,
    parent: &[u8],
    stem: &[u8],
    mode: u32,
) -> Result<TempDir, Error> {
    let result = pinned!("adapter.rs");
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
    pinned!("directory-path.rs")
}

verus! {
pub(super) type ReservedOutput<E> = Result<Reserved<Vec<u8>,TempDir>,PublicationError<ReservationIo<E>>>;

spec fn converted<E>(seen:Lookup<bool,i32>) -> Lookup<bool,ReservationIo<E>> {
    match seen {
        Lookup::Present(value) => Lookup::Present(value),
        Lookup::Missing(errno) => Lookup::Missing(ReservationIo::Os(errno)),
        Lookup::Failed(errno) => Lookup::Failed(ReservationIo::Os(errno)),
    }
}

fn inspect<E,I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:Lookup<bool,ReservationIo<E>>)
    ensures initially_examined(abi,path@,old(io).history(),final(io).history()),
        r == converted(initial_observation(path@,final(io).history())),
        path@.contains(0) ==> r == Lookup::Failed(ReservationIo::Os(22)),
{
    match initial(io,abi,path) {
        Lookup::Present(value) => Lookup::Present(value),
        Lookup::Missing(errno) => Lookup::Missing(ReservationIo::Os(errno)),
        Lookup::Failed(errno) => Lookup::Failed(ReservationIo::Os(errno)),
    }
}

fn resolve<W:WorkingDirectory>(io:&mut W,input:&[u8]) -> (r:Result<Vec<u8>,ReservationIo<W::Error>>)
    requires old(io).observations().len() == 0, !directory_spelling(input@),
    ensures resolved_bytes(input@,final(io).observations()) == Some(match r {
        Ok(path) => Ok(path@), Err(ReservationIo::Resolve(e)) => Err(e), _ => arbitrary(),
    }),
        cwd_effect(*old(io),*final(io)),
        r matches Err(e) ==> e is Resolve,
        r matches Ok(path) ==> same_name(input@,path@),
{
    match resolve_output(io,input) {
        Ok(path) => Ok(path),
        Err(e) => Err(ReservationIo::Resolve(e)),
    }
}

fn build<E,I:Create>(io:&mut I,parent:&[u8],stem:&[u8],mode:u32) -> (r:Result<TempDir,ReservationIo<E>>)
    requires old(io).mkdirs().len() == 0, parent.len() > 0, parent@[0] == b'/',
        component(stem@), !parent@.contains(0), !stem@.contains(0),
    ensures created(final(io).mkdirs(),parent@,stem@,old(io).native_target(),mode,match r {
        Ok(dir) => Ok(dir), Err(ReservationIo::Create(e)) => Err(e), _ => arbitrary(),
    }), r matches Err(e) ==> e is Create,
        r matches Ok(dir) ==> native_mkdir::at_latest(final(io))
            && !dir.disable_cleanup && !dir.path@.contains(0) && child_named(dir.path@,parent@,stem@),
{
    match create(io,parent,stem,mode) {
        Ok(owner) => Ok(owner),
        Err(e) => Err(ReservationIo::Create(e)),
    }
}

pub(super) closed spec fn reserved<E>(input:Seq<u8>, target:Target,
    cwd:Seq<Result<Seq<u8>,E>>, stat:Seq<(StatCall,StatReply)>, attempts:Seq<Call>, r:ReservedOutput<E>,
) -> bool {
    if directory_spelling(input) {
        cwd.len() == 0 && stat.len() == 0 && attempts.len() == 0 &&
            r == Err(PublicationError::NotPublished(UnpublishedCause::InvalidPath))
    } else {
        match resolved_bytes(input,cwd) {
            Some(Err(e)) => stat.len() == 0 && attempts.len() == 0 &&
                r == publication::io_result(ResolveDestination,Err(ReservationIo::Resolve(e))),
            Some(Ok(path)) => {
                let (parent,name) = coordinates(path);
                &&& same_name(input,path)
                &&& initially_examined(target.abi(),path,Seq::empty(),stat)
                &&& match publication::destination_ok(InspectDestination,converted(initial_observation(path,stat))) {
                    Err(e) => attempts.len() == 0 && r == Err(e),
                    Ok(mode) => match r {
                        Err(PublicationError::NotPublished(UnpublishedCause::Io(
                            CreateStagingDirectory,ReservationIo::Create(e)))) =>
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

pub(super) proof fn reserved_binding<E,M:Create>(
    input:Seq<u8>, target:Target, cwd:Seq<Result<Seq<u8>,E>>, stat:Seq<(StatCall,StatReply)>,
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

proof fn different(directory:Seq<u8>,path:Seq<u8>,parent:Seq<u8>,name:Seq<u8>)
    requires entry_spelling(path,parent,name), child_named(directory,parent,chosen(name)),
        !one_dot(chosen(name)) == one_dot(name), chosen(name).len() >= 2,
    ensures directory != path,
{
    let child = directory.skip(prefix(parent).len() as int);
    fixed_dots(chosen(name),child);
    if path == prefix(parent) + name {
        if directory == path { assert(child =~= name); }
    } else if directory == path {
        assert(parent.len() == 1 && parent[0] == b'/');
        assert(directory[1] == child[0]);
        assert(path[1] == b'/');
        assert(child.contains(b'/'));
    }
}

pub(super) fn reserve_native<W:WorkingDirectory,S:PathIo,M:Create>(cwd:&mut W,stat:&mut S,mkdir:&mut M,abi:Abi,input:&[u8])
    -> (r:ReservedOutput<W::Error>)
    requires old(cwd).observations().len() == 0, old(stat).history().len() == 0, old(mkdir).mkdirs().len() == 0,
        abi == old(mkdir).native_target().abi(),
    ensures reserved(input@,old(mkdir).native_target(),final(cwd).observations(),final(stat).history(),final(mkdir).mkdirs(),r),
        r is Ok ==> native_mkdir::at_latest(final(mkdir)),
        cwd_effect(*old(cwd),*final(cwd)),
{
    proof { assert(stat.history() =~= Seq::<(StatCall,StatReply)>::empty()); }
    pinned!("reserve-native-body.rs")
}
}
