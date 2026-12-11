//! Refine the pinned tempfile builder and owner used by the reservation adapter.

use crate::{native_fcntl::Target, native_mkdir, reservation::child_named, unix_path::prefix};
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

verus! {
    pub(super) enum Effect<E> {
        Remove(Seq<u8>,Result<(),E>),
    }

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

    pub(super) trait Linux {
        spec fn effects(&self) -> Seq<Effect<Self::Error>>;
        type Error;
        fn remove_dir_all(&mut self, path: &[u8]) -> (r: Result<(),Self::Error>)
            ensures final(self).effects() == old(self).effects().push(Effect::Remove(path@,r));
    }

    pub(super) trait Create: native_mkdir::Kernel {
        spec fn native_target(&self) -> Target;
        fn target(&self) -> (r:Target)
            ensures r == self.native_target();
        fn initial_seed(&mut self) -> u64
            ensures final(self).history() == old(self).history(),
                final(self).native_target() == old(self).native_target();
    }

    type Call = (native_mkdir::Request,Seq<u8>,i64);

    spec fn retry(raw:i64) -> bool {
        raw == -(native_mkdir::EEXIST as i64) || raw == -(native_mkdir::EADDRINUSE as i64)
    }

    spec fn attempted(event:Call, parent:Seq<u8>, stem:Seq<u8>, target:Target, mode:u32) -> bool {
        event.0 == native_mkdir::arguments(target.abi(),mode) && candidate(event.1,parent,stem)
    }

    spec fn rejected(event:Call, parent:Seq<u8>, stem:Seq<u8>, target:Target, mode:u32) -> bool {
        attempted(event,parent,stem,target,mode) && retry(event.2)
    }

    pub(super) closed spec fn created(calls:Seq<Call>, parent:Seq<u8>, stem:Seq<u8>,
        target:Target, mode:u32, result:Result<TempDir,Error>) -> bool {
        &&& 0 < calls.len() <= NUM_RETRIES
        &&& forall|i:int| 0 <= i < calls.len()-1 ==> rejected(#[trigger] calls[i],parent,stem,target,mode)
        &&& attempted(calls.last(),parent,stem,target,mode)
        &&& match result {
            Err(Error::Exhausted(base)) => base@ == parent && calls.len() == NUM_RETRIES && retry(calls.last().2),
            Ok(owner) => owner.path@ == calls.last().1 && !owner.disable_cleanup && calls.last().2 == 0,
            Err(Error::AtPath(cause,entry)) => entry@ == calls.last().1
                && native_mkdir::result(calls.last().2) == Err(cause) && !retry(calls.last().2),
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
        let (request, at, raw) = final(io).history().last();
        &&& final(io).history() == old(io).history().push((request,at,raw))
        &&& request == native_mkdir::arguments(target.abi(),permissions.unwrap_or(0o777))
        &&& at == path@
        &&& -4095 <= raw <= 0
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

#[verus_spec(r => requires old(io).history().len() == 0, base.len() > 0, base@[0] == b'/',
        !base@.contains(0), !prefix@.contains(0), suffix.len() == 0, random_len == NUM_RAND_CHARS,
        !disable_cleanup, component(prefix@),
    ensures created(final(io).history(),base@,prefix@,old(io).native_target(),permissions.unwrap_or(0o777),r),)]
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
        io.history().len() == iter.index(), target == old(io).native_target(), suffix.len() == 0, !disable_cleanup,
        random_len == NUM_RAND_CHARS, num_retries == NUM_RETRIES, component(prefix@), mode == permissions.unwrap_or(0o777),
        !base@.contains(0), !prefix@.contains(0),
        forall|i:int| 0 <= i < io.history().len() ==>
            rejected(#[trigger] io.history()[i],base@,prefix@,target,mode),)]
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
        proof_decl! { let ghost before = io.history(); }
        let reply = make_dir(io, target, path, permissions, disable_cleanup);
        proof! {
            assert(io.history().drop_last() =~= before);
            assert forall|i:int| 0 <= i < io.history().len() - 1 implies
                rejected(#[trigger] io.history()[i],base@,prefix@,target,mode) by {
                assert(io.history()[i] == before[i]);
            }
            assert(attempted(io.history().last(),base@,prefix@,target,mode));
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
        requires old(io).history().len() == 0, dir.len() > 0, dir@[0] == b'/', !dir@.contains(0),
            self.suffix.len() == 0, self.random_len == NUM_RAND_CHARS, !self.disable_cleanup,
            component(self.prefix@), !self.prefix@.contains(0),
        ensures created(final(io).history(),dir@,self.prefix@,old(io).native_target(),self.permissions.unwrap_or(0o777),r),
    { pinned!("tempdir.rs") }
}

impl TempDir {
    pub(super) fn path(&self) -> (r: &[u8]) ensures r@ == self.path@, { pinned!("owner-path.rs") }

    pub(super) fn drop<I: Linux>(self, io: &mut I)
        ensures if self.disable_cleanup { final(io).effects() == old(io).effects() } else {
            exists|r:Result<(),I::Error>| #![auto] final(io).effects() == old(io).effects().push(Effect::Remove(self.path@,r))
        },
    { pinned!("owner-drop.rs") }
}

}

#[verus_spec(r => requires old(io).history().len() == 0, parent.len() > 0, parent@[0] == b'/', component(stem@),
        !parent@.contains(0), !stem@.contains(0),
    ensures created(final(io).history(),parent@,stem@,old(io).native_target(),mode,r),
        r matches Ok(owner) ==> !owner.disable_cleanup && child_named(owner.path@,parent@,stem@),)]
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
