//! Refine the pinned tempfile builder and owner used by the reservation adapter.

use crate::{reservation::child_named, unix_path::prefix};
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

pub(super) enum Error<E> {
    AtPath(E, Vec<u8>),
    Exhausted(Vec<u8>),
}

verus! {
    pub(super) enum Effect<E> {
        Mkdir(Seq<u8>,u32,Result<(),E>),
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
        requires generated(name,stem,count), component(stem),
        ensures component(name),
    {
        if name.contains(b'/') {
            let i = choose|i: int| 0 <= i < name.len() && name[i] == b'/';
            if i < stem.len() {
                assert(name.take(stem.len() as int)[i] == name[i]);
                assert(stem.contains(b'/'));
            } else {
                assert(letter(name[i]));
            }
        }
    }

    pub(super) trait Linux {
        spec fn effects(&self) -> Seq<Effect<Self::Error>>;
        spec fn exists(error: Self::Error) -> bool;
        spec fn address_in_use(error: Self::Error) -> bool;
        type Error;

        fn alphanumeric(&mut self) -> (b: u8)
            ensures letter(b), final(self).effects() == old(self).effects();
        fn mkdir(&mut self, path: &[u8], mode: u32) -> (r: Result<(),Self::Error>)
            ensures final(self).effects() == old(self).effects().push(Effect::Mkdir(path@,mode,r));
        fn remove_dir_all(&mut self, path: &[u8]) -> (r: Result<(),Self::Error>)
            ensures final(self).effects() == old(self).effects().push(Effect::Remove(path@,r));
        fn collision(e: &Error<Self::Error>) -> (r: bool)
            ensures r == (e matches Error::AtPath(error,_) && Self::exists(*error));
        fn in_use(e: &Error<Self::Error>) -> (r: bool)
            ensures r == (e matches Error::AtPath(error,_) && Self::address_in_use(*error));
    }

    spec fn retry<I: Linux>(error: I::Error) -> bool { I::exists(error) || I::address_in_use(error) }

    spec fn rejected<I:Linux>(event: Effect<I::Error>, parent:Seq<u8>, stem:Seq<u8>, mode:u32) -> bool {
        event matches Effect::Mkdir(path,bits,Err(error))
            && candidate(path,parent,stem) && bits == mode && retry::<I>(error)
    }

    pub(super) closed spec fn created<I:Linux>(calls: Seq<Effect<I::Error>>, parent:Seq<u8>, stem:Seq<u8>, mode:u32,
        result:Result<TempDir,Error<I::Error>>) -> bool {
        &&& 0 < calls.len() <= NUM_RETRIES
        &&& forall|i:int| 0 <= i < calls.len()-1 ==> rejected::<I>(#[trigger] calls[i],parent,stem,mode)
        &&& match result {
            Err(Error::Exhausted(base)) => base@ == parent && calls.len() == NUM_RETRIES
                && rejected::<I>(calls.last(),parent,stem,mode),
            _ => calls.last() matches Effect::Mkdir(path,bits,reply) && bits == mode
                && candidate(path,parent,stem)
                && match (reply,result) {
                    (Ok(_),Ok(owner)) => owner.path@ == path && !owner.disable_cleanup,
                    (Err(e),Err(Error::AtPath(cause,entry))) => e == cause && entry@ == path && !retry::<I>(e),
                    _ => false,
                },
        }
    }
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
    ensures generated(r@,stem@,count as nat), final(io).effects() == old(io).effects(),)]
fn tmpname<I: Linux>(io: &mut I, stem: &[u8], suffix: &[u8], count: usize) -> Vec<u8> {
    let prefix = stem;
    let mut buf = pinned!("name-initial.rs");
    proof! { assert(buf@ =~= stem@); assert(buf@.take(stem.len() as int) =~= stem@); }
    #[verus_spec(iter => invariant generated(buf@,stem@,iter.index() as nat), io.effects() == old(io).effects(),)]
    for _ in 0..count {
        let c = io.alphanumeric();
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

#[verus_spec(r => ensures final(io).effects().len() == old(io).effects().len() + 1, match r {
    Ok(owner) => owner.path@ == path@ && owner.disable_cleanup == disable_cleanup
        && final(io).effects().drop_last() == old(io).effects()
        && (final(io).effects().last() matches Effect::Mkdir(p,mode,Ok(_))
            && p == path@ && mode == permissions.unwrap_or(0o777)),
    Err(Error::AtPath(error,entry)) => entry@ == path@
        && final(io).effects() == old(io).effects().push(Effect::Mkdir(path@,permissions.unwrap_or(0o777),Err(error))),
    _ => false,
},)]
fn make_dir<I: Linux>(
    io: &mut I,
    path: Vec<u8>,
    permissions: Option<u32>,
    disable_cleanup: bool,
) -> Result<TempDir, Error<I::Error>> {
    let mut mode = 0o777;
    if let Some(p) = permissions {
        pinned!("set-mode.rs");
    }
    proof! { assert(mode == permissions.unwrap_or(0o777)); }
    proof_decl! { let ghost at = path@; let ghost before = io.effects(); }
    let raw = io.mkdir(path.as_slice(), mode);
    proof! { assert(io.effects() == before.push(Effect::Mkdir(at,mode,raw))); }
    let result = pinned!("mkdir.rs");
    proof! {
        assert(result matches Ok(owner) ==> owner.path@ == at && owner.disable_cleanup == disable_cleanup);
        assert(result matches Err(Error::AtPath(_,entry)) ==> entry@ == at);
        assert(result is Ok ==> raw is Ok);
        assert(result matches Err(Error::AtPath(e,_)) ==> raw == Err(e));
        assert(result is Ok || result matches Err(Error::AtPath(_,_)));
    }
    result
}

#[verus_spec(r => requires old(io).effects().len() == 0, base.len() > 0, base@[0] == b'/',
        suffix.len() == 0, random_len == NUM_RAND_CHARS, !disable_cleanup, component(prefix@),
    ensures created::<I>(final(io).effects(),base@,prefix@,permissions.unwrap_or(0o777),r),)]
fn create_helper<I: Linux>(
    io: &mut I,
    base: &[u8],
    prefix: &[u8],
    suffix: &[u8],
    random_len: usize,
    permissions: Option<u32>,
    disable_cleanup: bool,
) -> Result<TempDir, Error<I::Error>> {
    let num_retries = pinned!("retries.rs");
    #[verus_spec(iter => invariant
        io.effects().len() == iter.index(), suffix.len() == 0, !disable_cleanup,
        random_len == NUM_RAND_CHARS, num_retries == NUM_RETRIES, component(prefix@),
        forall|i:int| 0 <= i < io.effects().len() ==>
            rejected::<I>(#[trigger] io.effects()[i],base@,prefix@,permissions.unwrap_or(0o777)),)]
    for _ in 0..num_retries {
        let name = tmpname(io, prefix, suffix, random_len);
        proof! { generated_component(name@,prefix@,random_len as nat); }
        let path = pinned!("candidate.rs");
        proof! {
            let root = crate::unix_path::prefix(base@);
            assert(path@.take(root.len() as int) =~= root);
            assert(path@.skip(root.len() as int) =~= name@);
            assert(candidate(path@,base@,prefix@));
        }
        proof_decl! { let ghost before = io.effects(); }
        let reply = make_dir(io, path, permissions, disable_cleanup);
        proof! {
            assert(io.effects().drop_last() =~= before);
            assert forall|i:int| 0 <= i < io.effects().len() - 1 implies
                rejected::<I>(#[trigger] io.effects()[i],base@,prefix@,permissions.unwrap_or(0o777)) by {
                assert(io.effects()[i] == before[i]);
            }
            let got = io.effects().last();
            assert(got matches Effect::Mkdir(p,bits,_) && candidate(p,base@,prefix@) && bits == permissions.unwrap_or(0o777));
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

    fn tempdir_in<I: Linux>(&self, io: &mut I, dir: &[u8]) -> (r: Result<TempDir, Error<I::Error>>)
        requires old(io).effects().len() == 0, dir.len() > 0, dir@[0] == b'/',
            self.suffix.len() == 0, self.random_len == NUM_RAND_CHARS, !self.disable_cleanup,
            component(self.prefix@),
        ensures created::<I>(final(io).effects(),dir@,self.prefix@,self.permissions.unwrap_or(0o777),r),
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

#[verus_spec(r => requires old(io).effects().len() == 0, parent.len() > 0, parent@[0] == b'/', component(stem@),
    ensures created::<I>(final(io).effects(),parent@,stem@,mode,r),
        r matches Ok(owner) ==> !owner.disable_cleanup && child_named(owner.path@,parent@,stem@),)]
pub(super) fn create<I: Linux>(
    io: &mut I,
    parent: &[u8],
    stem: &[u8],
    mode: u32,
) -> Result<TempDir, Error<I::Error>> {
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
