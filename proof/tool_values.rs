//! Public command assembly and ownership updates on the Tool passed to the wrapper.
use super::{Tool, caller, native_invocation};
use crate::command_words;
use crate::native_pipes::Lease;
use crate::staged::{OpenFile, Owners};
use crate::command_runtime::materialization::{self, Physical};
use crate::tool::PreparedArgs;
use std::sync::Arc;
use vstd::{
    atomic::{PAtomicU8, PermissionU8},
    prelude::*,
    std_specs::iter::IteratorSpec,
};

use std::os::unix::ffi::OsStrExt;
verus! {
impl Tool<Owners<Arc<Lease>>> {
    pub(crate) open spec fn prepared<F:OpenFile>(&self,prior:&Self,args:Vec<Vec<u8>>,owners:Owners<Arc<F>>) -> bool {
        &&& *self == (Tool {args,inputs:self.inputs,..*prior})
        &&& self.keeps_names(prior)
        &&& self.inputs.0@ == prior.inputs.0@ + owners.0@.map_values(|f:Arc<F>| Lease::view_of(f))
    }

    pub(crate) fn prepare<F:OpenFile>(self,args:Vec<Vec<u8>>,owners:&Owners<Arc<F>>) -> (r:Self)
        ensures r.prepared(&self,args,*owners),
    {
        let files = Lease::inputs(owners.0.as_slice());
        let r = self.with_prepared_args(Some(PreparedArgs::new(args,Owners(files))));
        proof { r.prepared_parts(self,args,Owners(files)); }
        r
    }
}

// Conversion is a caller operation. Its result may depend on outside state;
// it may even change the saved byte before the iterator yields any words.
trait Incoming<'a>: Sized {
    type Iter: Iterator<Item = &'a [u8]>;
    #[verifier::prophetic]
    spec fn usable(&self) -> bool;
    spec fn yields(&self, iter: Self::Iter) -> bool;

    fn into_iter(self, word: &PAtomicU8, permission: &mut Tracked<PermissionU8>) -> (r: Self::Iter)
        requires self.usable(), word.id() == old(permission)@.id(),
        ensures word.id() == final(permission)@.id(), self.yields(r),
            r.obeys_prophetic_iter_laws(), r.decrease() is Some;
}

struct Already<I>(I);

impl<'a,I: Iterator<Item = &'a [u8]>> Incoming<'a> for Already<I> {
    type Iter = I;
    #[verifier::prophetic]
    closed spec fn usable(&self) -> bool { self.0.obeys_prophetic_iter_laws() && self.0.decrease() is Some }
    closed spec fn yields(&self, iter:I) -> bool { iter == self.0 }
    fn into_iter(self, _word: &PAtomicU8, _permission: &mut Tracked<PermissionU8>) -> I { self.0 }
}

fn observe<'a,S: Incoming<'a>>(args: S, word: &PAtomicU8, permission: &mut Tracked<PermissionU8>,
    received: &mut Ghost<Option<S::Iter>>) -> (iter: S::Iter)
    requires args.usable(), word.id() == old(permission)@.id(),
    ensures word.id() == final(permission)@.id(), final(received)@ == Some(iter), args.yields(iter),
        iter.obeys_prophetic_iter_laws(), iter.decrease() is Some,
{
    let iter = args.into_iter(word,permission);
    proof { *received = Ghost(Some(iter)); }
    iter
}

impl<F: OpenFile> Tool<Owners<Arc<F>>> {
    fn command_from<'a, S: Incoming<'a>>(&self, word: &PAtomicU8,
        permission: &mut Tracked<PermissionU8>, args: S, received: &mut Ghost<Option<S::Iter>>) -> (image: Physical<F>)
        requires args.usable(), word.id() == old(permission)@.id(),
        ensures word.id() == final(permission)@.id(),
            final(received)@ matches Some(iter) && {
                &&& args.yields(iter)
                &&& iter.produces().all(|p| p)
                &&& exists|state:caller::CallerState| #[trigger] caller::decodes(old(permission)@.value(),state)
                    && image.matches(self.vendor_bytes(),self.argv0_bytes(),state,self.inputs,
                        iter.remaining().map_values(|w:&[u8]| w@))
            },
    {
        let state = native_invocation::load(word,Tracked(permission.borrow()));
        let words = observe(args,word,permission,received);
        materialization::assemble(self.vendor().as_os_str().as_bytes(),self.argv0().as_bytes(),state,&self.inputs,words)
    }

    pub(crate) fn command(&self, word: &PAtomicU8, permission: &mut Tracked<PermissionU8>,
        args: &[Vec<u8>]) -> (image: Physical<F>)
        requires word.id() == old(permission)@.id(),
        ensures word.id() == final(permission)@.id(),
            exists|state:caller::CallerState| #[trigger] caller::decodes(old(permission)@.value(),state)
                && image.matches(self.vendor_bytes(),self.argv0_bytes(),state,self.inputs,args@.map_values(|w:Vec<u8>| w@)),
    {
        let words = command_words::borrowed(args);
        let mut received = Ghost(None);
        let image = self.command_from(word,permission,Already(words),&mut received);
        proof {
            assert(words.remaining().map_values(|w:&[u8]| w@) =~= args@.map_values(|w:Vec<u8>| w@));
        }
        image
    }
}
}
