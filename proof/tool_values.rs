//! Public command assembly and ownership updates on the Tool passed to the wrapper.
use super::{Tool, caller, native_invocation};
use crate::command_words;
use crate::native_pipes::Command as NativeCommand;
use crate::public_producer::tool_image;
use crate::staged::InputFiles;
use crate::tool::{PreparedArgs, prepared_selection};
use vstd::{
    atomic::{PAtomicU8, PermissionU8},
    prelude::*,
    std_specs::iter::IteratorSpec,
};

verus! {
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

impl Tool {
    pub(crate) fn transferred(
        &self, state:caller::CallerState, capture:Ghost<u8>, identity:Ghost<int>,
        prepared:Option<PreparedArgs>,
    ) -> (command:NativeCommand)
        requires caller::decodes(capture@,state),
        ensures crate::supervised_command::admissible_native(&command),
            exists|words:Seq<Vec<u8>>,files:InputFiles|
                #[trigger] prepared_selection(self.args@,prepared,words,files)
                    && tool_image(self,files.0@,words.map_values(|w:Vec<u8>| w@),capture@,identity@,&command),
    {
        self.prepared_command(prepared, |args:&[Vec<u8>], files:InputFiles| -> (r:NativeCommand)
            ensures tool_image(self,files.0@,args@.map_values(|w:Vec<u8>| w@),capture@,identity@,&r),
                crate::supervised_command::admissible_native(&r),
        {
            self.assemble_slice(state,capture,identity,files,args)
        })
    }

    fn command_from<'a, S: Incoming<'a>>(&self, word: &PAtomicU8,
        permission: &mut Tracked<PermissionU8>, args: S, received: &mut Ghost<Option<S::Iter>>, identity:Ghost<int>) -> (image: NativeCommand)
        requires args.usable(), word.id() == old(permission)@.id(),
        ensures word.id() == final(permission)@.id(),
            final(received)@ matches Some(iter) && {
                &&& args.yields(iter)
                &&& iter.produces().all(|p| p)
                &&& tool_image(self,Seq::empty(),iter.remaining().map_values(|w:&[u8]| w@),
                    old(permission)@.value(),identity@,&image)
                &&& exists|state:caller::CallerState| #[trigger] caller::decodes(old(permission)@.value(),state)
                    && image.line.restores(state)
            },
    {
        let state = native_invocation::load(word,Tracked(permission.borrow()));
        let words = observe(args,word,permission,received);
        self.assemble(state,Ghost(old(permission)@.value()),identity,InputFiles::default(),words)
    }

    pub(crate) fn command(&self, word: &PAtomicU8, permission: &mut Tracked<PermissionU8>,
        args: &[Vec<u8>],identity:Ghost<int>) -> (image: NativeCommand)
        requires word.id() == old(permission)@.id(),
        ensures word.id() == final(permission)@.id(),
            tool_image(self,Seq::empty(),args@.map_values(|w:Vec<u8>| w@),old(permission)@.value(),identity@,&image),
            exists|state:caller::CallerState| #[trigger] caller::decodes(old(permission)@.value(),state)
                && image.line.restores(state),
    {
        let words = command_words::borrowed(args);
        let mut received = Ghost(None);
        let image = self.command_from(word,permission,Already(words),&mut received,identity);
        proof {
            assert(words.remaining().map_values(|w:&[u8]| w@) =~= args@.map_values(|w:Vec<u8>| w@));
        }
        image
    }
}
}
