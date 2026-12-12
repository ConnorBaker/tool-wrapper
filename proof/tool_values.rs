//! Public command assembly and ownership updates on the Tool passed to the wrapper.
use super::{Tool, caller, command_words, copy_word, native_invocation};
use crate::command_words::Image;
use crate::entry::Executable;
#[cfg(pinned_response)]
use crate::native_pipes::Lease;
use crate::staged::Owners;
use std::sync::Arc;
use vstd::{
    atomic::{PAtomicU8, PermissionU8},
    prelude::*,
    std_specs::iter::IteratorSpec,
};

macro_rules! source {
    ($name:literal) => {
        include!(concat!(env!("PUBLIC_EXEC"), "/", $name, ".rs"))
    };
}

verus! {

struct PreparedArgs<F> {
    args: Vec<Vec<u8>>,
    inputs: Owners<Arc<F>>,
}

impl<F> PreparedArgs<F> {
    fn new(args: Vec<Vec<u8>>, inputs: Owners<Arc<F>>) -> (r: Self)
        ensures r.args == args, r.inputs == inputs,
    { source!("prepared") }
}

fn parts<F>(value: PreparedArgs<F>) -> (r: (Vec<Vec<u8>>, Vec<Arc<F>>))
    ensures r == (value.args, value.inputs.0),
{ (value.args, value.inputs.0) }

impl<F> Owners<Arc<F>> {
    fn apply_args(&mut self, args: &mut Vec<Vec<u8>>, prepared: Option<PreparedArgs<F>>)
        ensures match prepared {
            None => *final(args) == *old(args) && *final(self) == *old(self),
            Some(p) => *final(args) == p.args && final(self).0@ == old(self).0@ + p.inputs.0@,
        },
    { source!("apply_args") }
}

impl<F> Tool<Owners<Arc<F>>> {
    fn with_prepared_args(mut self, prepared: Option<PreparedArgs<F>>) -> (r: Self)
        ensures match prepared {
            None => r == self,
            Some(p) => r == (Tool { args: p.args, inputs: r.inputs, ..self })
                && r.inputs.0@ == self.inputs.0@ + p.inputs.0@,
        },
    { source!("with_prepared") }
}

#[cfg(pinned_response)]
impl Tool<Owners<Arc<Lease>>> {
    pub(crate) open spec fn prepared<F:OpenFile>(&self,prior:&Self,args:Vec<Vec<u8>>,owners:Owners<Arc<F>>) -> bool {
        &&& *self == (Tool {args,inputs:self.inputs,..*prior})
        &&& self.inputs.0@ == prior.inputs.0@ + owners.0@.map_values(|f:Arc<F>| Lease::view_of(f))
    }

    pub(crate) fn prepare<F:OpenFile>(self,args:Vec<Vec<u8>>,owners:&Owners<Arc<F>>) -> (r:Self)
        ensures r.prepared(&self,args,*owners),
    {
        let files = Lease::inputs(owners.0.as_slice());
        self.with_prepared_args(Some(PreparedArgs::new(args,Owners(files))))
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

impl<F> Tool<F> {
    fn name(&self) -> (r: &[u8]) ensures r@ == self.name@, { source!("tool_name") }
    fn argv0(&self) -> (r: &[u8]) ensures r@ == self.argv0@, { source!("tool_argv0") }
    fn installed_path(&self) -> (r: &[u8]) ensures r@ == self.installed@, { source!("tool_installed_path") }
    fn vendor(&self) -> (r: &[u8]) ensures r@ == self.vendor@, { source!("tool_vendor") }
    fn launcher_options(&self) -> (r: &[Vec<u8>]) ensures r@ == self.launcher_options@, { source!("tool_launcher_options") }

    fn use_installed_name(&mut self)
        ensures final(self).argv0@ == old(self).installed@,
            *final(self) == (Tool { argv0: final(self).argv0, ..*old(self) }),
    { source!("use_installed") }

    fn set_vendor(&mut self, vendor: Vec<u8>)
        ensures *final(self) == (Tool { vendor, ..*old(self) }),
    { source!("set_vendor") }

    fn command_from<'a,C: Image<Inputs=F>,S: Incoming<'a>>(&self, word: &PAtomicU8,
        permission: &mut Tracked<PermissionU8>, args: S, received: &mut Ghost<Option<S::Iter>>) -> (cmd: C)
        requires args.usable(), word.id() == old(permission)@.id(),
        ensures cmd.materialized(), word.id() == final(permission)@.id(), cmd.program() == self.vendor@,
            final(received)@ matches Some(iter) && {
                &&& args.yields(iter)
                &&& iter.produces().all(|p| p)
                &&& exists|state:caller::CallerState| caller::decodes(old(permission)@.value(),state)
                    && cmd.settings() == command_words::settings(self.argv0@,state,self.inputs,
                        iter.remaining().map_values(|w:&[u8]| w@))
            },
    { source!("tool_command_from") }

    pub(crate) fn command<C: Image<Inputs=F>>(&self, word: &PAtomicU8, permission: &mut Tracked<PermissionU8>,
        args: &[Vec<u8>]) -> (cmd: C)
        requires word.id() == old(permission)@.id(),
        ensures cmd.materialized(), cmd.program() == self.vendor@, word.id() == final(permission)@.id(),
            exists|state:caller::CallerState| caller::decodes(old(permission)@.value(),state)
                && cmd.settings() == command_words::settings(self.argv0@,state,self.inputs,args@.map_values(|w:Vec<u8>| w@)),
    {
        let words = command_words::borrowed(args);
        let mut received = Ghost(None);
        let command = source!("tool_command");
        proof {
            assert(words.remaining().map_values(|w:&[u8]| w@) =~= args@.map_values(|w:Vec<u8>| w@));
        }
        command
    }
}
}

use crate::{command_runtime::materialization, staged::OpenFile};
verus! {
// Instantiate the public builder with the pinned Unix implementation. The
// prepared owner list is the same value presented to the staged hook adapter.
impl<F:OpenFile> Tool<Owners<Arc<F>>> {
    fn native_command_from<'a,S:Incoming<'a>>(&self,word:&PAtomicU8,permission:&mut Tracked<PermissionU8>,
        args:S,received:&mut Ghost<Option<S::Iter>>)->(image:materialization::Physical<F>)
        requires args.usable(),word.id()==old(permission)@.id(),
        ensures image.captured()==(if self.inputs.0.len()==0 {Seq::empty()} else {seq![self.inputs.0@]}),
            exists|s:caller::CallerState| #[trigger] caller::decodes(old(permission)@.value(),s)
                && image.restoration()==crate::command_runtime::caller_hooks(s),
            final(received)@ matches Some(iter) && args.yields(iter) &&
            image.output()==materialization::expected(self.vendor@,self.argv0@,iter.remaining().map_values(|s:&[u8]|s@)),
    {
        let image:materialization::Physical<F>=self.command_from(word,permission,args,received);
        let ghost words=received@.unwrap().remaining().map_values(|s:&[u8]|s@);
        let ghost state=choose|s:caller::CallerState| #[trigger] caller::decodes(old(permission)@.value(),s)
            && image.settings()==command_words::settings(self.argv0@,s,self.inputs,words);
        let _observed=image.inspect();
        proof { image.identifies(self.argv0@,state,self.inputs,words); }
        image
    }
}
}
