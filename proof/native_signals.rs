//! Project returning signal operations from the calling thread's raw receipt.

use crate::native_delivery::Mask;
use crate::native_fcntl::Target;
use crate::native_wait::Error;
pub(super) use crate::raw_sigaction::Action;
use crate::raw_sigaction::{Kernel, Restorer, default_action};
use crate::raw_signals::{effective, saved as saved_member_set};
use crate::signals::{self, KernelAction};
use crate::wake::{Observation, Scheduled};
use crate::{raw_sigaction, raw_signals};
use vstd::{iset::ISet, prelude::*};

verus! {

pub(super) open spec fn status(word:i64) -> Result<(),Error> {
    if word == 0 { Ok(()) } else { Err(Error::Os((-word) as i32)) }
}

pub(super) open spec fn applied(musl:bool,action:Action) -> KernelAction {
    raw_sigaction::accepted(raw_sigaction::installed(crate::native_task::linked(musl),action))
}

// The actor owns the only log. Retain the boundaries used by the caller
// and the userspace operands that libc may normalize before the syscall.
pub(super) struct LinuxSignalIo<K:Kernel,const MUSL:bool> {
    pub(super) native: Option<K>,
    pub(super) block: Ghost<(K,Mask)>,
    pub(super) install: Ghost<(K,K)>,
    pub(super) reinstall: Ghost<(K,Action)>,
    pub(super) reset: Ghost<(K,Mask)>,
}

impl<K:Kernel,const MUSL:bool> LinuxSignalIo<K,MUSL> {
    pub(super) open spec fn linked() -> Target { crate::native_task::linked(MUSL) }

    fn target() -> (t:Target)
        ensures t == Self::linked(),
        no_unwind
    {
        if MUSL { Target::Musl(crate::native_task::HOST) } else { Target::Gnu(crate::native_task::HOST) }
    }

    pub(super) fn new(native:K) -> (io:Self)
        ensures io.native is Some, io.chronology() == native.chronology(),
            io.child_observation() == signals::child_observation(&native),
    {
        Self { native:Some(native),block:Ghost(arbitrary()), install:Ghost(arbitrary()),
            reinstall:Ghost(arbitrary()), reset:Ghost(arbitrary()) }
    }

    pub(super) open spec fn same_setup(&self, other:&Self) -> bool {
        self.block@ == other.block@ && self.install@ == other.install@
    }
    pub(super) open spec fn same_boundaries(&self, other:&Self) -> bool {
        self.same_setup(other) && self.reinstall@ == other.reinstall@ && self.reset@ == other.reset@
    }
    pub(super) open spec fn current(&self) -> K { self.native->Some_0 }
    pub(super) open spec fn chronology(&self) -> Seq<Observation> { self.current().chronology() }
    pub(super) open spec fn ready(&self) -> K { self.install@.1 }
    pub(super) open spec fn saved_mask(entry:Mask) -> Mask {
        raw_signals::returned(Self::linked(),0,entry,true)->Ok_0->Some_0
    }
    pub(super) closed spec fn members(mask:Mask) -> ISet<i32> { effective(mask.members(),MUSL) }
    pub(super) open spec fn restorable(entry:Mask) -> ISet<i32> { effective(saved_member_set(entry.members(),MUSL),MUSL) }
    pub(super) open spec fn saved_child(prior:KernelAction) -> Action {
        raw_sigaction::observed_action(crate::native_task::linked(MUSL),prior,Restorer::Absent)
    }
    pub(super) open spec fn installed_child(action:Action) -> KernelAction { applied(MUSL,action) }
    pub(super) open spec fn default_disposition() -> KernelAction { applied(MUSL,raw_sigaction::default_input()) }
    pub(super) open spec fn child_observation(&self) -> (Mask,KernelAction) { signals::child_observation(&self.current()) }
    pub(super) open spec fn blocked(entry:K,after:K,watched:Mask,result:Result<Mask,Error>) -> bool {
        let log = after.chronology();
        let word = log.last()->Mask_1;
        &&& log == entry.chronology().push(log.last())
        &&& log.last() matches Observation::Mask(request,_,_)
            && request == raw_signals::mask_call(Self::linked(),0,watched,true)
        &&& -4095 <= word <= 0 && after.disposition(17) == entry.disposition(17)
        &&& if word == 0 {
            let saved = Self::saved_mask(entry.blocked());
            &&& result == Ok(saved) && Self::members(saved) == Self::restorable(entry.blocked())
            &&& after.blocked().members() =~= entry.blocked().members().union(Self::members(watched))
        } else { result == Err(Error::Os((-word) as i32)) && after.blocked() == entry.blocked() }
    }

    pub(super) open spec fn defaulted(&self,result:Result<Action,Error>) -> bool {
        let (before,after) = self.install@;
        let log = after.chronology();
        let word = log.last()->Action_1;
        &&& log == before.chronology().push(log.last())
        &&& log.last() matches Observation::Action(request,_,_)
            && request == raw_sigaction::action_call(Self::linked(),17,raw_sigaction::default_input(),true)
        &&& -4095 <= word <= 0 && after.blocked() == before.blocked()
        &&& if word == 0 {
            &&& result == Ok(Self::saved_child(before.disposition(17)))
            &&& after.disposition(17) == Self::default_disposition()
            &&& after.disposition(17).handler == 0 && after.disposition(17).flags & 3u64 == 0
        } else { result == Err(Error::Os((-word) as i32)) && after.disposition(17) == before.disposition(17) }
    }

    // Musl can unblock its private signals before a disposition change.
    // The action still supplies its own status and pending sample.
    #[verifier::opaque]
    pub(super) open spec fn reinstalled(&self,after:K,result:Result<(),Error>) -> bool {
        let (before,input) = self.reinstall@;
        let prior = before.chronology();
        let log = after.chronology();
        let step = log.last();
        let first = log[prior.len() as int];
        &&& step matches Observation::Action(request,word,_) && -4095 <= word <= 0
            && request == raw_sigaction::action_call(Self::linked(),17,input,false) && result == status(word)
        &&& if MUSL && input.sa_sigaction > 1 && before.first_unmask() {
            &&& first matches Observation::Mask(request,_,_)
                && request == raw_signals::mask_call(Self::linked(),1,signals::private_unmask(),false)
            &&& log == prior.push(first).push(step)
            &&& after.blocked() == if first->Mask_1 == 0 {
                raw_signals::changed(before.blocked(),1,first->Mask_0.input)
            } else { before.blocked() }
        } else { log == prior.push(step) && after.blocked() == before.blocked() }
        &&& crate::wake::guarded(&before) ==> crate::wake::at_action(before.schedule(),step)
        &&& after.disposition(17) == if result is Ok { Self::installed_child(input) } else { before.disposition(17) }
    }

    pub(super) open spec fn unmasked(&self,result:Result<(),Error>) -> bool {
        let (before,input) = self.reset@;
        let log = self.chronology();
        &&& log == before.chronology().push(log.last())
        &&& log.last() matches Observation::Mask(request,word,_) && -4095 <= word <= 0
            && request == raw_signals::mask_call(Self::linked(),2,input,false) && result == status(word)
        &&& self.current().disposition(17) == before.disposition(17)
        &&& if result is Ok { self.current().blocked().members() == Self::members(input) }
            else { self.current().blocked() == before.blocked() }
    }

    pub(super) fn block(&mut self,watched:&Mask) -> (result:Result<Mask, Error>)
        requires old(self).native is Some,
        ensures final(self).native is Some,
            final(self).block@ == (old(self).current(),*watched),
            Self::blocked(old(self).current(),final(self).current(),*watched,result),
    {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let (reply,_) = native.sigprocmask(target,0,*watched,true);
        proof { raw_signals::mask_members(target,start.blocked(),0,*watched,true); }
        self.block = Ghost((start,*watched));
        match reply { Ok(mask) => Ok(mask.unwrap()), Err(e) => Err(Error::Os(e)) }
    }

    pub(super) fn default_child(&mut self) -> (result:Result<Action, Error>)
        requires old(self).native is Some,
        ensures final(self).native is Some,
            final(self).block@ == old(self).block@,
            final(self).install@ == (old(self).current(),final(self).current()), final(self).defaulted(result),
    {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let action = default_action();
        let (reply,_) = native.sigaction(target,17,action,Some(action));
        self.install = Ghost((start,*native));
        proof {
            assert(applied(false,raw_sigaction::default_input()).flags & 3u64 == 0) by(compute_only);
            assert(applied(true,raw_sigaction::default_input()).flags & 3u64 == 0) by(compute_only);
        }
        match reply { Ok(action) => Ok(action.unwrap()), Err(e) => Err(Error::Os(e)) }
    }

    pub(super) fn restore_child(&mut self,child:&Action) -> (result:Result<(), Error>)
        requires old(self).native is Some,
        ensures final(self).native is Some,
            old(self).same_setup(final(self)),
            final(self).reinstall@ == (old(self).current(),*child),
            final(self).reinstalled(final(self).current(),result),
    {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let (reply,_) = native.sigaction(target,17,*child,None);
        proof { reveal(LinuxSignalIo::reinstalled); }
        self.reinstall = Ghost((start,*child));
        match reply { Ok(_) => Ok(()), Err(e) => Err(Error::Os(e)) }
    }

    pub(super) fn restore_mask(&mut self,mask:&Mask) -> (result:Result<(), Error>)
        requires old(self).native is Some,
        ensures final(self).native is Some,
            old(self).same_setup(final(self)), final(self).reinstall@ == old(self).reinstall@,
            final(self).reset@ == (old(self).current(),*mask), final(self).unmasked(result),
    {
        let target = Self::target();
        let native = self.native.as_mut().unwrap();
        let ghost start = *native;
        let (reply,_) = native.sigprocmask(target,2,*mask,false);
        proof { raw_signals::mask_members(target,start.blocked(),2,*mask,false); }
        self.reset = Ghost((start,*mask));
        match reply { Ok(_) => Ok(()), Err(e) => Err(Error::Os(e)) }
    }
}

// LinuxSignalIo supplies Error::Os to the parent model. The compiled
// signal helpers already return io::Error with this errno.
pub(super) fn callback_result(r:Result<(),Error>) -> (out:std::io::Result<()>)
    requires r matches Err(e) ==> e is Os,
    ensures match r {
        Ok(()) => out is Ok,
        Err(Error::Os(n)) => out matches Err(e) && crate::std_command::errno(&e)==Some(n),
        _ => false,
    }
{
    match r {
        Ok(()) => Ok(()),
        Err(Error::Os(n)) => Err(std::io::Error::from_raw_os_error(n)),
        _ => unreachable!(),
    }
}

pub(super) proof fn watches_child<K:Kernel,const MUSL:bool>()
    ensures LinuxSignalIo::<K,MUSL>::members(crate::native_delivery::watched_mask()).contains(17),
{
    crate::native_delivery::watched_mask_members();
}

// Instantiate the production driver against the raw calling thread.
fn round_trip<K:Kernel,const MUSL:bool>(kernel:K,watched:&Mask)
    -> (Result<(),Error>,signals::SignalRestoration<Error>)
{
    let mut io = LinuxSignalIo::<K,MUSL>::new(kernel);
    match signals::block(&mut io,watched) {
        Err((error,restoration)) => (Err(error),restoration),
        Ok((mask,action)) => (Ok(()),signals::restore(&mut io,&mask,&action)),
    }
}

// A caller who installed the action through this libc gets its original
// kernel disposition back, except when reinstalling the saved action fails.
pub(crate) proof fn disposition_after_return<K:Kernel,const MUSL:bool>(
    prior:&LinuxSignalIo<K,MUSL>, after:&LinuxSignalIo<K,MUSL>, input:Action, result:signals::SignalRestoration<Error>,
)
    requires signals::returned_child(prior,after,result),
        prior.child_observation().1 == applied(MUSL,input),
    ensures after.child_observation().1 == match result {
        signals::SignalRestoration::Attempted { disposition:Err(_), .. } => applied(MUSL,raw_sigaction::default_input()),
        _ => prior.child_observation().1,
    },
{
    raw_sigaction::restore_round_trip(crate::native_task::linked(MUSL),input,Restorer::Absent);
}


} // verus!
