//! Returning sigaction on the supported Linux signal numbers.
use crate::native_commit::Abi;
use crate::native_delivery::Mask;
use crate::native_fcntl::Target;
use crate::raw_signals::{self, MaskKernel, changed};
pub(crate) use crate::signals::{KernelAction, Restorer};
use crate::wake::{self, Observation, PendingSample, Scheduled};
use vstd::{iset::ISet, prelude::*};

#[verus_verify(dual_spec(default_input), open)]
#[verus_spec(r => ensures r == default_input(), no_unwind)]
pub(crate) fn default_action() -> Action {
    Action {
        sa_sigaction: 0,
        sa_mask: Mask { word: 0 },
        sa_flags: 0,
        sa_restorer: Restorer::Absent,
    }
}

verus! {

#[derive(Clone, Copy)]
pub(crate) struct Action {
    pub(crate) sa_sigaction: usize,
    pub(crate) sa_mask: Mask,
    pub(crate) sa_flags: u32,
    pub(crate) sa_restorer: Restorer,
}

pub(crate) open spec fn installed(target:Target,a:Action) -> KernelAction {
    let restorer = match target {
        Target::Gnu(Abi::Arm) => if a.sa_flags & 0x04000000u32 != 0 { a.sa_restorer } else { Restorer::Unspecified },
        Target::Gnu(Abi::X86) => Restorer::GnuRt,
        Target::Musl(abi) => if abi is X86 || a.sa_flags & 4u32 != 0 { Restorer::MuslRt } else { Restorer::Musl },
    };
    let flags = match target {
        Target::Gnu(Abi::Arm) => a.sa_flags as u64,
        Target::Gnu(Abi::X86) => a.sa_flags as u64 | 0x04000000u64,
        Target::Musl(_) => ((a.sa_flags as i32) as i64) as u64 | 0x04000000u64,
    };
    KernelAction { handler:a.sa_sigaction, flags, restorer, mask:a.sa_mask }
}

pub(crate) open spec fn accepted(a:KernelAction) -> KernelAction {
    KernelAction {
        flags:a.flags & 0xdc000807u64,
        mask:Mask { word:a.mask.word & !0x40100u64 },
        ..a
    }
}

pub(crate) open spec fn observed_action(target:Target,a:KernelAction,original:Restorer) -> Action {
    Action {
        sa_sigaction:a.handler, sa_mask:a.mask, sa_flags:(a.flags & 0xdc000807u64) as u32,
        sa_restorer:if target is Gnu { a.restorer } else { original },
    }
}

// Restoring an action observed through the same libc restores the kernel
// projection of an action that libc installed. An inactive restorer carries
// no value in this projection.
pub(crate) proof fn restore_round_trip(target:Target,input:Action,storage:Restorer)
    ensures ({
        let initial = accepted(installed(target,input));
        let saved = observed_action(target,initial,storage);
        accepted(installed(target,saved)) == initial
    }),
{
    let raw = installed(target,input);
    let raw_flags = raw.flags;
    let mask = raw.mask.word;
    let seen = (raw_flags & 0xdc000807u64) as u32;
    assert((mask & !0x40100u64) & !0x40100u64 == mask & !0x40100u64) by(bit_vector);
    assert(((seen as u64) & 0xdc000807u64) == raw_flags & 0xdc000807u64)
        by(bit_vector) requires seen == (raw_flags & 0xdc000807u64) as u32;
    assert((seen & 4u32 != 0) == (raw_flags & 4u64 != 0))
        by(bit_vector) requires seen == (raw_flags & 0xdc000807u64) as u32;
    assert((seen & 0x04000000u32 != 0) == (raw_flags & 0x04000000u64 != 0))
        by(bit_vector) requires seen == (raw_flags & 0xdc000807u64) as u32;
    let flags = input.sa_flags;
    if !(target is Gnu && target.abi() is Arm) {
        assert(raw_flags & 0x04000000u64 != 0) by(bit_vector)
            requires raw_flags == flags as u64 | 0x04000000u64
                || raw_flags == flags as i32 as i64 as u64 | 0x04000000u64;
        assert((((seen as i32 as i64 as u64) | 0x04000000u64) & 0xdc000807u64) ==
            (raw_flags & 0xdc000807u64))
            by(bit_vector) requires seen == (raw_flags & 0xdc000807u64) as u32,
                raw_flags & 0x04000000u64 != 0;
        assert((((seen as u64) | 0x04000000u64) & 0xdc000807u64) == (raw_flags & 0xdc000807u64))
            by(bit_vector) requires seen == (raw_flags & 0xdc000807u64) as u32,
                raw_flags & 0x04000000u64 != 0;
    }
    assert((flags & 4u32 != 0) == (raw_flags & 4u64 != 0))
        by(bit_vector) requires raw_flags == flags as u64 || raw_flags == flags as u64 | 0x04000000u64
            || raw_flags == flags as i32 as i64 as u64 | 0x04000000u64;
    if target is Gnu && target.abi() is Arm {
        assert((flags & 0x04000000u32 != 0) == (raw_flags & 0x04000000u64 != 0))
            by(bit_vector) requires raw_flags == flags as u64;
    }
}

pub(crate) open spec fn admitted(sig:i32) -> bool { 1 <= sig <= 64 }
pub(crate) open spec fn default_ignores(sig:i32) -> bool { matches!(sig, 17 | 18 | 23 | 28) }
pub(crate) open spec fn immutable(sig:i32) -> bool { matches!(sig, 9 | 19) }

pub(crate) open spec fn purged(sig:i32,handler:usize,pending:ISet<i32>) -> ISet<i32> {
    if handler == 1 || handler == 0 && default_ignores(sig) { pending.remove(sig) } else { pending }
}

pub(crate) struct ActionCall {
    pub(crate) number:u32,
    pub(crate) signal:i32,
    pub(crate) input:KernelAction,
    pub(crate) collect:bool,
    pub(crate) bytes:usize,
}

pub(crate) open spec fn action_call(target:Target,sig:i32,a:Action,collect:bool) -> ActionCall {
    ActionCall {
        number: if target.abi() is Arm { 134 } else { 13 }, signal:sig,
        input:installed(target,a), collect, bytes:8,
    }
}

pub(crate) trait Kernel: MaskKernel {
    spec fn first_unmask(&self) -> bool;

    // A returning libc call publishes the installed disposition and receipt
    // together. Musl may first unblock its private thread signals.
    fn sigaction(&mut self,target:Target,sig:i32,input:Action,out:Option<Action>)
        -> (r:(Result<Option<Action>,i32>,Ghost<PendingSample>))
        requires admitted(sig),
        ensures ({
            let log = final(self).chronology();
            let step = log.last();
            let word = step->Action_1;
            let installed = action_call(target,sig,input,out is Some);
            &&& step == Observation::Action(installed,word,r.1@)
            &&& -4095 <= word <= 0
            &&& immutable(sig) ==> word == -22
            &&& r.0 == projected(target,word,old(self).disposition(sig),out)
            &&& final(self).disposition(sig) == if r.0 is Ok { accepted(installed.input) } else { old(self).disposition(sig) }
            &&& final(self).owner() == old(self).owner()
            &&& wake::prefix(old(self).chronology(),log)
            &&& (sig != 17 ==> final(self).disposition(17) == old(self).disposition(17))
            &&& (sig == 17 && wake::guarded(old(self)) ==> wake::at_action(old(self).schedule(),step))
            &&& (sig != 17 && wake::guarded(old(self)) ==> wake::undisturbed(old(self),final(self)))
            &&& ((target is Musl && input.sa_sigaction > 1 && old(self).first_unmask()) ==> {
                let unmask = raw_signals::mask_call(target,1,Mask { word:0x300000000 },false);
                let call = log[old(self).chronology().len() as int];
                let reply = call->Mask_1;
                &&& call matches Observation::Mask(request,_,_) && request == unmask
                &&& log == old(self).chronology().push(call).push(step)
                &&& final(self).blocked() == if reply == 0 { changed(old(self).blocked(),1,unmask.input) } else { old(self).blocked() }
                &&& !final(self).first_unmask()
            })
            &&& ((target is Gnu || input.sa_sigaction <= 1 || !old(self).first_unmask()) ==>
                final(self).blocked() == old(self).blocked() && log == old(self).chronology().push(step))
        }),
        no_unwind;
}

pub(crate) open spec fn projected(target:Target,raw:i64,previous:KernelAction,out:Option<Action>)
    -> Result<Option<Action>,i32>
{
    if raw == 0 {
        Ok(match out { Some(old) => Some(observed_action(target,previous,old.sa_restorer)), None => None })
    } else { Err((-(raw as int)) as i32) }
}

}
