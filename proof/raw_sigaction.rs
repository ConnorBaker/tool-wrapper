//! Returning sigaction on the dispositions used by supervision and job control.
use crate::native_commit::{Abi, musl_return};
use crate::native_delivery::Mask;
use crate::native_fcntl::Target;
use crate::native_pipes::gnu_return;
use crate::raw_signals::{MaskCall, MaskKernel, changed};
pub(crate) use crate::signals::{KernelAction, Restorer};
use crate::wake::{self, PendingSample, Scheduled};
use vstd::{iset::ISet, prelude::*};

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("RAW_SIGNALS"), "/", $name, ".rs"))
    };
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

fn gnu_action(a:Action,abi:Abi) -> (raw:KernelAction)
    ensures raw == installed(Target::Gnu(abi),a),
    no_unwind
{
    let mut raw = pinned!("gnu-action-fields");
    match abi {
        Abi::Arm => pinned!("gnu-arm-restorer"),
        Abi::X86 => pinned!("gnu-x86-restorer"),
    }
    raw
}

fn musl_flags(value:u32) -> (flags:u64)
    ensures flags == ((value as i32) as i64) as u64,
    no_unwind
{
    let signed = #[verifier::truncate] (value as i32);
    #[verifier::truncate] ((signed as i64) as u64)
}

fn musl_action(a:Action,abi:Abi) -> (raw:KernelAction)
    ensures raw == installed(Target::Musl(abi),a),
    no_unwind
{
    pinned!("musl-action-fields")
}

fn kernel_flags(flags:u64) -> (r:u64)
    ensures r == flags & 0xdc000807u64, r <= 0xffffffffu64,
    no_unwind
{
    assert(pinned!("kernel-action-flags") == 0xdc000807u64) by(bit_vector);
    let r = flags & pinned!("kernel-action-flags");
    assert((flags & 0xdc000807u64) <= 0xffffffffu64) by(bit_vector);
    r
}

fn receive(target:Target, raw:KernelAction, out:Action) -> (prior:Action)
    ensures prior == observed_action(target,raw,out.sa_restorer),
    no_unwind
{
    let flags = kernel_flags(raw.flags) as u32;
    match target {
        Target::Gnu(_) => pinned!("gnu-action-saved"),
        Target::Musl(_) => pinned!("musl-action-saved"),
    }
}

pub(crate) open spec fn admitted(sig:i32) -> bool { sig == 17 || sig == 20 || sig == 21 || sig == 22 }
pub(crate) open spec fn purged(sig:i32,handler:usize,pending:ISet<i32>) -> ISet<i32> {
    if handler == 1 || (handler == 0 && sig == 17) { pending.remove(sig) } else { pending }
}

fn purge_on_install(sig:i32,handler:usize) -> (purge:bool)
    requires admitted(sig),
    ensures purge == (handler == 1 || (handler == 0 && sig == 17)),
    no_unwind
{
    let default_ignored = pinned!("kernel-default-ignored");
    pinned!("kernel-ignored-action")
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

pub(crate) struct RawReply {
    pub(crate) word:i64,
    pub(crate) previous:Option<KernelAction>,
    pub(crate) pending:Ghost<PendingSample>,
}

pub(crate) trait Kernel: MaskKernel {
    spec fn actions(&self) -> Seq<(ActionCall,i64,PendingSample)>;
    spec fn incidental_masks(&self) -> Seq<(MaskCall,i64)>;
    spec fn first_unmask(&self) -> bool;

    // Returning raw operations are the scheduling boundary. The calling
    // thread owns its signal configuration, and no other receiver drains its
    // blocked SIGCHLD while the live wait guard remains in place.
    // musl's bookkeeping of caught handlers and its initial unmask flag.
    fn caught_handler(&mut self,sig:i32) -> (unmask:bool)
        ensures unmask == old(self).first_unmask(),
            final(self).blocked() == old(self).blocked(), final(self).pending() == old(self).pending(),
            final(self).actions() == old(self).actions(),
            final(self).incidental_masks() == old(self).incidental_masks(),
            final(self).owner() == old(self).owner(), final(self).chronology() == old(self).chronology(),
            forall|n:i32| #[trigger] final(self).disposition(n) == old(self).disposition(n),
            final(self).schedule() == old(self).schedule(),
        no_unwind;

    fn initial_unmask(&mut self,sig:i32,number:u32,how:i32,input:Mask,bytes:usize) -> (raw:i64)
        requires how == 1,
        ensures -4095 <= raw <= 0,
            final(self).incidental_masks() == old(self).incidental_masks().push(
                (MaskCall { number,how,input,copy_previous:false,bytes },raw)),
            final(self).blocked() == if raw == 0 { changed(old(self).blocked(),how,input) } else { old(self).blocked() },
            final(self).actions() == old(self).actions(),
            final(self).owner() == old(self).owner(), final(self).chronology() == old(self).chronology(),
            forall|n:i32| #[trigger] final(self).disposition(n) == old(self).disposition(n),
            wake::same_guard(old(self),final(self)) && wake::guarded(old(self))
                ==> wake::undrained(old(self).schedule(),final(self).schedule()),
        no_unwind;

    fn mark_unmasked(&mut self,sig:i32)
        ensures !final(self).first_unmask(), final(self).blocked() == old(self).blocked(),
            final(self).actions() == old(self).actions(),
            final(self).incidental_masks() == old(self).incidental_masks(),
            final(self).owner() == old(self).owner(), final(self).chronology() == old(self).chronology(),
            forall|n:i32| #[trigger] final(self).disposition(n) == old(self).disposition(n),
            final(self).schedule() == old(self).schedule(),
        no_unwind;

    fn rt_sigaction(&mut self,number:u32,signal:i32,input:KernelAction,collect:bool,bytes:usize)
        -> (r:RawReply)
        requires admitted(signal),
        ensures -4095 <= r.word <= 0, bytes != 8 ==> r.word == -22,
            final(self).first_unmask() == old(self).first_unmask(),
            final(self).blocked() == old(self).blocked(),
            final(self).incidental_masks() == old(self).incidental_masks(),
            final(self).actions() == old(self).actions().push(
                (ActionCall { number,signal,input,collect,bytes },r.word,r.pending@)),
            r.previous == if r.word == 0 && collect { Some(old(self).disposition(signal)) } else { None },
            final(self).disposition(signal) == if r.word == 0 {
                accepted(input)
            } else { old(self).disposition(signal) },
            final(self).owner() == old(self).owner(), final(self).chronology() == old(self).chronology(),
            forall|n:i32| n != signal ==> #[trigger] final(self).disposition(n) == old(self).disposition(n),
            wake::pending_effect(old(self).schedule(),final(self).schedule(),r.pending@,
                if r.word == 0 { purged(signal,input.handler,r.pending@.signals) } else { r.pending@.signals },
                wake::guarded(old(self)),wake::guarded(final(self))),
        no_unwind;
}

pub(crate) open spec fn projected(target:Target,raw:i64,previous:KernelAction,out:Option<Action>)
    -> Result<Option<Action>,i32>
{
    if raw == 0 {
        Ok(match out { Some(old) => Some(observed_action(target,previous,old.sa_restorer)), None => None })
    } else { Err((-(raw as int)) as i32) }
}

proof fn preserves_child_bit(before:Mask,after:Mask,raw:i64)
    requires after == if raw == 0 { changed(before,1,Mask { word:0x300000000 }) } else { before },
    ensures before.members().contains(17) == after.members().contains(17),
{
    let prior = before.word;
    let next = after.word;
    assert((1u64 << 16u32) == 0x10000u64) by(bit_vector);
    assert(before.members().contains(17) == (prior & 0x10000u64 != 0));
    assert(after.members().contains(17) == (next & 0x10000u64 != 0));
    if raw == 0 {
        assert((prior & 0x10000u64 != 0) == (next & 0x10000u64 != 0)) by(bit_vector)
            requires next == prior & !(0x300000000u64 & !0x40100u64);
    }
}

pub(crate) fn change_action<K:Kernel>(io:&mut K,target:Target,sig:i32,input:Action,out:Option<Action>)
    -> (r:(Result<Option<Action>,i32>,Ghost<PendingSample>))
    requires admitted(sig),
    ensures ({
        let step = final(io).actions().last();
        let installed = action_call(target,sig,input,out is Some);
        &&& final(io).actions() == old(io).actions().push(step)
        &&& step.0 == installed
        &&& step.2 == r.1@
        &&& -4095 <= step.1 <= 0
        &&& r.0 == projected(target,step.1,old(io).disposition(sig),out)
        &&& final(io).disposition(sig) == if r.0 is Ok { accepted(installed.input) } else { old(io).disposition(sig) }
        &&& final(io).owner() == old(io).owner()
        &&& final(io).chronology() == old(io).chronology()
        &&& (sig != 17 ==> final(io).disposition(17) == old(io).disposition(17))
        &&& (sig != 17 && wake::guarded(old(io)) ==> wake::undisturbed(old(io),final(io)))
        &&& ((target is Musl && input.sa_sigaction > 1 && old(io).first_unmask()) ==> {
            let last = final(io).incidental_masks().last();
            &&& final(io).incidental_masks() == old(io).incidental_masks().push(last)
            &&& last.0 == MaskCall { number:if target.abi() is Arm { 135 } else { 14 },
                how:1, input:Mask { word:0x300000000 }, copy_previous:false, bytes:8 }
            &&& final(io).blocked() == if last.1 == 0 { changed(old(io).blocked(),1,last.0.input) } else { old(io).blocked() }
            &&& !final(io).first_unmask()
        })
        &&& ((target is Gnu || input.sa_sigaction <= 1 || !old(io).first_unmask()) ==>
            final(io).blocked() == old(io).blocked() && final(io).incidental_masks() == old(io).incidental_masks())
    }),
    no_unwind
{
    let ghost start = *io;
    let abi = target.architecture();
    let collect = out.is_some();
    let number = match abi { Abi::Arm => pinned!("arm-action-number"), Abi::X86 => pinned!("x86-action-number") };
    let arg = match target {
        Target::Gnu(_) => gnu_action(input,abi),
        Target::Musl(_) => {
            let mask_number = match abi { Abi::Arm => pinned!("arm-mask-number"), Abi::X86 => pinned!("x86-mask-number") };
            pinned!("musl-action-initial");
            musl_action(input,abi)
        },
    };
    let ghost prepared = *io;
    let raw = match target {
        Target::Gnu(_) => pinned!("gnu-action-call"),
        Target::Musl(_) => pinned!("musl-action-call"),
    };
    proof {
        if sig != 17 && wake::guarded(&start) {
            assert(wake::undisturbed(&start,&prepared));
            assert(wake::guarded(&prepared));
            assert(wake::guarded(io));
            let remaining = if raw.word == 0 {
                purged(sig,arg.handler,raw.pending@.signals)
            } else { raw.pending@.signals };
            assert(remaining.contains(17) == raw.pending@.signals.contains(17));
            wake::unpurged(prepared.schedule(),io.schedule(),raw.pending@,remaining);
            wake::undrained_chain(start.schedule(),prepared.schedule(),io.schedule());
        }
    }
    let (value,errno) = match target { Target::Gnu(_) => gnu_return(raw.word), Target::Musl(_) => musl_return(raw.word) };
    if value != 0 { return (Err(errno),raw.pending); }
    (Ok(match (raw.previous,out) {
        (Some(old),Some(storage)) => Some(receive(target,old,storage)),
        _ => None,
    }),raw.pending)
}

}
