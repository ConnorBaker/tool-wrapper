//! Linux ABI argument normalization and the returning Linux mask transition.

use crate::native_commit::{Abi, musl_return};
use crate::native_delivery::Mask;
use crate::native_fcntl::Target;
use crate::native_pipes::gnu_return;
use crate::wake::{self, Observation, PendingSample, Scheduled, Timeline};
use vstd::{iset::ISet, prelude::*};

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("RAW_SIGNALS"), "/", $name, ".rs"))
    };
}

verus! {

pub(crate) open spec fn internal(musl:bool) -> ISet<i32> {
    if musl { iset![32i32,33i32,34i32] } else { iset![32i32,33i32] }
}
pub(crate) open spec fn unblockable() -> ISet<i32> { iset![9i32,19i32] }
pub(crate) open spec fn effective(input:ISet<i32>,musl:bool) -> ISet<i32> {
    input.difference(if musl { ISet::empty() } else { internal(false) }).difference(unblockable())
}
pub(crate) open spec fn saved(previous:ISet<i32>,musl:bool) -> ISet<i32> {
    if musl { previous.difference(internal(true)) } else { previous }
}

pub(crate) open spec fn usable(how:i32) -> bool { how == 0 || how == 1 || how == 2 }
pub(crate) open spec fn changed(before:Mask,how:i32,word:Mask) -> Mask {
    let input = word.word & !0x40100u64;
    Mask { word: if how == 0 { before.word | input } else if how == 1 { before.word & !input } else { input } }
}

proof fn word_members(a:Mask,b:Mask)
    ensures
        (Mask { word:a.word | b.word }).members() =~= a.members().union(b.members()),
        (Mask { word:a.word & !b.word }).members() =~= a.members().difference(b.members()),
{
    let left = a.word;
    let right = b.word;
    let merged = Mask { word:left | right };
    let removed = Mask { word:left & !right };
    assert forall|n:i32| #[trigger] merged.members().contains(n) <==>
        a.members().contains(n) || b.members().contains(n) by {
        if 1 <= n <= 64 {
            assert((((left | right) & (1u64 << ((n-1) as u32))) != 0) ==
                (((left & (1u64 << ((n-1) as u32))) != 0) ||
                    ((right & (1u64 << ((n-1) as u32))) != 0))) by(bit_vector)
                requires 1 <= n <= 64;
        }
    }
    assert forall|n:i32| #[trigger] removed.members().contains(n) <==>
        a.members().contains(n) && !b.members().contains(n) by {
        if 1 <= n <= 64 {
            assert((((left & !right) & (1u64 << ((n-1) as u32))) != 0) ==
                (((left & (1u64 << ((n-1) as u32))) != 0) &&
                    ((right & (1u64 << ((n-1) as u32))) == 0))) by(bit_vector)
                requires 1 <= n <= 64;
        }
    }
}

proof fn special_members()
    ensures (Mask { word:0x40100u64 }).members() =~= unblockable(),
        (Mask { word:0x180000000u64 }).members() =~= internal(false),
        (Mask { word:0x380000000u64 }).members() =~= internal(true),
{
    let kernel = Mask { word:0x40100u64 };
    let gnu = Mask { word:0x180000000u64 };
    let musl = Mask { word:0x380000000u64 };
    assert forall|n:i32| #[trigger] kernel.members().contains(n) == unblockable().contains(n) by {
        if 1 <= n <= 64 {
            assert(((0x40100u64 & (1u64 << ((n-1) as u32))) != 0) == (n == 9 || n == 19))
                by(bit_vector) requires 1 <= n <= 64;
        }
    }
    assert forall|n:i32| #[trigger] gnu.members().contains(n) == internal(false).contains(n) by {
        if 1 <= n <= 64 {
            assert(((0x180000000u64 & (1u64 << ((n-1) as u32))) != 0) == (n == 32 || n == 33))
                by(bit_vector) requires 1 <= n <= 64;
        }
    }
    assert forall|n:i32| #[trigger] musl.members().contains(n) == internal(true).contains(n) by {
        if 1 <= n <= 64 {
            assert(((0x380000000u64 & (1u64 << ((n-1) as u32))) != 0) == (n == 32 || n == 33 || n == 34))
                by(bit_vector) requires 1 <= n <= 64;
        }
    }
}

pub(crate) proof fn raw_members(before:Mask,how:i32,input:Mask)
    requires usable(how),
    ensures ({
        let set = input.members().difference(unblockable());
        changed(before,how,input).members() =~= if how == 0 { before.members().union(set) }
            else if how == 1 { before.members().difference(set) } else { set }
    }),
{
    special_members();
    word_members(input,Mask { word:0x40100u64 });
    word_members(before,Mask { word:input.word & !0x40100u64 });
}

pub(crate) proof fn mask_members(target:Target,before:Mask,how:i32,input:Mask,want:bool)
    requires usable(how),
    ensures mask_call(target,how,input,want).input.members() =~=
        input.members().difference(if target is Musl { ISet::empty() } else { internal(false) }),
    ({
        let actual = changed(before,how,mask_call(target,how,input,want).input).members();
        let set = effective(input.members(),target is Musl);
        actual =~= if how == 0 { before.members().union(set) } else if how == 1 {
            before.members().difference(set)
        } else { set }
    }),
    returned(target,0,before,true) matches Ok(Some(out)) ==>
        out.members() =~= saved(before.members(),target is Musl),
{
    special_members();
    word_members(input,Mask { word:0x180000000u64 });
    word_members(before,Mask { word:0x380000000u64 });
    raw_members(before,how,mask_call(target,how,input,want).input);
}

fn gnu_input(input:Mask) -> (r:Mask)
    ensures r.word == input.word & !0x180000000u64,
    no_unwind
{
    let mut result = input.word;
    pinned!("gnu-mask-argument");
    let ghost word = input.word;
    assert((word & 0x180000000u64 == 0) ==> (word & !0x180000000u64 == word))
        by(bit_vector);
    Mask { word:result }
}

fn musl_saved(previous:Mask) -> (r:Mask)
    ensures r.word == previous.word & !0x380000000u64,
    no_unwind
{
    Mask { word:pinned!("musl-mask-saved") }
}

fn omit(word:u64,bits:u64) -> (r:u64) ensures r == word & !bits { word & !bits }

fn kernel_change(before:Mask,how:i32,input:Mask) -> (after:Mask)
    requires usable(how),
    ensures after == changed(before,how,input),
{
    let input = pinned!("kernel-mask-filter");
    let next = pinned!("kernel-mask-operation");
    Mask { word:next }
}

pub(crate) struct MaskCall {
    pub(crate) number:u32,
    pub(crate) how:i32,
    pub(crate) input:Mask,
    pub(crate) copy_previous:bool,
    pub(crate) bytes:usize,
}

pub(crate) open spec fn raw_call(target:Target,how:i32,input:Mask,copy_previous:bool) -> MaskCall {
    MaskCall {
        number: if target.abi() is Arm { 135 } else { 14 },
        how, input, copy_previous, bytes:8,
    }
}

pub(crate) open spec fn mask_call(target:Target,how:i32,input:Mask,copy_previous:bool) -> MaskCall {
    let actual = match target { Target::Gnu(_) => Mask { word:input.word & !0x180000000u64 }, _ => input };
    raw_call(target,how,actual,copy_previous)
}

pub(crate) fn mask_number(target:Target) -> (nr:u32)
    ensures nr == if target.abi() is Arm { 135u32 } else { 14u32 },
    no_unwind
{
    match target.architecture() { Abi::Arm => pinned!("arm-mask-number"), Abi::X86 => pinned!("x86-mask-number") }
}

pub(crate) struct RawMask {
    pub(crate) word:i64,
    pub(crate) previous:Option<Mask>,
}

pub(crate) trait MaskKernel: Timeline {
    // After copy-in the kernel updates the mask before copy-out. Pending
    // membership is sampled at that effect, before entering user handlers.
    // Input is initialized and optional output is writable.
    fn rt_sigprocmask(&mut self, number:u32, how:i32, input:Mask, copy_previous:bool, bytes:usize,
        Ghost(private):Ghost<Option<i32>>)
        -> (r:(RawMask,Ghost<PendingSample>))
        requires usable(how), private is Some ==> bytes == 8 && (how == 0 && copy_previous || how == 2 && !copy_previous),
        ensures -4095 <= r.0.word <= 0,
            private is Some && copy_previous ==> r.0.word == 0,
            final(self).chronology() == old(self).chronology().push({
                let call = MaskCall { number,how,input,copy_previous,bytes };
                if private is Some { Observation::PrivateMask(call,r.1@,private->Some_0,r.0.word) } else { Observation::Mask(call,r.0.word,r.1@) }
            }),
            bytes != 8 ==> r.0.word == -22,
            final(self).blocked() == if r.0.word == 0 { changed(old(self).blocked(),how,input) } else { old(self).blocked() },
            r.0.previous == if r.0.word == 0 && copy_previous { Some(old(self).blocked()) } else { None },
            final(self).owner() == old(self).owner(),
            forall|n:i32| #[trigger] final(self).disposition(n) == old(self).disposition(n),
            wake::pending_effect(old(self).schedule(),final(self).schedule(),r.1@,r.1@.signals,
                wake::guarded(old(self)),wake::guarded(final(self))),
        no_unwind;
}

pub(crate) open spec fn returned(target:Target,raw:i64,prior:Mask,out:bool) -> Result<Option<Mask>,i32> {
    if raw == 0 {
        Ok(if !out { None } else { Some(match target {
            Target::Gnu(_) => prior,
            Target::Musl(_) => Mask { word:prior.word & !0x380000000u64 },
        }) })
    } else { Err((-(raw as int)) as i32) }
}

fn adapt_previous(target:Target,out:Option<Mask>) -> (r:Option<Mask>)
    ensures match out {
        Some(prior) => r == Some(match target {
            Target::Gnu(_) => prior,
            Target::Musl(_) => Mask { word:prior.word & !0x380000000u64 },
        }),
        None => r is None,
    },
    no_unwind
{
    match (target,out) {
        (Target::Musl(_),Some(word)) => Some(musl_saved(word)),
        (_,out) => out,
    }
}

pub(crate) fn change_mask<K:MaskKernel>(io:&mut K,target:Target,how:i32,input:Mask,copy_previous:bool)
    -> (r:(Result<Option<Mask>,i32>,Ghost<PendingSample>))
    requires usable(how),
    ensures ({
        let call = mask_call(target,how,input,copy_previous);
        let step = final(io).chronology().last();
        let raw = step->Mask_1;
        &&& step == Observation::Mask(call,raw,r.1@)
        &&& wake::prefix(old(io).chronology(),final(io).chronology())
        &&& final(io).chronology() == old(io).chronology().push(step)
        &&& -4095 <= raw <= 0
        &&& r.0 == returned(target,raw,old(io).blocked(),copy_previous)
        &&& final(io).blocked() == if r.0 is Ok { changed(old(io).blocked(),how,call.input) } else { old(io).blocked() }
        &&& wake::pending_effect(old(io).schedule(),final(io).schedule(),r.1@,r.1@.signals,
            wake::guarded(old(io)),wake::guarded(final(io)))
        &&& final(io).owner() == old(io).owner()
        &&& (forall|n:i32| #[trigger] final(io).disposition(n) == old(io).disposition(n))
        &&& (wake::same_guard(old(io),final(io)) && wake::guarded(old(io))
            ==> wake::undrained(old(io).schedule(),final(io).schedule()))
    }),
    no_unwind
{
    let nr = mask_number(target);
    let (raw,pending) = match target {
        Target::Gnu(_) => {
            let input = gnu_input(input);
            pinned!("gnu-mask-call")
        },
        Target::Musl(_) => pinned!("musl-mask-call"),
    };
    proof {
        let step = Observation::Mask(mask_call(target,how,input,copy_previous),raw.word,pending@);
        wake::prefix_push(old(io).chronology(),step);
        if wake::same_guard(old(io),io) && wake::guarded(old(io)) {
            assert(wake::guarded(io));
            wake::unpurged(old(io).schedule(),io.schedule(),pending@,pending@.signals);
        }
    }
    let (rv,e) = match target { Target::Gnu(_) => gnu_return(raw.word), Target::Musl(_) => musl_return(raw.word) };
    (if rv == 0 { Ok(adapt_previous(target,raw.previous)) } else { Err(e) },pending)
}

}
