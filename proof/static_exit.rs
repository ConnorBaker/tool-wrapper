//! Refine an ordinary returned main status to a Linux process termination.

use crate::native_invocation::{Links, PipeCalls, ProcessView};
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub(super) enum Arch { Aarch64, X86_64 }

impl Arch {
    pub(super) open spec fn exit_group_number(self) -> i32 {
        match self { Arch::Aarch64 => 94, Arch::X86_64 => 231 }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Phase {
    RustCleanup, RustClaim, MuslClaim, AtExit, Finalizers, Stdio,
}

#[derive(Clone, Copy)]
pub(super) enum Stop { Aborted, Pending }

pub(super) enum Event {
    Completed(Phase),
    Interrupted(Phase, Stop),
    ExitGroup(i32, i32),
}

pub(super) struct Terminated {
    pub(super) pid: i32,
    pub(super) wait_word: i32,
}

pub(super) open spec fn cleanup_order() -> Seq<Phase> {
    seq![Phase::RustCleanup, Phase::RustClaim, Phase::MuslClaim, Phase::AtExit,
        Phase::Finalizers, Phase::Stdio]
}

pub(super) open spec fn completed(count: int) -> Seq<Event> {
    cleanup_order().take(count).map_values(|phase:Phase| Event::Completed(phase))
}

pub(super) open spec fn stopped(phase: Phase, reason: Stop) -> Seq<Event> {
    completed(cleanup_order().index_of(phase)).push(Event::Interrupted(phase,reason))
}

// The application and shutdown share the same history. Only the return
// from main can start the ordered cleanup suffix.
pub(super) trait History {
    spec fn shutdown(&self) -> Seq<Event>;
}

// Cleanup may flush other streams. Its operations leave the calling
// process's application observations intact, including diagnostic writes.
pub(super) open spec fn application<K:ProcessView+?Sized>(k:&K)
    -> (i32,K::Auxiliary,Seq<crate::execvp::Call>,Links,PipeCalls) {
    (k.frame().0.0,k.frame().1,k.native_calls(),k.self_links(),k.pipe_calls())
}

pub(super) open spec fn uninterrupted(start:nat, log:Seq<Event>) -> bool {
    forall|i:int| start <= i < log.len() ==> !(#[trigger] log[i] is Interrupted)
}

pub(super) open spec fn observed(pid:i32, before:Seq<Event>, after:Seq<Event>, arch:Arch, code:u8,
    result:Result<Terminated,(Phase,Stop)>) -> bool
{
    &&& uninterrupted(before.len(),after) == (result is Ok)
    &&& match result {
        Ok(exit) => exit.pid == pid && exit.wait_word as int == code as int * 256
            && after =~= before + completed(cleanup_order().len() as int).push(Event::ExitGroup(arch.exit_group_number(),code as i32)),
        Err((phase, reason)) => !(phase is AtExit) && after.last() == Event::Interrupted(phase,reason)
            && after =~= before + stopped(phase,reason),
    }
}

// The Rust and musl runtime own the shutdown sequence. Normal group exit
// terminates the real process; an interpreter returns its observable receipt.
pub(super) trait Linux: ProcessView {
    fn finish(&mut self, arch: Arch, code: u8) -> (r: Result<Terminated,(Phase,Stop)>)
        ensures application(final(self)) == application(old(self)),
            observed(old(self).frame().0.0,old(self).shutdown(),final(self).shutdown(),arch,code,r);
}

} // verus!
