//! Refine an ordinary returned main status to a Linux process termination.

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

pub(super) trait Linux: History {
    spec fn pid(&self) -> i32;

    // A pending step supplies a finite observed prefix. It may include a
    // blocked exit claim or a handler or flush that has not returned.
    fn step(&mut self, phase: Phase) -> (result: Result<(),(Phase,Stop)>)
        ensures final(self).pid() == old(self).pid(),
            match result {
                Ok(()) => final(self).shutdown() == old(self).shutdown().push(Event::Completed(phase)),
                Err((which,why)) => which == phase
                    && final(self).shutdown() == old(self).shutdown().push(Event::Interrupted(phase,why)),
            };

    // The verification interpreter returns a receipt for a syscall that
    // terminates the process. This assumes normal Linux syscall handling,
    // no competing group exit or exec, and an eligible reaper.
    fn exit_group(&mut self, arch: Arch, number: i32, code: i32) -> (r: Terminated)
        requires number == arch.exit_group_number(),
        ensures final(self).pid() == old(self).pid(), r.pid == old(self).pid(),
            final(self).shutdown() == old(self).shutdown().push(Event::ExitGroup(number,code)),
            r.wait_word == (code & 255) << 8;
}

// Both pinned ExitCode newtypes have the same underlying u8. The source
// selector checks their representations and translates their constructors
// to this one type.
struct ExitCode(u8);

fn code_from(code: u8) -> (r: ExitCode) ensures r.0 == code
{ include!(concat!(env!("STATIC_EXIT"), "/code_from.rs")) }

impl ExitCode {
    fn report(self) -> (r: Self) ensures r == self
    { include!(concat!(env!("STATIC_EXIT"), "/report.rs")) }

    fn as_i32(self) -> (r: i32) ensures r == self.0 as i32
    { include!(concat!(env!("STATIC_EXIT"), "/as_i32.rs")) }
}

fn report_main(main: ExitCode) -> (r: i32) ensures r == main.0 as i32
{ include!(concat!(env!("STATIC_EXIT"), "/report_main.rs")) }

fn exit_group_number(arch: Arch) -> (r: i32) ensures r == arch.exit_group_number()
{
    match arch {
        Arch::Aarch64 => include!(concat!(env!("STATIC_EXIT"), "/aarch64.rs")),
        Arch::X86_64 => include!(concat!(env!("STATIC_EXIT"), "/x86_64.rs")),
    }
}

fn exit_syscall<K: Linux>(io: &mut K, arch: Arch, ec: i32) -> (r: Terminated)
    ensures final(io).pid() == old(io).pid(), r.pid == old(io).pid(),
        final(io).shutdown() == old(io).shutdown().push(Event::ExitGroup(arch.exit_group_number(),ec)),
        r.wait_word == (ec & 255) << 8,
{ include!(concat!(env!("STATIC_EXIT"), "/group.rs")) }

pub(super) open spec fn observed(pid:i32, before:Seq<Event>, after:Seq<Event>, arch:Arch, code:u8,
    result:Result<Terminated,(Phase,Stop)>) -> bool
{
    match result {
        Ok(exit) => exit.pid == pid && exit.wait_word as int == code as int * 256
            && after == before + completed(cleanup_order().len() as int).push(Event::ExitGroup(arch.exit_group_number(),code as i32)),
        Err((phase, reason)) => after == before + stopped(phase,reason),
    }
}

pub(super) fn finish<K: Linux>(io: &mut K, arch: Arch, code: u8)
    -> (r: Result<Terminated,(Phase,Stop)>)
    ensures final(io).pid() == old(io).pid(),
        match r {
            Ok(exit) => exit.pid == old(io).pid() && exit.wait_word as int == code as int * 256
                && final(io).shutdown() == old(io).shutdown() + completed(cleanup_order().len() as int).push(Event::ExitGroup(arch.exit_group_number(),code as i32)),
            Err((phase, reason)) => final(io).shutdown() == old(io).shutdown() + stopped(phase,reason),
        },
{
    let ret_code = report_main(code_from(code));
    let ret_code = include!(concat!(env!("STATIC_EXIT"), "/runtime_tail.rs"));
    let code_c = ret_code as i32;
    assert(code_c == code as i32);
    assert((code_c & 255) << 8 == (code_c * 256) as i32) by (bit_vector)
        requires code_c == code as i32;
    let code = include!(concat!(env!("STATIC_EXIT"), "/crt_tail.rs"));
    include!(concat!(env!("STATIC_EXIT"), "/musl_tail.rs"))
}

} // verus!
