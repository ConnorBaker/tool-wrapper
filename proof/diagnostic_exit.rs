//! Join a returning overlay to the native diagnostic receipt.

use crate::command_runtime::Command;
use crate::diagnostic::Line;
use crate::entry::{self, ExecEvent, ExecFailure, Executable};
use crate::native_diagnostic::{self as diag, Error, Formatter, Linux};
use crate::native_invocation::{Errno, guard_attempt, ignore_sigpipe, libc::SIG_ERR};
use vstd::prelude::*;

verus! {

pub(super) type WriteResult = (Result<(), Error>, Ghost<bool>);

// The cut records the kernel's accepted count or normalized EPIPE.
// It has no returned libc result or errno read.
pub(super) open spec fn pipe_end<K:Linux>(before:&K,call:diag::Call) -> bool {
    &&& diag::returning_ready(before) && diag::terminates_on_pipe(before)
    &&& diag::sink(call,before.image(),2) && call.broken_pipe
    &&& 0 < call.count <= call.offered.len()
    &&& call.raw < call.count
}

pub(super) proof fn pipe_end_excludes_return<K:Linux>(before:&K,call:diag::Call,claimed:&K)
    requires pipe_end(before,call), claimed.frame().1 == before.frame().1.push(call),
    ensures !diag::stderr_returned(before,claimed),
{
    assert(claimed.frame().1[before.frame().1.len() as int] == call);
}

pub(super) fn protect<K: Linux>(io: &mut K) -> (protected: bool)
    requires !(old(io).errno_state() is Pending), old(io).installed() is None, old(io).image().1 != SIG_ERR,
    ensures final(io).frame() == old(io).frame(), final(io).installed() == old(io).installed(),
        final(io).image().0 == old(io).image().0,
        guard_attempt(old(io),final(io),protected),
        protected ==> diag::ready(final(io)),
        !protected ==> final(io).image() == old(io).image(),
{ ignore_sigpipe(io).is_ok() }

fn report_exec<K: Linux + Formatter>(io: &mut K, name: &[u8], program: &[u8], error: i32,
    Ghost(before): Ghost<K>) -> (receipt: WriteResult)
    requires diag::ready(old(io)), before.frame() == old(io).frame(),
        crate::native_invocation::same_activity(&before,old(io)),
        before.image().0 == old(io).image().0, before.installed() == old(io).installed(),
    ensures final(io).pipe_calls() == old(io).pipe_calls(), diag::stderr_after(&before,final(io)),
        diag::printed(&before,final(io),diag::message(K::spelling(),name@,Some(program@),Some(error)),receipt),
{
    let ghost guarded = *io;
    let receipt = io.write_errno(Line::Exec(name,program,Some(error)));
    proof { diag::through_guard(&before,&guarded,io,diag::message(K::spelling(),name@,Some(program@),Some(error)),receipt); }
    receipt
}

impl Executable for Command {
    closed spec fn program(&self) -> Seq<u8> { Command::program(self) }
}

struct ReturningOverlay<'a,K> {
    kernel: K,
    name: &'a [u8],
    start: Ghost<K>,
    trace: Ghost<Seq<ExecEvent<i32,Command>>>,
    receipt: Option<WriteResult>,
}

impl<K:Linux+Formatter> ExecFailure for ReturningOverlay<'_,K> {
    type Error = i32;
    type Command = Command;
    type Initial = K;

    closed spec fn initial(&self) -> K { self.start@ }
    closed spec fn events(&self) -> Seq<ExecEvent<i32,Command>> { self.trace@ }
    closed spec fn diagnostic_name(&self) -> Seq<u8> { self.name@ }

    closed spec fn valid(&self) -> bool {
        let events = self.trace@;
        let saved = self.start@;
        let io = self.kernel;
        &&& 1 <= events.len() <= 4
        &&& events[0] matches ExecEvent::Failed(error, before, command)
            && before == command && command.inherits()
            && saved.errno_state() == Errno::Read(error)
        &&& saved.installed() is None && saved.image().1 != SIG_ERR
        &&& (events.len() == 4) == (self.receipt is Some)
        &&& events.len() <= 2 ==> io == saved
        &&& events.len() >= 3 ==> (events[2] matches ExecEvent::ProtectedDiagnostic(protected)
            && guard_attempt(&saved,&io,protected)
            && saved.image().0 == io.image().0 && saved.installed() == io.installed()
            && saved.frame().0 == io.frame().0
            && (events.len() == 3 ==> io.frame() == saved.frame()
                && if protected { diag::ready(&io) } else { io.image() == saved.image() }))
        &&& events.len() == 4 ==> events[2] == ExecEvent::ProtectedDiagnostic(true)
            && (events[3] matches ExecEvent::Reported(name,program,error)
                && diag::stderr_after(&saved,&io)
                && diag::printed(&saved,&io,diag::message(K::spelling(),name,Some(program),Some(error)),self.receipt.unwrap()))
    }

    fn release(&mut self, command: Command) -> Vec<u8> {
        let ghost retired = command;
        let program = command.release();
        self.trace = Ghost(self.trace@.push(ExecEvent::Released(retired,program@)));
        program
    }

    fn protect_diagnostic(&mut self) -> bool {
        let protected = protect(&mut self.kernel);
        self.trace = Ghost(self.trace@.push(ExecEvent::ProtectedDiagnostic(protected)));
        protected
    }

    fn report(&mut self, program: Vec<u8>, error: i32) {
        self.receipt = Some(report_exec(&mut self.kernel,self.name,program.as_slice(),error,self.start));
        self.trace = Ghost(self.trace@.push(ExecEvent::Reported(self.name@,program@,error)));
    }
}

pub(super) fn exec_failure<K: Linux + Formatter>(kernel: K, name: &[u8], command: Command, error: i32)
    -> (r: (K,i32,Option<WriteResult>))
    requires command.inherits(), kernel.errno_state() == Errno::Read(error), kernel.installed() is None, kernel.image().1 != SIG_ERR,
    ensures r.1 == 127, r.0.frame().0 == kernel.frame().0,
        r.0.image().0 == kernel.image().0, r.0.installed() == kernel.installed(),
        guard_attempt(&kernel,&r.0,r.2 is Some),
        match r.2 {
            Some(receipt) => diag::stderr_after(&kernel,&r.0)
                && diag::printed(&kernel,&r.0,diag::message(K::spelling(),name@,Some(command.program()),Some(error)),receipt),
            None => r.0.image() == kernel.image() && r.0.frame() == kernel.frame(),
        },
{
    let ghost trace = seq![ExecEvent::Failed(error,command,command)];
    let mut io = ReturningOverlay {
        kernel, name, start:Ghost(kernel),
        trace:Ghost(trace), receipt:None,
    };
    let code = entry::after_failure(&mut io,command,error);
    (io.kernel,code,io.receipt)
}

} // verus!
