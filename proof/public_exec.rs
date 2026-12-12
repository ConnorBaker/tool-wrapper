//! Public Tool overlay with arbitrary caller hooks and a whole Rust error.

use crate::caller::{self, CallerState};
use crate::command_drop::{self, Receipt};
use crate::command_words::{self, Image};
use crate::diagnostic_exit::{self, WriteResult};
use crate::entry::{self, ExecEvent, ExecFailure, Executable};
use crate::exec_runtime::copy_word;
use crate::inheritance::{self, DescriptorFlags, DescriptorTable, Hook, HookTarget, Table};
use crate::native_diagnostic::{self as diag, Linux};
use crate::native_invocation::{self, Errno, Running, libc::SIG_ERR};
use crate::native_pipes::{self, Command as NativeCommand};
use crate::staged::Owners;
use crate::supervised_command::{self as native, End, Failure, InPlace, Ordered};
use std::sync::Arc;
use vstd::{
    atomic::{PAtomicU8, PermissionU8},
    prelude::*,
};

verus! {

pub(super) trait Command: Image {
    spec fn identity(&self) -> int;
    spec fn native(&self) -> NativeCommand;
    fn native_command(&self) -> (r: NativeCommand)
        ensures r == self.native(), native::admissible_native(&r), r.identity@ == self.identity(),
            r.line.program() == crate::command_runtime::native_word(self.program());
    fn program_bytes(&self) -> (r: &[u8])
        ensures r@ == self.program();
}

pub(super) open spec fn usable<K: Linux>(io: &K) -> bool {
    !(io.errno_state() is Pending) && io.installed() is None && io.image().1 != SIG_ERR
}

pub(super) trait Kernel: Linux + InPlace + FormatError<<Self as InPlace>::Error> {
    type Map: Ordered;
    type Command: Command;
    type Destruction: command_drop::Runtime;

    // These two observations admit the effects of caller-provided closures.
    spec fn returned(before: &Self, after: &Self, cmd: Self::Command, updated: Self::Command, error: Self::Error) -> bool;
    spec fn destroyed(before: &Self, after: &Self, cmd: Self::Command) -> bool;
    spec fn invalid_input() -> Self::Error;
    fn invalid_command() -> (error:Self::Error)
        ensures error == Self::invalid_input();
    fn observe_process(&self)
        ensures self.tail().pid() > 0, self.tail().pid() == self.frame().0.0;

    // Reborrow the same command after the native attempt. The outcome
    // is an input to this operation, so it cannot synthesize an error.
    fn returned_command(&self, cmd: &mut Self::Command, updated: NativeCommand,
        before: Ghost<Self>, failure: Ghost<Failure<Self::Error>>)
        requires usable(&before@), before@.history().is_prefix_of(self.history()),
            native::refreshed(old(cmd).native(),updated,self.history().skip(before@.history().len() as int)),
            native::in_place(&self.tail(),old(cmd).native(),before@.tail().table(),
                self.history().skip(before@.history().len() as int),End::Failure(failure@)),
        ensures usable(self),
            Self::returned(&before@,self,*old(cmd),*final(cmd),project(failure@,Self::invalid_input())),
            final(cmd).identity() == old(cmd).identity(), final(cmd).program() == old(cmd).program(),
            final(cmd).native() == updated;

    fn destruction_scope(&self) -> (scope:Self::Destruction)
        ensures scope.pid() == self.tail().pid(), scope.table() == self.tail().table();

    // Rejoin the actual process after the boxed closures and stdio owners.
    fn finish_destruction(&mut self, cmd: Self::Command, scope:Self::Destruction, drop:Ghost<(Seq<Receipt>,DescriptorTable)>)
        requires usable(old(self)), scope.pid() == old(self).tail().pid(),
            command_drop::complete(cmd.native().hooks@,drop@.0,old(self).tail().table(),drop@.1),
            scope.table() == native_pipes::retire_configured_stdio(drop@.1,&cmd.native()),
        ensures usable(final(self)), Self::destroyed(old(self),final(self),cmd),
            final(self).tail().table() == scope.table();

}

pub(super) trait FormatError<E> {
    spec fn lossy(bytes: Seq<u8>) -> Seq<u8>;
    spec fn display(error: E) -> Seq<u8>;

    fn fragments(&self, name: &[u8], program: &[u8], error: &E,
        after_name: &[u8], after_program: &[u8]) -> (r: Vec<Vec<u8>>)
        ensures diag::joined(r@) == Self::lossy(name@) + after_name@ + Self::lossy(program@)
            + after_program@ + Self::display(*error) + (b"\n")@;
}

pub(super) open spec fn project<E>(failure: Failure<E>, invalid:E) -> E {
    match failure { Failure::Nul => invalid, Failure::Native(error) => error }
}

pub(super) closed spec fn exec_error<K: Kernel>(before: &K, after: &K, command: &K::Command,
    updated: &K::Command, error: K::Error)
    -> bool {
    let steps = after.history().skip(before.history().len() as int);
    &&& before.history().is_prefix_of(after.history())
    &&& native::refreshed(command.native(),updated.native(),steps)
    &&& exists|failure: Failure<K::Error>| error == #[trigger] project(failure,K::invalid_input())
        && native::in_place(&after.tail(),command.native(),before.tail().table(),steps,End::Failure(failure))
}

// Replacement, unwind and abort do not resume the returning Rust path.
spec fn stopped<K:Kernel>(before:&K, after:&K, command:&K::Command, end:End<K::Error>) -> bool {
    &&& !(end is Failure) && before.history().is_prefix_of(after.history())
    &&& native::in_place(&after.tail(),command.native(),before.tail().table(),
        after.history().skip(before.history().len() as int),end)
}

fn command_exec<K: Kernel>(kernel: &mut K, cmd: &mut K::Command) -> (r: Result<K::Error,End<K::Error>>)
    requires usable(old(kernel)),
    ensures match r {
        Ok(error) => {
            &&& usable(final(kernel)) && K::returned(old(kernel),final(kernel),*old(cmd),*final(cmd),error)
            &&& final(cmd).identity() == old(cmd).identity() && final(cmd).program() == old(cmd).program()
            &&& exec_error(old(kernel),final(kernel),old(cmd),final(cmd),error)
        },
        Err(end) => stopped(old(kernel),final(kernel),old(cmd),end),
    },
{
    let ghost before = *kernel;
    let native_command = cmd.native_command();
    kernel.observe_process();
    let (end,native_command) = native::in_place_exec::<K,K::Map>(native_command,kernel);
    match end {
        End::Failure(failure) => {
            kernel.returned_command(cmd,native_command,Ghost(before),Ghost(failure));
            Ok(match failure {
                Failure::Native(error) => error,
                Failure::Nul => K::invalid_command(),
            })
        },
        other => Err(other),
    }
}

pub(super) closed spec fn command_released<K:Kernel>(before:&K, after:&K, cmd:K::Command) -> bool {
    &&& K::destroyed(before,after,cmd)
    &&& exists|trace:Seq<Receipt>, table:DescriptorTable|
        #[trigger] command_drop::complete(cmd.native().hooks@,trace,before.tail().table(),table)
        && after.tail().table() == native_pipes::retire_configured_stdio(table,&cmd.native())
}

fn drop_command<K:Kernel>(kernel:&mut K, command:K::Command)
    requires usable(old(kernel)),
    ensures usable(final(kernel)), command_released(old(kernel),final(kernel),command),
{
    let native = command.native_command();
    let scope = kernel.destruction_scope();
    let (scope,trace) = command_drop::release(scope,native);
    kernel.finish_destruction(command,scope,trace);
}

pub(super) open spec fn text<K: FormatError<E>,E>(name: Seq<u8>, program: Seq<u8>, error: E) -> Seq<u8> {
    K::lossy(name) + (b" wrapper: error: exec ")@ + K::lossy(program) + (b": ")@
        + K::display(error) + (b"\n")@
}

pub(super) struct Overlay<'a, K: Kernel> {
    name: &'a [u8],
    kernel: K,
    trace: Ghost<Seq<ExecEvent<K::Error, K::Command>>>,
    started: Ghost<K>,
    failed: Ghost<K>,
    dropped: Ghost<K>,
    receipt: Ghost<Option<WriteResult>>,
}

impl<'a, K: Kernel> Overlay<'a, K> {
    pub(super) closed spec fn phases(&self) -> bool {
        let n = self.trace@.len();
        &&& n <= 4
        &&& (n == 4) == (self.receipt@ is Some)
        &&& n == 0 ==> self.kernel == self.started@ && usable(&self.kernel)
        &&& n >= 1 ==> (self.trace@[0] matches ExecEvent::Failed(error, before, after) && {
            &&& K::returned(&self.started@,&self.failed@,before,after,error)
            &&& exec_error(&self.started@,&self.failed@,&before,&after,error)
            &&& before.identity() == after.identity()
            &&& before.program() == after.program()
            &&& n == 1 ==> self.kernel == self.failed@ && usable(&self.kernel)
            &&& n >= 2 ==> self.trace@[1] == ExecEvent::Released(after,after.program())
                && command_released(&self.failed@,&self.dropped@,after)
        })
        &&& n == 2 ==> self.kernel == self.dropped@ && usable(&self.kernel)
        &&& n == 3 ==> (self.trace@[2] matches ExecEvent::ProtectedDiagnostic(guarded) && {
            &&& self.kernel.frame() == self.dropped@.frame()
            &&& self.kernel.installed() == self.dropped@.installed()
            &&& self.kernel.image().0 == self.dropped@.image().0
            &&& crate::native_invocation::guard_attempt(&self.dropped@,&self.kernel,guarded)
            &&& guarded ==> diag::ready(&self.kernel)
            &&& !guarded ==> self.kernel.image() == self.dropped@.image()
        })
        &&& n == 4 ==> self.trace@[2] == ExecEvent::ProtectedDiagnostic(true)
            && crate::native_invocation::guard_attempt(&self.dropped@,&self.kernel,true)
            && (self.trace@[3] matches ExecEvent::Reported(label, program, error)
            && (self.receipt@ matches Some(r) && {
                &&& diag::stderr_after(&self.dropped@,&self.kernel)
                &&& diag::printed(&self.dropped@,&self.kernel,text::<K,_>(label,program,error),r)
            }))
    }

    fn new(name: &'a [u8], kernel: K) -> (r: Self)
        requires usable(&kernel),
        ensures r.valid(), r.events().len() == 0, r.diagnostic_name() == name@, r.initial() == kernel,
    {
        let ghost initial = kernel;
        Self { name, kernel, trace: Ghost(Seq::empty()), started: Ghost(initial), failed: Ghost(initial),
            dropped: Ghost(initial), receipt: Ghost(None) }
    }
}

// Only the Ok arm returns an i32 to Rust.
pub(super) closed spec fn outcome<K:Kernel>(io:&Overlay<K>, command:K::Command, result:Result<i32,End<K::Error>>) -> bool {
    match result {
        Ok(code) => code == 127 && io.phases() && entry::overlay_failure(io.events(),command,io.name@),
        Err(end) => io.trace@.len() == 0 && io.receipt@ is None
            && stopped(&io.started@,&io.kernel,&command,end),
    }
}

fn attempt<K:Kernel>(io:&mut Overlay<K>, mut command:K::Command) -> (r:Result<i32,End<K::Error>>)
    requires old(io).valid(), old(io).events().len() == 0,
    ensures outcome(final(io),command,r), final(io).initial() == old(io).initial(),
        final(io).name@ == old(io).name@,
{
    let ghost before = command;
    let error = include!(concat!(env!("PUBLIC_EXEC"), "/exec.rs"))?;
    proof {
        assert(io.started@ == old(io).kernel);
        assert(exec_error(&io.started@,&io.kernel,&before,&command,error));
        io.failed = Ghost(io.kernel);
        io.trace = Ghost(io.trace@.push(ExecEvent::Failed(error,before,command)));
        assert(io.phases());
    }
    Ok(entry::after_failure(io,command,error))
}

impl<K: Kernel> ExecFailure for Overlay<'_, K> {
    type Error = K::Error;
    type Command = K::Command;
    type Initial = K;

    closed spec fn initial(&self) -> K { self.started@ }
    closed spec fn valid(&self) -> bool { self.phases() }
    closed spec fn events(&self) -> Seq<ExecEvent<Self::Error, Self::Command>> { self.trace@ }
    closed spec fn diagnostic_name(&self) -> Seq<u8> { self.name@ }

    fn release(&mut self, command: Self::Command) -> (program: Vec<u8>) {
        let ghost before = command;
        let program: Vec<u8> = include!(concat!(env!("PUBLIC_EXEC"), "/release.rs"));
        proof {
            self.dropped = Ghost(self.kernel);
            self.trace = Ghost(self.trace@.push(ExecEvent::Released(before,program@)));
        }
        program
    }

    fn protect_diagnostic(&mut self) -> (protected: bool) {
        let protected = diagnostic_exit::protect(&mut self.kernel);
        proof { self.trace = Ghost(self.trace@.push(ExecEvent::ProtectedDiagnostic(protected))); }
        protected
    }

    fn report(&mut self, program: Vec<u8>, error: Self::Error) -> (r: ()) {
        let ghost guarded = self.kernel;
        let receipt = include!(concat!(env!("PUBLIC_EXEC"), "/report.rs"));
        proof {
            diag::through_guard(&self.dropped@,&guarded,&self.kernel,text::<K,_>(self.name@,program@,error),receipt);
            self.receipt = Ghost(Some(receipt));
            self.trace = Ghost(self.trace@.push(ExecEvent::Reported(self.name@,program@,error)));
        }
    }
}

pub(super) fn launch_failed<K: Linux + FormatError<E>,E>(io: &mut K, name: &[u8], program: &[u8], error: &E)
    -> (r: WriteResult)
    requires diag::returning_ready(old(io)),
    ensures diag::stderr_returned(old(io),final(io)), diag::printed(old(io),final(io),text::<K,_>(name@,program@,*error),r),
{
    let (after_name, after_program): (&[u8], &[u8]) = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/exec_text.rs"));
    let parts = io.fragments(name,program,error,after_name,after_program);
    diag::write_fragments(io,parts.as_slice())
}

pub(super) struct Tool<F> {
    pub(super) name: Vec<u8>,
    pub(super) vendor: Vec<u8>,
    pub(super) argv0: Vec<u8>,
    pub(super) installed: Vec<u8>,
    pub(super) launcher_options: Vec<Vec<u8>>,
    pub(super) inputs: F,
    pub(super) args: Vec<Vec<u8>>,
}

impl<F> Tool<F> {
    pub(super) fn exec<K: Kernel>(&self, kernel: K, command: K::Command)
        -> (r: (Overlay<'_, K>, Result<i32,End<K::Error>>, Ghost<K::Command>))
        requires usable(&kernel),
        ensures r.0.initial() == kernel, r.0.diagnostic_name() == self.name@, r.2@ == command,
            outcome(&r.0,command,r.1),
    {
        let ghost supplied = command;
        let mut io = Overlay::new(self.name.as_slice(),kernel);
        let result = include!(concat!(env!("PUBLIC_EXEC"), "/tool_exec.rs"));
        (io,result,Ghost(supplied))
    }

    pub(super) fn forward<'a, K: Kernel>(&'a self, kernel: K, word: &PAtomicU8,
        permission: Tracked<&PermissionU8>) -> (r: (Overlay<'a, K>, Result<i32,End<K::Error>>, Ghost<K::Command>))
        where K::Command: Image<Inputs=F>
        requires usable(&kernel), !self.vendor@.contains(0u8), word.id() == permission@.id(),
        ensures r.0.initial() == kernel, r.0.diagnostic_name() == self.name@,
            r.2@.program() == self.vendor@, outcome(&r.0,r.2@,r.1),
            exists|state:CallerState| caller::decodes(permission@.value(),state)
                && r.2@.settings() == command_words::settings(self.argv0@,state,self.inputs,self.args@.map_values(|w:Vec<u8>| w@)),
    { include!(concat!(env!("PUBLIC_EXEC"), "/forward.rs")) }
}

pub(super) fn inherit<C: HookTarget>(command: &mut C, inputs: &Owners<Arc<C::File>>)
    ensures final(command).captures() == if inputs.0.len() == 0 { old(command).captures() }
        else { old(command).captures().push(inputs.0@) },
{ include!(concat!(env!("PUBLIC_EXEC"), "/attach.rs")); }

// Rust destruction invokes this installed closure's Drop. The verified flag
// pass describes this destructor alone, even in the presence of other hooks.
pub(super) fn installed_drop<D: DescriptorFlags>(hook: &mut Hook<D::File>, flags: &mut D) -> (r: Result<(),D::Error>)
    requires old(flags).calls().len() == 0,
    ensures final(hook).owners() == old(hook).owners(), !final(hook).armed(),
        final(flags).frame() == old(flags).frame(),
        crate::native_commit::retains(&old(flags).actor(),&final(flags).actor()),
        if old(hook).armed() {
            final(flags).calls().len() == old(hook).owners().len()
                && inheritance::flag_pass(old(hook).owners(),old(flags).table(),final(flags).table(),final(flags).calls(),true,r)
        } else { *final(flags) == *old(flags) && r is Ok },
{ include!(concat!(env!("PUBLIC_EXEC"), "/installed_drop.rs")) }

} // verus!

#[verus_verify]
#[path = "tool_values.rs"]
mod values;
