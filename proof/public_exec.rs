//! Public Tool overlay with arbitrary caller hooks and a whole Rust error.

use std::os::unix::ffi::OsStrExt;
use crate::caller;
use crate::command_drop::{self, Receipt};
use crate::command_runtime::{materialization, native_word};
use crate::diagnostic::Line;
use crate::diagnostic_exit::{self, WriteResult};
use crate::entry::{self, ExecEvent, ExecFailure, Executable};
use crate::exec_runtime::copy_word;
use crate::execvp::Observed;
use crate::inheritance::{self, DescriptorTable, HookTarget, Table};
use crate::native_commit;
use crate::native_diagnostic::{self as diag, FormatError, Linux, WriteLine};
use crate::native_directory::descriptors;
use crate::native_invocation::Linux as Invocation;
use crate::native_invocation::{self, Errno, Running, libc::SIG_ERR};
use crate::native_pipes::Lease;
use crate::native_pipes::{self, Command as NativeCommand};
use crate::native_stdio_guard::{Bounds, LaunchError};
use crate::native_task::Current;
use crate::public_producer::tool_image;
use crate::quoting::word_bytes;
use crate::response_stage::SetFd;
use crate::staged::{OpenFile, Owners};
use crate::supervised_command::{self as native, ChildState, End, Failure, InPlace};
use vstd::{
    atomic::{PAtomicU8, PermissionU8},
    prelude::*,
};

verus! {

impl Executable for NativeCommand {
    closed spec fn program(&self) -> Seq<u8> { self.line.program() }
}

pub(super) open spec fn usable<K: Linux>(io: &K) -> bool {
    !(io.errno_state() is Pending) && io.installed() is None && io.image().1 != SIG_ERR
}

pub(super) trait Kernel: InPlace + WriteLine<<Self as InPlace>::Error> {
    type Destruction: command_drop::Runtime + Bounds;
    spec fn destruction(&self) -> Self::Destruction;

    // The descriptor and diagnostic views refer to the current process.
    proof fn observe_process(&self)
        requires usable(self),
        ensures same_process(self);

    // Rejoin the diagnostic view only when CommandExt::exec returns.
    // The actual refreshed command is returned by in_place_exec.
    proof fn returned(&self, before: Self, command: NativeCommand, updated: NativeCommand, failure: Failure<Self::Error>)
        requires usable(&before), before.history().is_prefix_of(self.history()),
            native::in_place(&before,self,command,
                self.history().skip(before.history().len() as int),End::Failure(failure)),
            native::refreshed(command,updated,self.history().skip(before.history().len() as int)),
        ensures usable(self);

    fn destruction_scope(&self) -> (scope:Self::Destruction)
        requires usable(self),
        ensures scope == self.destruction(), scope.pid() == self.tail().pid(), scope.table() == self.tail().table();

    // Rejoin the actual process after the boxed closures and stdio owners.
    fn finish_destruction(&mut self, cmd: Ghost<NativeCommand>, scope:Self::Destruction, drop:Ghost<(Seq<Receipt>,DescriptorTable)>)
        requires usable(old(self)), scope.pid() == old(self).tail().pid(),
            command_drop::complete(cmd@.hooks@,drop@.0,old(self).tail().table(),drop@.1),
            command_drop::respected::<Self::Destruction>(drop@.0),
            scope.table() == native_pipes::retire_configured_stdio(drop@.1,&cmd@),
            native_commit::retains(&old(self).destruction(),&scope),
            scope.flag_frame() == old(self).destruction().flag_frame() + native_pipes::retired_stdio(&cmd@),
        ensures usable(final(self)), final(self).destruction() == scope,
            final(self).tail().table() == scope.table(),
            retained_attempt(old(self),final(self));

}

pub(super) open spec fn project<E>(failure: Failure<E>, invalid:E) -> E {
    match failure { Failure::Nul => invalid, Failure::Native(error) => error }
}

pub(super) open spec fn same_process<K:Linux + InPlace>(k:&K) -> bool {
    &&& k.tail().pid() > 0 && k.caller() == k.tail().pid() && k.caller() == k.frame().0.0
    &&& k.image().0 == k.tail().table() && k.native_calls() == k.tail().native_calls()
    &&& K::fcntl_target() == k.target() && K::Tail::fcntl_target() == k.target()
}

pub(super) closed spec fn exec_error<K: Kernel>(before: &K, after: &K, command: &NativeCommand,
    updated: &NativeCommand, error: K::Error)
    -> bool {
    let steps = after.history().skip(before.history().len() as int);
    &&& same_process(before) && same_process(after)
    &&& before.history().is_prefix_of(after.history())
    &&& native::refreshed(*command,*updated,steps)
    &&& exists|failure: Failure<K::Error>| error == #[trigger] project(failure,K::Error::embedded_nul())
        && (failure is Nul ==> error.os_errno() is None)
        && native::in_place(before,after,*command,steps,End::Failure(failure))
}

// Replacement, unwind and abort do not resume the returning Rust path.
spec fn stopped<K:Kernel>(before:&K, after:&K, command:&NativeCommand, end:End<K::Error>) -> bool {
    &&& same_process(before)
    &&& !(end is Failure) && before.history().is_prefix_of(after.history())
    &&& native::in_place(before,after,*command,
        after.history().skip(before.history().len() as int),end)
}

fn command_exec<K: Kernel>(kernel: &mut K, command: NativeCommand) -> (r: Result<(K::Error,NativeCommand),End<K::Error>>)
    requires usable(old(kernel)), native::admissible_native(&command),
    ensures match r {
        Ok((error,updated)) => {
            &&& usable(final(kernel))
            &&& updated.identity@ == command.identity@ && updated.program() == command.program()
            &&& exec_error(old(kernel),final(kernel),&command,&updated,error)
        },
        Err(end) => stopped(old(kernel),final(kernel),&command,end),
    },
{
    let ghost before = *kernel;
    proof { kernel.observe_process(); }
    let (end,updated) = native::in_place_exec(command,kernel);
    match end {
        End::Failure(failure) => {
            proof {
                kernel.returned(before,command,updated,failure);
                kernel.observe_process();
                native::retained_command(command,updated,kernel.history().skip(before.history().len() as int));
            }
            let error = match failure {
                Failure::Native(error) => error,
                Failure::Nul => K::Error::invalid_command(),
            };
            proof { assert(error == project(failure,K::Error::embedded_nul())); }
            Ok((error,updated))
        },
        other => Err(other),
    }
}

// Destructors can add process effects. The just-completed attempt is
// fixed, and the observations made up to that point remain available.
pub(super) open spec fn retained_attempt<K:Linux + InPlace>(before:&K, after:&K) -> bool {
    &&& before.history() == after.history() && before.stdio_cut() == after.stdio_cut()
    &&& before.tail().trace() == after.tail().trace()
    &&& before.native_calls().is_prefix_of(after.native_calls())
    &&& before.pipe_calls().is_prefix_of(after.pipe_calls())
    &&& before.frame().1.is_prefix_of(after.frame().1)
}

pub(super) closed spec fn command_released<K:Kernel>(before:&K, after:&K, cmd:NativeCommand) -> bool {
    let start = before.destruction();
    let end = after.destruction();
    &&& same_process(before) && same_process(after)
    &&& start.pid() == before.caller() && end.pid() == after.caller()
    &&& retained_attempt(before,after) && native_commit::retains(&start,&end)
    &&& before.image().0 == descriptors(native_commit::current_slots(&start))
    &&& after.image().0 == descriptors(native_commit::current_slots(&end))
    &&& end.flag_frame() == start.flag_frame() + native_pipes::retired_stdio(&cmd)
    &&& exists|trace:Seq<Receipt>, table:DescriptorTable|
        #[trigger] command_drop::complete(cmd.hooks@,trace,before.tail().table(),table)
        && command_drop::respected::<K::Destruction>(trace)
        && after.tail().table() == native_pipes::retire_configured_stdio(table,&cmd)
}

fn drop_command<K:Kernel>(kernel:&mut K, command:NativeCommand)
    requires usable(old(kernel)),
    ensures usable(final(kernel)), command_released(old(kernel),final(kernel),command),
{
    proof { kernel.observe_process(); }
    let ghost retired = command;
    let scope = kernel.destruction_scope();
    proof { scope.descriptor_cut(); }
    let (scope,trace) = command_drop::release(scope,command);
    proof { scope.descriptor_cut(); }
    kernel.finish_destruction(Ghost(retired),scope,trace);
    proof { kernel.observe_process(); }
}

pub(super) open spec fn text<K: FormatError<E>,E>(name: Seq<u8>, program: Seq<u8>, error: E) -> Seq<u8> {
    diag::line_text::<K,E>(Line::Exec(name,program,error))
}

pub(super) struct Overlay<'a, K: Kernel> {
    name: &'a [u8],
    kernel: K,
    trace: Ghost<Seq<ExecEvent<K::Error, NativeCommand>>>,
    started: Ghost<K>,
    failed: Ghost<K>,
    dropped: Ghost<K>,
    receipt: Ghost<Option<WriteResult>>,
}

impl<'a, K: Kernel> Overlay<'a, K> {
    pub(super) closed spec fn before_diagnostic(&self) -> K {
        if self.trace@.len() == 0 { self.kernel } else { self.dropped@ }
    }

    pub(super) closed spec fn after_exec(&self) -> K {
        if self.trace@.len() == 0 { self.kernel } else { self.failed@ }
    }

    pub(super) closed spec fn final_actor(&self) -> K { self.kernel }
    pub(super) closed spec fn diagnostic(&self) -> Option<WriteResult> { self.receipt@ }

    pub(super) fn finish(self) -> (r:K)
       ensures r == self.final_actor(),
    { self.kernel }

    pub(crate) closed spec fn attempt_steps(&self) -> Seq<native::ExecStep<K::Error>> {
        let attempt = if self.trace@.len() == 0 { self.kernel } else { self.failed@ };
        attempt.history().skip(self.started@.history().len() as int)
    }

    pub(super) closed spec fn phases(&self) -> bool {
        let n = self.trace@.len();
        &&& n <= 4
        &&& (n == 4) == (self.receipt@ is Some)
        &&& n == 0 ==> self.kernel == self.started@ && usable(&self.kernel)
        &&& n >= 1 ==> (self.trace@[0] matches ExecEvent::Failed(error, before, after) && {
            &&& exec_error(&self.started@,&self.failed@,&before,&after,error)
            &&& before.identity@ == after.identity@
            &&& before.program() == after.program()
            &&& n == 1 ==> self.kernel == self.failed@ && usable(&self.kernel)
            &&& n >= 2 ==> self.trace@[1] == ExecEvent::Released(after,after.program())
                && command_released(&self.failed@,&self.dropped@,after)
        })
        &&& n >= 2 ==> self.failed@.tail().native_calls().is_prefix_of(self.kernel.native_calls())
            && self.kernel.image().0 == descriptors(native_commit::current_slots(&self.dropped@.destruction()))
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

pub(super) closed spec fn observed_end<K:Kernel>(io:&Overlay<K>,command:NativeCommand,
    result:Result<i32,End<K::Error>>) -> End<K::Error>
{
    match result {
        Ok(_) => End::Failure(choose|failure:Failure<K::Error>|
            io.events()[0]->Failed_0 == #[trigger] project(failure,K::Error::embedded_nul())
            && native::in_place(&io.initial(),&io.after_exec(),command,io.attempt_steps(),End::Failure(failure))),
        Err(end) => end,
    }
}

pub(super) proof fn observed_overlay<K:Kernel>(io:&Overlay<K>, command:NativeCommand,
    result:Result<i32,End<K::Error>>)
    requires outcome(io,command,result),
    ensures {
        let before = io.initial();
        let after = io.after_exec();
        let end = observed_end(io,command,result);
        &&& native::in_place(&before,&after,command,io.attempt_steps(),end)
        &&& result is Ok ==> result == Ok(127) && io.phases() && entry::overlay_failure(io.events(),command,io.diagnostic_name())
            && end is Failure && project(end->Failure_0,K::Error::embedded_nul()) == io.events()[0]->Failed_0
            && command_released(&after,&io.before_diagnostic(),io.events()[0]->Failed_2)
            && crate::native_invocation::guard_attempt(&io.before_diagnostic(),&io.final_actor(),io.diagnostic() is Some)
            && match io.diagnostic() {
                Some(receipt) => diag::stderr_after(&io.before_diagnostic(),&io.final_actor())
                    && diag::printed(&io.before_diagnostic(),&io.final_actor(),
                        text::<K,_>(io.diagnostic_name(),command.program(),io.events()[0]->Failed_0),receipt),
                None => io.final_actor().image() == io.before_diagnostic().image()
                    && io.final_actor().frame() == io.before_diagnostic().frame()
                    && io.final_actor().installed() == io.before_diagnostic().installed(),
            }
        &&& result matches Err(stop) ==> end == stop && !(end is Failure) && io.diagnostic() is None && io.final_actor() == after
    },
{}

// Only the Ok arm returns an i32 to Rust.
pub(super) closed spec fn outcome<K:Kernel>(io:&Overlay<K>, command:NativeCommand, result:Result<i32,End<K::Error>>) -> bool {
    match result {
        Ok(code) => code == 127 && io.phases() && entry::overlay_failure(io.events(),command,io.name@),
        Err(end) => io.trace@.len() == 0 && io.receipt@ is None
            && stopped(&io.started@,&io.kernel,&command,end),
    }
}

fn attempt<K:Kernel>(io:&mut Overlay<K>, command:NativeCommand) -> (r:Result<i32,End<K::Error>>)
    requires old(io).valid(), old(io).events().len() == 0, native::admissible_native(&command),
    ensures outcome(final(io),command,r), final(io).initial() == old(io).initial(),
        final(io).name@ == old(io).name@,
{
    let ghost before = command;
    let (error,command) = command_exec(&mut io.kernel, command)?;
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
    type Command = NativeCommand;
    type Initial = K;

    closed spec fn initial(&self) -> K { self.started@ }
    closed spec fn valid(&self) -> bool { self.phases() }
    closed spec fn events(&self) -> Seq<ExecEvent<Self::Error, Self::Command>> { self.trace@ }
    closed spec fn diagnostic_name(&self) -> Seq<u8> { self.name@ }

    fn release(&mut self, command: Self::Command) -> (program: Vec<u8>) {
        let ghost before = command;
        let program = copy_word(command.program_word());
        drop_command(&mut self.kernel,command);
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
        let receipt = self.kernel.write_line(Line::Exec(self.name,program.as_slice(),&error));
        proof {
            diag::through_guard(&self.dropped@,&guarded,&self.kernel,text::<K,_>(self.name@,program@,error),receipt);
            self.receipt = Ghost(Some(receipt));
            self.trace = Ghost(self.trace@.push(ExecEvent::Reported(self.name@,program@,error)));
        }
    }
}

pub(super) use crate::tool::Tool;

impl Tool {
    pub(super) fn exec<K: Kernel>(&self, kernel: K, command: NativeCommand)
        -> (r: (Overlay<'_, K>, Result<i32,End<K::Error>>, Ghost<NativeCommand>))
        requires usable(&kernel), native::admissible_native(&command),
        ensures r.0.initial() == kernel, r.0.diagnostic_name() == self.name_bytes(), r.2@ == command,
            outcome(&r.0,command,r.1),
    {
        let ghost supplied = command;
        let mut io = Overlay::new(self.name().as_bytes(),kernel);
        let result = attempt(&mut io,command);
        (io,result,Ghost(supplied))
    }

}

impl Tool {
    pub(crate) fn forward<'a, K: Kernel>(&'a self, kernel: K, word: &PAtomicU8,
        permission: Tracked<&PermissionU8>, identity:Ghost<int>)
        -> (r: (Overlay<'a, K>, Result<i32,End<K::Error>>, Ghost<NativeCommand>))
        requires usable(&kernel), word.id() == permission@.id(),
        ensures r.0.initial() == kernel, r.0.diagnostic_name() == self.name_bytes(),
            tool_image(self,Seq::empty(),word_bytes(self.args@),permission@.value(),identity@,&r.2@),
            r.2@.program() == native_word(self.vendor_bytes()), outcome(&r.0,r.2@,r.1),
    {
        let ghost capture = permission@.value();
        self.forward_from(kernel,native_invocation::load(word,permission),Ghost(capture),identity)
    }

    pub(super) fn forward_from<'a,K:Kernel>(&'a self,kernel:K,state:caller::CallerState,
        capture:Ghost<u8>,identity:Ghost<int>)
        -> (r:(Overlay<'a,K>,Result<i32,End<K::Error>>,Ghost<NativeCommand>))
        requires usable(&kernel), caller::decodes(capture@,state),
        ensures r.0.initial() == kernel, r.0.diagnostic_name() == self.name_bytes(),
            tool_image(self,Seq::empty(),word_bytes(self.args@),capture@,identity@,&r.2@),
            r.2@.line.restores(state), r.2@.program() == native_word(self.vendor_bytes()), outcome(&r.0,r.2@,r.1),
    {
        let image = materialization::assemble_slice(
            self.vendor().as_os_str().as_bytes(),self.argv0().as_bytes(),state,Owners(Vec::new()),&self.args,
        );
        self.exec(kernel,self.finish_command(identity,capture,Ghost(Seq::empty()),&self.args,image))
    }

    pub(crate) fn execute_prepared<'a,K:Kernel>(&'a self,kernel:K,state:caller::CallerState,
        capture:Ghost<u8>,identity:Ghost<int>,prepared:Option<crate::tool::PreparedArgs<Owners<Lease>>>)
        -> (r:(Overlay<'a,K>,Result<i32,End<K::Error>>,Ghost<NativeCommand>))
        requires usable(&kernel), caller::decodes(capture@,state),
        ensures r.0.initial() == kernel, r.0.diagnostic_name() == self.name_bytes(), outcome(&r.0,r.2@,r.1),
            exists|words:Seq<Vec<u8>>,files:Owners<Lease>|
                #[trigger] crate::tool::prepared_selection(self.args@,prepared,words,files)
                    && tool_image(self,files.0@,word_bytes(words),capture@,identity@,&r.2@),
    {
        self.exec(kernel,self.transferred(state,capture,identity,prepared))
    }

}

// An argument NUL fails before stdio preparation or hook execution. Retain
// the actual Rust error, even when its display cannot reach stderr.
proof fn rejected_forward<K:Kernel>(io:&Overlay<K>,cmd:NativeCommand)
    requires io.phases(), entry::overlay_failure(io.events(),cmd,io.name@), cmd.saw_nul,
    ensures io.started@ == io.failed@,
        io.events()[0] matches ExecEvent::Failed(e,_,_) && e == K::Error::embedded_nul() && e.os_errno() is None,
{
    let error = io.events()[0]->Failed_0;
    let steps = io.failed@.history().skip(io.started@.history().len() as int);
    let failure = choose|failure:Failure<K::Error>| error == #[trigger] project(failure,K::Error::embedded_nul())
        && (failure is Nul ==> error.os_errno() is None)
        && native::in_place(&io.started@,&io.failed@,cmd,steps,End::Failure(failure));
    native::early_nul(&io.started@,&io.failed@,cmd,steps,failure);
}

// The command receives the selected words and the exact transferred owners.
pub(crate) proof fn prepared_forward<F:OpenFile,K:Kernel>(
    tool:&Tool,args:Vec<Vec<u8>>,owners:Owners<F>,
    capture:u8,identity:int,cmd:NativeCommand,io:&Overlay<K>,result:Result<i32,End<K::Error>>,
)
    requires tool_image(tool,owners.0@.map_values(|f:F| Lease::view_of(f)),word_bytes(args@),capture,identity,&cmd),
        io.diagnostic_name() == tool.name_bytes(), outcome(io,cmd,result),
    ensures ({
        let all = owners.0@.map_values(|f:F| Lease::view_of(f));
        let invalid = materialization::rejected(tool.vendor_bytes(),tool.argv0_bytes(),word_bytes(args@));
        &&& cmd.lease_hook(0) == if all.len() == 0 { None } else { Some(all) }
        &&& match result {
            Ok(code) => {
                &&& code == 127 && entry::overlay_failure(io.events(),cmd,tool.name_bytes())
                &&& forall|i:int| 0 <= i < all.len() ==>
                    !io.before_diagnostic().tail().table().contains_key((#[trigger] all[i]).slot())
                &&& invalid ==> io.attempt_steps().len() == 0
                    && (io.events()[0] matches ExecEvent::Failed(e,_,_)
                        && e == K::Error::embedded_nul() && e.os_errno() is None)
            },
            Err(end) => {
                let image = end->Replaced_0@;
                let steps = io.attempt_steps();
                let effects = steps[2]->Run_3@;
                &&& !invalid && end is Replaced && image.5.0 == io.initial().caller()
                &&& steps.len() >= 3 && steps[2] is Run && effects.len() > 0
                &&& effects.last() matches native::Effect::Exec(program,argv,lookup,Ok(installed))
                    && installed == image && (program,argv) == (tool.vendor_bytes(),seq![tool.argv0_bytes()] + word_bytes(args@))
                    && native::image_arguments::<K::Task>(program,argv,image,lookup)
                &&& forall|i:int| 0 <= i < all.len() ==>
                    crate::exec_runtime::installed_fd(image.3,(#[trigger] all[i]).slot()) == Some(all[i].description())
                &&& forall|i:int| 0 <= i < owners.0@.len() ==>
                    crate::exec_runtime::installed_fd(image.3,(#[trigger] owners.0@[i]).slot()) == Some(owners.0@[i].description())
            },
        }
    }),
{
    let state = choose|state:caller::CallerState| #[trigger] caller::decodes(capture,state)
        && cmd.tool_caller(if caller::restore_needed(state) {Some(state)} else {None});
    let restore = if caller::restore_needed(state) {Some(state)} else {None};
    let all = owners.0@.map_values(|f:F| Lease::view_of(f));
    let first = if restore is Some {1int} else {0int};
    if all.len() > 0 {
        assert(cmd.captures()[0] == all);
        assert(cmd.fork_fields().1[first] == native_pipes::Capture::Lease(all));
    }
    assert(cmd.lease_hook(0) == if all.len() == 0 { None } else { Some(all) });
    match result {
        Ok(_) => {
            if cmd.saw_nul { rejected_forward(io,cmd); }
            if all.len()>0 {
                let updated = io.events()[0]->Failed_2;
                let before = io.after_exec();
                let after = io.before_diagnostic();
                native::retained_command(cmd,updated,io.attempt_steps());
                let (trace,table) = choose|trace:Seq<Receipt>,table:DescriptorTable|
                    #[trigger] command_drop::complete(updated.hooks@,trace,before.tail().table(),table)
                        && command_drop::respected::<K::Destruction>(trace)
                        && after.tail().table() == native_pipes::retire_configured_stdio(table,&updated);
                assert(updated.hooks@.last().capture() == native_pipes::Capture::Lease(all));
                command_drop::last_hook_releases(updated.hooks@,trace,before.tail().table(),table,all);
                assert(after.tail().table()==table);
            }
        },
        Err(end) => {
            let steps = io.attempt_steps();
            native::direct_replacement(&io.started@,&io.kernel,&cmd,steps,end,restore);
            let args = word_bytes(args@);
            assert(args.map_values(|w:Seq<u8>|native_word(w)) =~= args);
            let image = end->Replaced_0@;
            assert forall|i:int| 0 <= i < owners.0@.len() implies
                crate::exec_runtime::installed_fd(image.3,(#[trigger] owners.0@[i]).slot()) == Some(owners.0@[i].description()) by {
                assert(all[i] == Lease::view_of(owners.0@[i]));
                Lease::preserves_owner(owners.0@[i]);
            }
        },
    }
}

} // verus!

#[verus_verify]
#[path = "tool_values.rs"]
mod values;
