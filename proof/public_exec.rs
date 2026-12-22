//! Public Tool overlay with arbitrary caller hooks and a whole Rust error.

use crate::caller;
use crate::command_drop::{self, Receipt};
use crate::command_runtime::{materialization, native_word};
use crate::diagnostic::Line;
use crate::diagnostic_exit::WriteResult;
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
use crate::std_os_str::os_bytes;
use crate::supervised_command::{self as native, ChildState, End, Failure, InPlace};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use vstd::{
    atomic::{PAtomicU8, PermissionU8},
    prelude::*,
};

verus! {

impl NativeCommand {
    pub(super) fn get_program(&self) -> (r:&OsStr)
        ensures os_bytes(r) == self.line.program(),
    { OsStr::from_bytes(self.program_word()) }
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

// Destructors can add process effects. The just-completed attempt is
// fixed, and the observations made up to that point remain available.
pub(super) open spec fn retained_attempt<K:Linux + InPlace>(before:&K, after:&K) -> bool {
    &&& before.history() == after.history() && before.stdio_cut() == after.stdio_cut()
    &&& before.tail().trace() == after.tail().trace()
    &&& before.native_calls().is_prefix_of(after.native_calls())
    &&& before.pipe_calls().is_prefix_of(after.pipe_calls())
    &&& before.frame().1.is_prefix_of(after.frame().1)
}

pub(super) open spec fn command_released<K:Kernel>(before:&K, after:&K, cmd:NativeCommand) -> bool {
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

pub(super) fn drop_command<K:Kernel>(kernel:&mut K, command:NativeCommand)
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

pub(super) fn launch_failed<K: Kernel>(io:&mut K, name:&OsStr, program:&OsStr, error:&K::Error)
    -> (r:(WriteResult, Ghost<(Seq<u8>,Seq<u8>,K::Error)>))
    requires diag::ready(old(io)),
    ensures diag::stderr_returned(old(io),final(io)), r.1@ == (os_bytes(name),os_bytes(program),*error),
        diag::printed(old(io),final(io),text::<K,_>(os_bytes(name),os_bytes(program),*error),r.0),
{
    let receipt = io.write_line(Line::Exec(name.as_bytes(),program.as_bytes(),error));
    (receipt,Ghost((os_bytes(name),os_bytes(program),*error)))
}

// The drop separates the state left by exec from the one used for the
// diagnostic. A failed SIGPIPE guard leaves that diagnostic unattempted.
pub(super) open spec fn reported<K:Kernel>(failed:&K, done:&K, command:NativeCommand,
    name:Seq<u8>, error:K::Error, observation:(K,Option<WriteResult>)) -> bool {
    let (retired,receipt) = observation;
    &&& command_released(failed,&retired,command)
    &&& usable(&retired)
    &&& failed.tail().native_calls().is_prefix_of(done.native_calls())
    &&& done.image().0 == descriptors(native_commit::current_slots(&retired.destruction()))
    &&& native_invocation::guard_attempt(&retired,done,receipt is Some)
    &&& match receipt {
        Some(result) => diag::stderr_after(&retired,done)
            && diag::printed(&retired,done,text::<K,_>(name,command.line.program(),error),result),
        None => done.image() == retired.image() && done.frame() == retired.frame()
            && done.installed() == retired.installed(),
    }
}

pub(super) struct Overlay<'a,K:Kernel> {
    name: &'a OsStr,
    kernel: K,
    started: Ghost<K>,
    attempted: Ghost<K>,
    returned: Ghost<Option<(Failure<K::Error>,NativeCommand)>>,
    observation: Ghost<(K,Option<WriteResult>)>,
}

impl<K:Kernel> Overlay<'_,K> {
    pub(super) closed spec fn initial(&self) -> K { self.started@ }
    pub(super) closed spec fn diagnostic_name(&self) -> Seq<u8> { os_bytes(self.name) }
    pub(super) closed spec fn after_exec(&self) -> K { self.attempted@ }
    pub(super) closed spec fn before_diagnostic(&self) -> K { self.observation@.0 }
    pub(super) closed spec fn final_actor(&self) -> K { self.kernel }
    pub(super) closed spec fn diagnostic(&self) -> Option<WriteResult> { self.observation@.1 }
    pub(super) closed spec fn returned(&self) -> Option<(Failure<K::Error>,NativeCommand)> { self.returned@ }

    pub(super) fn finish(self) -> (r:K)
        ensures r == self.final_actor(),
    { self.kernel }

    pub(crate) closed spec fn attempt_steps(&self) -> Seq<native::ExecStep<K::Error>> {
        self.attempted@.history().skip(self.started@.history().len() as int)
    }
}

pub(super) open spec fn observed_end<K:Kernel>(io:&Overlay<K>,result:Result<i32,End<K::Error>>) -> End<K::Error> {
    match result {
        Ok(_) => End::Failure(io.returned()->Some_0.0),
        Err(end) => end,
    }
}

pub(super) open spec fn outcome<K:Kernel>(io:&Overlay<K>,command:NativeCommand,result:Result<i32,End<K::Error>>) -> bool {
    let before = io.initial();
    let after = io.after_exec();
    let steps = io.attempt_steps();
    &&& same_process(&before) && before.history().is_prefix_of(after.history())
    &&& native::in_place(&before,&after,command,steps,observed_end(io,result))
    &&& match result {
        Ok(code) => {
            &&& code == 127 && same_process(&after)
            &&& io.returned() matches Some((failure,updated)) && {
                let error = project(failure,K::Error::embedded_nul());
                &&& failure is Nul ==> error.os_errno() is None
                &&& updated.identity@ == command.identity@ && updated.line.program() == command.line.program()
                &&& native::refreshed(command,updated,steps)
                &&& reported(&after,&io.final_actor(),updated,io.diagnostic_name(),error,
                    (io.before_diagnostic(),io.diagnostic()))
            }
        },
        Err(end) => !(end is Failure) && io.returned() is None && io.diagnostic() is None
            && io.final_actor() == after && io.before_diagnostic() == after,
    }
}

pub(super) use crate::tool::Tool;

impl Tool {
    pub(super) fn exec<K: Kernel>(&self, mut kernel: K, command: NativeCommand)
        -> (r: (Overlay<'_, K>, Result<i32,End<K::Error>>, Ghost<NativeCommand>))
        requires usable(&kernel), native::admissible_native(&command),
        ensures r.0.initial() == kernel, r.0.diagnostic_name() == self.name_bytes(), r.2@ == command,
            outcome(&r.0,command,r.1),
    {
        let ghost started = kernel;
        let ghost supplied = command;
        proof { kernel.observe_process(); }
        let (end,updated) = native::in_place_exec(command,&mut kernel);
        let ghost attempted = kernel;
        let mut observation = Ghost((attempted,None));
        let (result,returned) = match end {
            End::Failure(failure) => {
                proof {
                    kernel.returned(started,supplied,updated,failure);
                    kernel.observe_process();
                    native::retained_command(supplied,updated,kernel.history().skip(started.history().len() as int));
                }
                let error = match failure {
                    Failure::Native(error) => error,
                    Failure::Nul => K::Error::invalid_command(),
                };
                let code = crate::exec::after_failure(&mut kernel,&mut observation,self.name(),updated,error);
                (Ok(code),Ghost(Some((failure,updated))))
            },
            other => (Err(other),Ghost(None)),
        };
        let io = Overlay { name:self.name(), kernel, started:Ghost(started),
            attempted:Ghost(attempted), returned, observation };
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
            r.2@.line.program() == native_word(self.vendor_bytes()), outcome(&r.0,r.2@,r.1),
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
            r.2@.line.restores(state), r.2@.line.program() == native_word(self.vendor_bytes()), outcome(&r.0,r.2@,r.1),
    {
        let image = materialization::assemble_slice(
            self.vendor().as_os_str().as_bytes(),self.argv0().as_bytes(),state,Owners::default(),&self.args,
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
                &&& code == 127
                &&& io.returned() matches Some((failure,updated))
                    && reported(&io.after_exec(),&io.final_actor(),updated,tool.name_bytes(),
                        project(failure,K::Error::embedded_nul()),(io.before_diagnostic(),io.diagnostic()))
                &&& forall|i:int| 0 <= i < all.len() ==>
                    !io.before_diagnostic().tail().table().contains_key((#[trigger] all[i]).slot())
                &&& invalid ==> io.attempt_steps().len() == 0
                    && io.returned()->Some_0.0 is Nul && K::Error::embedded_nul().os_errno() is None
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
            if cmd.saw_nul {
                native::early_nul(&io.initial(),&io.after_exec(),cmd,io.attempt_steps(),io.returned()->Some_0.0);
            }
            if all.len()>0 {
                let updated = io.returned()->Some_0.1;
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
