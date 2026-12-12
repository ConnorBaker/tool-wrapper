//! Connect the library producer wrappers to their checked operations.

use crate::completion::{self, Completion, ExitIo, Resources};
use crate::direct::{self, DirectEditOutcome, Output};
use crate::generated_file::{DirectEditError, inner, public_result};
use crate::producer::{self, RunResult, Runner};
use crate::unix_path;
use vstd::prelude::*;

#[cfg(pinned_response)]
use std::sync::Arc;
#[cfg(pinned_response)]
use vstd::atomic::{PAtomicU8, PermissionU8};

#[cfg(pinned_response)]
use crate::{
    caller,
    child::{Outcome, WaitStatus},
    command_drop,
    command_runtime::materialization::{self, Physical},
    command_words::{self, Image},
    entry::Executable,
    entry::LAUNCH_FAILED,
    inheritance::{self as files, HookTarget},
    launch::{self, Stage},
    launch_channel::ForkOrigin,
    native_child, native_commit,
    native_delivery::{self as delivery, ProcessId},
    native_exit_signal::{
        self, Boundary, CliResult, Frame as Signals, Receipt as ExitReceipt, propagate_restored,
    },
    native_fcntl::Target,
    native_pipes::native_parent::{self, ParentRelease, StderrActor, StderrWriter},
    native_pipes::{Capture, Command as NativeCommand, Lease, captured_lease},
    native_signals,
    native_wait::Error,
    producer::finish_gate,
    public_exec::Tool,
    scratch_lease::{
        completion::{
            self as physical, CallbackEffects, EmptyCompletion, Invoke, Native, ResourceCut,
        },
        public::{
            ProducerScratch, holds_owner, no_scratch, no_scratch_cut, owner_retained, owner_slot,
            release_spelling,
        },
    },
    signals::{self, SignalIo},
    staged::{OpenFile, Owners},
    supervision::Admission,
};

verus! {

    pub(crate) fn complete<E,C: FnOnce() -> Result<(),E>>(callback: C) -> (result: Result<(),E>)
        requires callback.requires(()),
        ensures callback.ensures((),result),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/complete.rs"))
    }

    fn run_then<R: Runner, G: Completion<C, Scratch=R::Scratch, Error=R::Error>, I: ExitIo, C>(
        runner: &mut R, resources: &mut G, exit: &mut I, command: R::Command, scratch: R::Scratch, complete: C,
    ) -> (result: Result<i32,R::Error>)
        requires old(runner).run() is None, old(resources).state() is Pending, old(exit).phase() is Ready, G::callable(complete),
        ensures final(runner).run() matches Some((cmd,lease,report)) && cmd == command && lease == scratch
            && completion::completed(report.result(),final(resources).state(),complete,final(exit).phase(),result),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/run-then.rs"))
    }

    #[cfg(pinned_response)]
    type Scratch = ProducerScratch;

    #[cfg(pinned_response)]
    type NativeRun<K,S,C> = (
        CliResult<Error>,Ghost<K>,Ghost<(RunResult<Error>,ParentRelease<S,K>,ResourceCut<K,C>)>,
    );

    #[cfg(pinned_response)]
    pub(crate) open spec fn selected_lease(scratch:Scratch) -> Option<Lease> {
        match scratch { Some(dir) => dir.held_file(), None => None }
    }

    #[cfg(pinned_response)]
    pub(crate) closed spec fn supervised<K:StderrActor,S:signals::SignalIo<Mask=delivery::Mask,Child=native_signals::Action,Error=Error>>(
        before:&K, prior:&S, command:NativeCommand, scratch:Scratch, name:Option<&[u8]>,
        report:RunResult<Error>, release:ParentRelease<S,K>, after:&K,
    ) -> bool {
        &&& release.returned(before,&command,selected_lease(scratch),prior,report,after)
        &&& release.diagnosed::<StderrWriter>(native_parent::launch_message(name,release.command.line.program(),report))
    }

    // Both output helpers must return launch errors without writing a diagnostic.
    // Compose the actual gate and runner arguments before entering the silent path.
    #[cfg(pinned_response)]
    pub(crate) fn output_gate<'a>(command:NativeCommand,scratch:&'a Scratch,diagnose_launch:bool)
        -> (r:(NativeCommand,Option<&'a Lease>))
        requires scratch is None, !diagnose_launch,
        ensures r==(command,None),
    {
        let (command,scratch,diagnose_launch) = include!(concat!(env!("PUBLIC_PRODUCER"),"/gate-inputs.rs"));
        let scratch = *scratch;
        let name = ();
        let (command,lease,diagnostic) = include!(concat!(env!("PUBLIC_PRODUCER"),"/supervisor-inputs.rs"));
        assert(diagnostic is None);
        (command,lease)
    }

    #[cfg(pinned_response)]
    fn native_supervise<K,S,P,const MUSL:bool>(
        pipes:K, name:&[u8], command:NativeCommand, scratch:&Scratch, diagnose_launch:bool,
        signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
    ) -> (r:(RunResult<Error>,Ghost<ParentRelease<Signals<S,MUSL>,K>>,K))
        where K:StderrActor<Child=S>, S:native_child::Kernel, P:ProcessId<Task=K::Task>,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            files::captured_bindings(command.captures(),pipes.table()), crate::native_task::matches_target::<K>(target,MUSL),
        ensures supervised(&pipes,old(signals),command,*scratch,if diagnose_launch { Some(name) } else { None },r.0,r.1@,&r.2),
            *final(signals) == r.1@.restored, !(final(signals).phase() is Supervising),
    {
        let (command,lease,diagnostic_name) = include!(concat!(env!("PUBLIC_PRODUCER"),"/supervisor-inputs.rs"));
        native_parent::run_command(pipes,command,lease,signals,process,target,&mut StderrWriter,diagnostic_name)
    }

    #[cfg(pinned_response)]
    spec fn completed<S:Boundary,C,const MUSL:bool>(
        outcome:Result<Outcome<Error>,Error>,state:completion::CompletionState<C,Error>,callback:C,
        restored:&Signals<S,MUSL>,live:&Signals<S,MUSL>,receipt:ExitReceipt<S>,r:CliResult<Error>,
    ) -> bool {
        match outcome {
            Ok(Outcome::Exited(status)) if status.0 != 0 => {
                &&& state == completion::CompletionState::Discarded(callback)
                &&& r matches Ok(code)
                &&& native_exit_signal::propagated(status,restored,live,receipt,code)
            },
            _ => receipt is None && restored == live && match r {
                Ok(Some(code)) => completion::completed(outcome,state,callback,completion::ExitPhase::Ready,Ok(code)),
                Err(error) => completion::completed(outcome,state,callback,completion::ExitPhase::Ready,Err(error)),
                _ => false,
            },
        }
    }

    #[cfg(pinned_response)]
    fn native_finish<S:Boundary,G:Completion<C,Error=Error>,C,const MUSL:bool>(
        effects:&mut G, signals:&mut Signals<S,MUSL>, exit:&mut Ghost<ExitReceipt<S>>,
        report:RunResult<Error>, scratch:G::Scratch, callback:C,
    ) -> (r:CliResult<Error>)
        requires old(effects).state() is Pending, G::callable(callback), !(old(signals).phase() is Supervising), old(exit)@ is None,
        ensures completed(report.result(),final(effects).state(),callback,old(signals),final(signals),final(exit)@,r),
            final(effects).origin() == old(effects).origin(),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-finish.rs"))
    }

    #[cfg(pinned_response)]
    pub(crate) open spec fn separate<K:StderrActor>(command:&NativeCommand,scratch:Scratch) -> bool {
        selected_lease(scratch) matches Some(file) ==>
            K::borrowed(file.slot()) && command_drop::apart(command,file.slot())
    }

    #[cfg(pinned_response)]
    #[verifier::prophetic]
    pub(crate) closed spec fn settled<K:StderrActor<Child=S>+CallbackEffects<C>,S:native_child::Kernel+Boundary,C:Invoke,const MUSL:bool>(
        before:&K, prior:&Signals<S,MUSL>, command:NativeCommand, scratch:Scratch, name:&[u8], callback:C,
        signals:&Signals<S,MUSL>, exit:ExitReceipt<S>, r:NativeRun<K,Signals<S,MUSL>,C>,
    ) -> bool {
        let (report,release,resources) = r.2@;
        &&& supervised(before,prior,command,scratch,Some(name),report,release,&resources.command_retired)
        &&& holds_owner(&resources.command_retired,scratch)
        &&& physical::ordered(resources.command_retired,scratch,r.1@,resources.state,Some(resources.scratch))
        &&& native_commit::retains(before,&r.1@)
        &&& completed(report.result(),resources.state,callback,&release.restored,signals,exit,r.0)
        &&& report.outcome matches launch::CommandResult::Exited(status) ==> crate::owned_wait_status(release.stage,status)
        &&& r.0 == Ok(None) ==> (report.result() matches Ok(Outcome::Exited(status))
            && status.cause() is Signal && signals.signal_actor() is None)
        &&& report.result() matches Ok(Outcome::Exited(status))
            ==> crate::reaped_status(release.stage,report,status)
    }

    // Cleanup can reap a zero too. Only an ordinary consuming wait in
    // this invocation can authorize completion.
    #[cfg(pinned_response)]
    pub(crate) open spec fn primary_zero(start:nat,log:Seq<crate::wake::Observation>,i:int) -> bool {
        &&& start<=i<log.len()
        &&& crate::primary::terminal(log[i],WaitStatus(0))
        &&& log[i]->Wait_0.flags==11
    }

    #[cfg(pinned_response)]
    pub(crate) proof fn settled_report<K:StderrActor<Child=S>+CallbackEffects<C>,S:native_child::Kernel+Boundary,C:Invoke,const MUSL:bool>(
        before:&K, prior:&Signals<S,MUSL>, command:NativeCommand, scratch:Scratch, name:&[u8], callback:C,
        signals:&Signals<S,MUSL>, exit:ExitReceipt<S>, r:NativeRun<K,Signals<S,MUSL>,C>,
    )
        requires settled(before,prior,command,scratch,name,callback,signals,exit,r),
        ensures ({
            let (report,release,resources)=r.2@;
            let log=release.restored.chronology();
            let start=prior.chronology().len();
            &&& release.session(before,&command,selected_lease(scratch) is Some,prior,report)
            &&& (resources.state is Completed) == (report.restoration.first() is Ok
                && exists|i:int| #[trigger] primary_zero(start,log,i))
            &&& resources.state matches completion::CompletionState::Completed(c,reply)
                ==> c==callback && callback.called(reply)
                    && r.1@.completed(&resources.scratch.after,callback,reply)
                    && r.0==match reply { Ok(()) => Ok(Some(0)), Err(e) => Err(e) }
            &&& forall|error:Error| #[trigger] report.cli_error(error) ==
                (r.0==Err(error) && resources.state==completion::CompletionState::ReleasedOnError(callback)
                    && *signals==release.restored && exit is None)
            &&& (release.diagnostic is Some) == (report.outcome is LaunchFailed)
            &&& report.outcome matches launch::CommandResult::LaunchFailed(error) ==>
                release.diagnosed::<StderrWriter>(Some((name@,command.line.program(),error)))
                && r.0==Ok(Some(127)) && resources.state==completion::CompletionState::Discarded(callback)
                && *signals==release.restored && exit is None
            &&& report.outcome matches launch::CommandResult::Exited(status) ==> status.0!=0 ==> {
                &&& resources.state==completion::CompletionState::Discarded(callback)
                &&& r.0 matches Ok(code) && native_exit_signal::propagated(status,&release.restored,signals,exit,code)
            }
        }),
    {
        let (report,release,resources)=r.2@;
        let log=release.restored.chronology();
        let start=prior.chronology().len();
        let leased=selected_lease(scratch) is Some;
        assert(completion::returning_code(WaitStatus(0))==0) by(compute);
        if report.outcome==launch::CommandResult::Exited(WaitStatus(0)) {
            crate::primary::caller(before,&command,leased,prior,&release,report,0,WaitStatus(0));
            if let Stage::Spawned(_,_,Some(done))=release.stage {
                assert(primary_zero(start,log,done.chronology.len()-1));
            }
        } else {
            assert forall|i:int| !#[trigger] primary_zero(start,log,i) by {
                crate::primary::caller(before,&command,leased,prior,&release,report,i,WaitStatus(0));
            }
        }
    }

    #[cfg(pinned_response)]
    fn finish_retired<K,S,C:Invoke,const MUSL:bool>(
        actor:K, original:Ghost<(K,NativeCommand,Signals<S,MUSL>)>, release:Ghost<ParentRelease<Signals<S,MUSL>,K>>,
        name:&[u8], target:Target, signals:&mut Signals<S,MUSL>, exit:&mut Ghost<ExitReceipt<S>>,
        report:RunResult<Error>, scratch:Scratch, callback:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:StderrActor<Child=S>+CallbackEffects<C>, S:native_child::Kernel+Boundary,
        requires callback.callable(), holds_owner(&original@.0,scratch), separate::<K>(&original@.1,scratch), release_spelling(scratch),
            supervised(&original@.0,&original@.2,original@.1,scratch,Some(name),report,release@,&actor),
            *old(signals)==release@.restored, !(old(signals).phase() is Supervising), old(exit)@ is None,
        ensures settled(&original@.0,&original@.2,original@.1,scratch,name,callback,final(signals),final(exit)@,r),
    {
        proof {
            original@.0.stderr_parent_context();
            actor.stderr_parent_context();
            owner_slot(&original@.0,scratch);
            owner_retained(&original@.0,&actor,scratch);
        }
        let mut resources = Native::from_retired(actor,target,scratch);
        let result = native_finish(&mut resources,signals,exit,report,(),callback);
        let (after,observed) = resources.finish();
        proof {
            native_commit::retain(&original@.0,&release@.retiring,&observed@.command_retired);
            native_commit::retain(&original@.0,&observed@.command_retired,&after);
        }
        (result,Ghost(after),Ghost((report,release@,observed@)))
    }

    #[cfg(pinned_response)]
    fn native_run<K,S,P,C:Invoke,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
        name:&[u8], exit:&mut Ghost<ExitReceipt<S>>, command:NativeCommand, scratch:Scratch, callback:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:StderrActor<Child=S>+CallbackEffects<C>, S:native_child::Kernel+Boundary, P:ProcessId<Task=K::Task>,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            crate::native_task::matches_target::<K>(target,MUSL),
            files::captured_bindings(command.captures(),pipes.table()), holds_owner(&pipes,scratch), old(exit)@ is None,
            separate::<K>(&command,scratch), release_spelling(scratch), callback.callable(),
        ensures settled(&pipes,old(signals),command,scratch,name,callback,final(signals),final(exit)@,r),
    {
        let original = Ghost((pipes,command,*signals));
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-run.rs"))
    }

    #[cfg(pinned_response)]
    pub(crate) fn native_run_then<K,S,P,C:Invoke,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
        name:&[u8], exit:&mut Ghost<ExitReceipt<S>>, command:NativeCommand, scratch:Scratch, complete:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:StderrActor<Child=S>+CallbackEffects<C>, S:native_child::Kernel+Boundary, P:ProcessId<Task=K::Task>,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            crate::native_task::matches_target::<K>(target,MUSL),
            files::captured_bindings(command.captures(),pipes.table()), holds_owner(&pipes,scratch), old(exit)@ is None,
            separate::<K>(&command,scratch), release_spelling(scratch), complete.callable(),
        ensures settled(&pipes,old(signals),command,scratch,name,complete,final(signals),final(exit)@,r),
            r.2@.1.stage matches Stage::Spawned(admission,_,_) ==>
                native_parent::launched(&pipes,&command,selected_lease(scratch),&r.2@.1,admission),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-run-then.rs"))
    }

    #[cfg(pinned_response)]
    type SupervisedTool = Tool<Owners<Arc<Lease>>>;

    #[cfg(pinned_response)]
    pub(crate) open spec fn tool_captures(tool:&SupervisedTool) -> Seq<Seq<Arc<Lease>>> {
        if tool.inputs.0.len()==0 { Seq::empty() } else { seq![tool.inputs.0@] }
    }

    #[cfg(pinned_response)]
    pub(crate) open spec fn tool_image(
        tool:&SupervisedTool, args:Seq<Seq<u8>>, capture:u8, identity:int, command:&NativeCommand,
    ) -> bool {
        let image = materialization::expected(tool.vendor@,tool.argv0@,args);
        &&& command.line.readable() && command.line.program()==image.program
        &&& command.line.argv()==seq![image.argv0]+image.arguments
        &&& command.saw_nul==(image.error is Some)
        &&& command.identity@==identity && command.captures()==tool_captures(tool)
        &&& crate::supervised_command::environment(&command.env,None)
        &&& command.pgroup is None && command.cwd is None
        &&& command.credentials.uid is None && command.credentials.gid is None
        &&& command.stdin is None && command.stdout is None && command.stderr is None
        &&& exists|state:caller::CallerState| #[trigger] caller::decodes(capture,state)
            && command.tool_caller(if caller::restore_needed(state) {Some(state)} else {None})
    }

    #[cfg(pinned_response)]
    pub(crate) open spec fn submitted(
        tool:&SupervisedTool,capture:u8,identity:int,admission:Admission,origin:ForkOrigin,lease:Option<Lease>,
    ) -> bool {
        let hooks = origin.1.1;
        let prefix = if lease is Some { hooks.drop_last().drop_last() } else { hooks.drop_last() };
        &&& origin.0 == (admission.handle,admission.pid)
        &&& origin.1.0 == (identity,Some(admission.group.configured()))
        &&& origin.1.2 == (tool.vendor@,seq![tool.argv0@] + tool.args@.map_values(|w:Vec<u8>|w@))
        &&& origin.4 is None && origin.1.3.cwd is None
        &&& origin.1.3.credentials.uid is None && origin.1.3.credentials.gid is None
        &&& files::captured_bindings(tool_captures(tool),origin.2)
        &&& hooks.len() > 0 && hooks.last() is Supervisor && native_parent::no_callers(hooks)
        &&& exists|state:caller::CallerState| #[trigger] caller::decodes(capture,state) && {
            let first = if caller::restore_needed(state) {seq![Capture::Restore(state)]} else {Seq::empty()};
            let inputs = if tool.inputs.0.len() == 0 {Seq::empty()} else {seq![Capture::Lease(tool.inputs.0@)]};
            prefix == first + inputs
        }
        &&& lease matches Some(file) ==> captured_lease(hooks,1) matches Some(extra) && {
            &&& extra.len() == 1 && crate::staged::duplicate_of(&file,&*extra[0])
            &&& files::marked(extra[0],origin.2,true)
            &&& !files::captured(tool.inputs.0@,extra[0].slot())
        }
    }

    // The launch receipt is shared by the public report and completion paths.
    // A borrowed lease appends one fresh owner after the original Tool hooks.
    #[cfg(pinned_response)]
    pub(crate) proof fn submit_tool<K:native_parent::ForkTimeline,S>(
        tool:&SupervisedTool,capture:u8,identity:int,cmd:&NativeCommand,before:&K,lease:Option<Lease>,
        release:&ParentRelease<S,K>,admission:Admission,
    )
        requires tool_image(tool,tool.args@.map_values(|w:Vec<u8>|w@),capture,identity,cmd),
            native_parent::launched(before,cmd,lease,release,admission),
        ensures crate::native_stdio_guard::last_origin(&release.retiring) matches Some(origin)
            && submitted(tool,capture,identity,admission,origin,lease),
    {
        crate::supervised_command::accepted_input(cmd.saw_nul,&cmd.env);
        let origin = crate::native_stdio_guard::last_origin(&release.retiring)->Some_0;
        crate::supervised_command::inherited_only(&cmd.env,origin.4);
        let words = tool.args@.map_values(|w:Vec<u8>| w@);
        assert(materialization::expected(tool.vendor@,tool.argv0@,words).arguments =~= words);
        let state = choose|s:caller::CallerState| #[trigger] caller::decodes(capture,s)
            && cmd.tool_caller(if caller::restore_needed(s) {Some(s)} else {None});
        assert(cmd.captures().map_values(|files:Seq<Arc<Lease>>| Capture::Lease(files)) =~=
            if tool.inputs.0.len() == 0 {Seq::empty()} else {seq![Capture::Lease(tool.inputs.0@)]});
        if lease is Some {
            let actual = release.command.captures();
            let extra = actual.last();
            assert(origin.1.1.drop_last().last() == origin.1.1[origin.1.1.len()-2]);
            assert(origin.1.1.drop_last().drop_last() =~= cmd.fork_fields().1);
            assert forall|j:int| 0 <= j < tool.inputs.0.len() implies
                (#[trigger] tool.inputs.0@[j]).slot() != extra[0].slot() by {
                assert(cmd.captures()[0][j] == tool.inputs.0@[j]);
            }
            if tool.inputs.0.len() > 0 { assert(actual[0] == cmd.captures()[0]); }
        }
        let hooks = origin.1.1;
        assert forall|i:int| 0 <= i < hooks.len() implies !(#[trigger] hooks[i] is Caller) by {
            if i < hooks.len()-1 {
                assert(hooks[i] == hooks.drop_last()[i]);
                if i < cmd.fork_fields().1.len() { assert(hooks[i] == cmd.fork_fields().1[i]); }
            }
        }
    }

    #[cfg(pinned_response)]
    impl Tool<Owners<Arc<Lease>>> {
        pub(crate) fn build_for_supervise(&self,word:&PAtomicU8,permission:&mut Tracked<PermissionU8>,
            args:&[Vec<u8>],identity:Ghost<int>,
        ) -> (command:NativeCommand)
            requires word.id() == old(permission)@.id(),
            ensures word.id() == final(permission)@.id(),
                tool_image(self,args@.map_values(|w:Vec<u8>| w@),old(permission)@.value(),identity@,&command),
        {
            let image:Physical<Lease> = self.command(word,permission,args);
            self.finish_command(identity,Ghost(old(permission)@.value()),Ghost(args@.map_values(|w:Vec<u8>| w@)),image)
        }

        // Both the in-place and the supervised paths consume the same Unix command.
        pub(crate) fn finish_command(&self, identity:Ghost<int>, capture:Ghost<u8>, requested:Ghost<Seq<Seq<u8>>>,
            image:Physical<Lease>) -> (command:NativeCommand)
            requires image.materialized(), image.program() == self.vendor@,
                exists|s:caller::CallerState| #[trigger] caller::decodes(capture@,s)
                    && image.settings() == command_words::settings(self.argv0@,s,self.inputs,requested@),
            ensures tool_image(self,requested@,capture@,identity@,&command),
                crate::supervised_command::admissible_native(&command),
        {
            let ghost words = requested@;
            let ghost state = choose|state:caller::CallerState| #[trigger] caller::decodes(capture@,state)
                && image.settings()==command_words::settings(self.argv0@,state,self.inputs,words);
            proof {
                image.identifies(self.argv0@,state,self.inputs,words);
                assert(image.restoration() =~= if caller::restore_needed(state) {seq![state]} else {Seq::empty()});
            }
            let command = image.into_native(identity);
            proof {
                assert(tool_image(self,words,capture@,identity@,&command));
                crate::supervised_command::tool_admissible(&command,self.vendor@,self.argv0@,words,state);
            }
            command
        }

        pub(crate) fn supervise_entry<K,S,P,const MUSL:bool>(
            &self, pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
            exit:&mut Ghost<ExitReceipt<S>>, word:&PAtomicU8,permission:&mut Tracked<PermissionU8>,
            identity:Ghost<int>,
        ) -> (r:(NativeRun<K,Signals<S,MUSL>,EmptyCompletion>,Ghost<NativeCommand>))
            where K:StderrActor<Child=S>+CallbackEffects<EmptyCompletion>, S:native_child::Kernel+Boundary,
                P:ProcessId<Task=K::Task>,
            requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
                crate::native_task::matches_target::<K>(target,MUSL), old(exit)@ is None,
                word.id() == old(permission)@.id(),
                files::captured_bindings(tool_captures(self),pipes.table()),
            ensures word.id() == final(permission)@.id(),
                tool_image(self,self.args@.map_values(|w:Vec<u8>| w@),old(permission)@.value(),identity@,&r.1@),
                exists|name:&[u8]| name@ == self.name@
                    && #[trigger] settled(&pipes,old(signals),r.1@,None,name,EmptyCompletion,final(signals),final(exit)@,r.0),
                !(r.0.2@.1.stage is LeaseFailed),
                r.0.2@.1.stage is Spawned ==> native_parent::original_image(&r.0.2@.1.retiring,r.1@.image()),
                r.0.2@.1.stage matches Stage::Spawned(admission,_,_) ==>
                    crate::native_stdio_guard::last_origin(&r.0.2@.1.retiring) matches Some(origin)
                    && submitted(self,old(permission)@.value(),identity@,admission,origin,None),
                r.0.1@ == r.0.2@.2.command_retired,
                match r.0.2@.0.result() {
                    Err(error) => r.0.0 == Err(error),
                    Ok(Outcome::LaunchFailed(_)) => r.0.0 == Ok(Some(LAUNCH_FAILED)),
                    Ok(Outcome::Exited(status)) => r.0.0 == Ok(Some(completion::returning_code(status)))
                        || (r.0.0 == Ok(None) && status.cause() is Signal),
                },
        {
            proof { no_scratch(&pipes); }
            let name = self.name.as_slice();
            let result = include!(concat!(env!("PUBLIC_PRODUCER"),"/supervise.rs"));
            proof {
                assert(settled(&pipes,old(signals),result.1@,None,name,EmptyCompletion,signals,exit@,result.0));
                let (report,release,cut) = result.0.2@;
                if let Stage::Spawned(admission,_,_) = release.stage {
                    submit_tool(self,old(permission)@.value(),identity@,&result.1@,&pipes,None,&release,admission);
                }
                no_scratch_cut(cut.scratch);
                assert(physical::ordered(cut.command_retired,None,result.0.1@,cut.state,Some(cut.scratch)));
                assert(completed(report.result(),cut.state,EmptyCompletion,&release.restored,signals,exit@,result.0.0));
            }
            result
        }
    }

    trait Command {
        spec fn cwd(&self) -> Option<Seq<u8>>;

        fn get_current_dir(&self) -> (dir: Option<&[u8]>)
            ensures match dir { Some(view) => self.cwd() == Some(view@), None => self.cwd() is None };
    }

    type Edited<E> = DirectEditOutcome<RunResult<E>>;
    type Edit<E> = Result<Edited<E>, DirectEditError<Vec<u8>,E>>;

    fn edit_after<F,R,G,H,C,S>(fs: &mut F, runner: &mut R, resources: &mut G,
        command: R::Command, path: Vec<u8>, editor: C) -> (result: Edit<R::Error>)
        where R: Runner<Scratch=Option<S>>, F: Output<Vec<u8>,H,C,R::Error>,
            G: for<'p> Resources<(&'p Vec<u8>,Option<crate::file_identity::Version>,C), Error=R::Error,Scratch=Option<S>>,
        requires old(fs).events().len() == 0, old(fs).active(), old(runner).run() is None, old(resources).state() is Pending,
        ensures public_result(path,inner(result),result),
            direct::produced(final(fs).events(),path,command,None,editor,final(runner).run(),inner(result)),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/edit-after.rs"))
    }

    spec fn coordinate(cwd: Option<Seq<u8>>, output: Seq<u8>) -> Seq<u8> {
        match cwd {
            Some(dir) if output.len() > 0 && output[0] != b'/' => unix_path::prefix(dir) + output,
            _ => output,
        }
    }

    fn edit_output<F,R,G,H,C,S>(fs: &mut F, runner: &mut R, resources: &mut G,
        command: R::Command, output: Vec<u8>, edit: C) -> (result: Edit<R::Error>)
        where R: Runner<Scratch=Option<S>>, R::Command: Command, F: Output<Vec<u8>,H,C,R::Error>,
            G: for<'p> Resources<(&'p Vec<u8>,Option<crate::file_identity::Version>,C), Error=R::Error,Scratch=Option<S>>,
        requires old(fs).events().len() == 0, old(fs).active(), old(runner).run() is None, old(resources).state() is Pending,
        ensures ({
            let path = coordinate(command.cwd(), output@);
            &&& result matches Err(error) ==> error.path@ == path
            &&& final(fs).events().len() > 0
            &&& final(fs).events()[0] matches direct::Event::Lookup(resolved, _) && resolved@ == path
                && direct::produced(final(fs).events(),resolved,command,None,edit,final(runner).run(),inner(result))
        }),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/edit-output.rs"))
    }
}

#[cfg(all(pinned_response, pinned_elf))]
#[path = "public_producer_direct.rs"]
mod direct_native;
