//! Connect the library producer wrappers to their checked operations.

use crate::completion;
use crate::inheritance::Table;
use crate::producer;
use crate::unix_path;
use crate::{
    caller,
    child::{Outcome, WaitStatus},
    command_drop,
    command_runtime::native_word,
    entry::LAUNCH_FAILED,
    inheritance::{self as files},
    launch::{self, Stage},
    launch_channel::ForkOrigin,
    native_child, native_commit,
    native_delivery::{self as delivery, ProcessId},
    native_exit_signal::{self, Boundary, CliResult, Frame as Signals, Receipt as ExitReceipt},
    native_fcntl::Target,
    native_pipes::native_parent::{self, ParentRelease, StderrActor, StderrWriter},
    native_pipes::{Command as NativeCommand, Lease, captured_lease},
    native_signals,
    native_wait::Error,
    public_exec::Tool,
    scratch_lease::{
        completion::{self as physical, CallbackEffects, EmptyCompletion, Invoke, ResourceCut},
        public::{ProducerScratch, holds_owner, no_scratch_cut, release_spelling},
    },
    signals,
    staged::OpenFile,
    supervision::Admission,
};
use std::os::unix::ffi::OsStrExt;
use vstd::atomic::{PAtomicU8, PermissionU8};
use vstd::prelude::*;

verus! {
    type Scratch = ProducerScratch;
    type NativeRun<K,S,C> = (
        CliResult<Error>,Ghost<K>,Ghost<(launch::Report<Error>,ParentRelease<S,K>,ResourceCut<K,C>)>,
    );
    pub(crate) open spec fn selected_lease(scratch:Scratch) -> Option<Lease> {
        match scratch { Some(dir) => dir.held_lease(), None => None }
    }
    pub(crate) closed spec fn supervised<K:StderrActor,S:crate::raw_sigaction::Kernel,const MUSL:bool>(
        before:&K, prior:&Signals<S,MUSL>, command:NativeCommand, scratch:Scratch, name:Option<&[u8]>,
        report:launch::Report<Error>, release:ParentRelease<Signals<S,MUSL>,K>, after:&K,
    ) -> bool {
        &&& release.returned(before,&command,selected_lease(scratch),prior,report,after)
        &&& release.diagnosed::<StderrWriter>(native_parent::launch_message(name,release.command.line.program(),report))
    }
    pub(crate) open spec fn separate<K:StderrActor>(command:&NativeCommand,scratch:Scratch) -> bool {
        selected_lease(scratch) matches Some(file) ==>
            K::borrowed(file.slot()) && command_drop::apart(command,file.slot())
    }
    #[verifier::prophetic]
    pub(crate) closed spec fn settled<K:StderrActor<Child=S>+CallbackEffects<C>,S:native_child::Kernel+Boundary,C:Invoke,const MUSL:bool>(
        before:&K, prior:&Signals<S,MUSL>, command:NativeCommand, scratch:Scratch, name:&[u8], callback:C,
        signals:&Signals<S,MUSL>, exit:ExitReceipt<S>, r:NativeRun<K,Signals<S,MUSL>,C>,
    ) -> bool {
        let (report,release,resources) = r.2@;
        &&& supervised(before,prior,command,scratch,Some(name),report,release,&resources.scratch.before)
        &&& holds_owner(&resources.scratch.before,scratch)
        &&& physical::ordered(scratch,r.1@,resources)
        &&& native_commit::retains(before,&r.1@)
        &&& exists|directive:Result<completion::ExitDirective,Error>|
            #[trigger] producer::finished(report.result(),resources.state,callback,directive)
            && native_exit_signal::resolved(directive,&release.restored,signals,exit,r.0)
        &&& report.outcome matches launch::CommandResult::Exited(status) ==> crate::owned_wait_status(release.stage,&release.restored,report,status)
        &&& r.0 == Ok(None) ==> (report.result() matches Ok(Outcome::Exited(status))
            && status.cause() is Signal && signals.native is None)
        &&& report.result() matches Ok(Outcome::Exited(status))
            ==> crate::reaped_status(release.stage,&release.restored,report,status)
    }

    // Cleanup can reap a zero too. Only an ordinary consuming wait in
    // this invocation can authorize completion.
    pub(crate) open spec fn primary_zero(start:nat,log:Seq<crate::wake::Observation>,i:int) -> bool {
        &&& start<=i<log.len()
        &&& crate::primary::terminal(log[i],WaitStatus(0))
        &&& log[i]->Wait_0.flags==11
    }
    pub(crate) proof fn settled_report<K:StderrActor<Child=S>+CallbackEffects<C>,S:native_child::Kernel+Boundary,C:Invoke,const MUSL:bool>(
        before:&K, prior:&Signals<S,MUSL>, command:NativeCommand, scratch:Scratch, name:&[u8], callback:C,
        signals:&Signals<S,MUSL>, exit:ExitReceipt<S>, r:NativeRun<K,Signals<S,MUSL>,C>,
    )
        requires settled(before,prior,command,scratch,name,callback,signals,exit,r),
        ensures ({
            let (report,release,resources)=r.2@;
            let log=release.restored.chronology();
            let start=prior.chronology().len();
            &&& release.session(before,&command,selected_lease(scratch),prior,report)
            &&& (resources.state is Completed) == (report.restoration.first() is Ok
                && exists|i:int| #[trigger] primary_zero(start,log,i))
            &&& resources.state matches completion::CompletionState::Completed(c,reply)
                ==> c==callback && callback.called(reply)
                    && r.1@.completed(&resources.scratch.after,callback,reply)
                    && r.0==match reply { Ok(()) => Ok(Some(0)), Err(e) => Err(e) }
            &&& forall|error:Error| #[trigger] report.cli_error(error) ==
                (r.0==Err(error) && resources.state==completion::CompletionState::Discarded(callback)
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
        let lease=selected_lease(scratch);
        assert(completion::returning_code(WaitStatus(0))==0) by(compute);
        if report.outcome==launch::CommandResult::Exited(WaitStatus(0)) {
            crate::primary::caller(before,&command,lease,prior,&release,report,0,WaitStatus(0));
            assert(primary_zero(start,log,signals::restore_start(&release.restored)-1));
        } else {
            assert forall|i:int| !#[trigger] primary_zero(start,log,i) by {
                crate::primary::caller(before,&command,lease,prior,&release,report,i,WaitStatus(0));
            }
        }
    }
    fn finish_retired<K,S,C:Invoke,const MUSL:bool>(
        actor:K, original:Ghost<(K,NativeCommand,Signals<S,MUSL>)>, release:Ghost<ParentRelease<Signals<S,MUSL>,K>>,
        name:&[u8], target:Target, signals:&mut Signals<S,MUSL>, exit:&mut Ghost<ExitReceipt<S>>,
        report:launch::Report<Error>, scratch:Scratch, callback:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:StderrActor<Child=S>+CallbackEffects<C>, S:native_child::Kernel+Boundary,
        requires callback.callable(), holds_owner(&original@.0,scratch), separate::<K>(&original@.1,scratch), release_spelling(scratch),
            supervised(&original@.0,&original@.2,original@.1,scratch,Some(name),report,release@,&actor),
            *old(signals)==release@.restored, old(signals).native is Some, old(exit)@ is None,
        ensures settled(&original@.0,&original@.2,original@.1,scratch,name,callback,final(signals),final(exit)@,r),
    {
        let ((after,observed), directive) = physical::finish(actor,target,report,scratch,callback);
        let result = native_exit_signal::apply(directive,signals,exit);
        proof {
            native_commit::retain(&original@.0,&release@.retiring,&observed@.scratch.before);
            native_commit::retain(&original@.0,&observed@.scratch.before,&after);
        }
        (result,Ghost(after),Ghost((report,release@,observed@)))
    }
    pub(crate) fn native_run_then<K,S,P,C:Invoke,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
        name:&[u8], exit:&mut Ghost<ExitReceipt<S>>, command:NativeCommand, scratch:Scratch, complete:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:StderrActor<Child=S>+CallbackEffects<C>, S:native_child::Kernel+Boundary, P:ProcessId<Task=K::Task>,
        requires old(signals).native is Some,
            crate::native_task::matches_target::<K>(target,MUSL),
            files::captured_bindings(command.hooks@,pipes.table()), holds_owner(&pipes,scratch), old(exit)@ is None,
            separate::<K>(&command,scratch), release_spelling(scratch), complete.callable(),
        ensures settled(&pipes,old(signals),command,scratch,name,complete,final(signals),final(exit)@,r),
    {
        let original = Ghost((pipes,command,*signals));
        let lease = match &scratch { Some(value) => value.lease(), None => None };
        let (report,release,after) = native_parent::run_command(
            pipes,command,lease,signals,process,target,StderrWriter,Some(name),
        );
        finish_retired(after, original, release, name, target, signals, exit, report, scratch, complete)
    }
    pub(crate) open spec fn tool_image(
        tool:&Tool, owners:Seq<Lease>, args:Seq<Seq<u8>>, capture:u8, identity:int, command:&NativeCommand,
    ) -> bool {
        &&& command.line.readable() && command.line.program()==native_word(tool.vendor_bytes())
        &&& command.line.argv()==seq![native_word(tool.argv0_bytes())]+args.map_values(|w:Seq<u8>|native_word(w))
        &&& command.saw_nul@ == crate::command_words::rejected(tool.vendor_bytes(),tool.argv0_bytes(),args)
        &&& command.line.rejects() == command.saw_nul@
        &&& command.identity@==identity && command.lease_hook(0)==(if owners.len()==0 { None } else { Some(owners) })
        &&& crate::supervised_command::environment(&command.env,None)
        &&& command.pgroup() is None && command.cwd is None
        &&& command.credentials.uid is None && command.credentials.gid is None
        &&& command.stdin is None && command.stdout is None && command.stderr is None
        &&& exists|state:caller::CallerState| #[trigger] caller::decodes(capture,state)
            && command.tool_caller(if caller::restore_needed(state) {Some(state)} else {None})
    }
    pub(crate) open spec fn submitted(
        tool:&Tool,owners:Seq<Lease>,args:Seq<Seq<u8>>,capture:u8,identity:int,admission:Admission,origin:ForkOrigin,lease:Option<Lease>,
    ) -> bool {
        let hooks = origin.1.1;
        let prefix = if lease is Some { hooks.drop_last() } else { hooks };
        &&& origin.0 == (admission.handle,admission.pid)
        &&& origin.1.0 == (identity,Some(admission.group.configured()))
        &&& origin.1.2 == (tool.vendor_bytes(),seq![tool.argv0_bytes()] + args)
        &&& origin.4 is None && origin.1.3.cwd is None
        &&& origin.1.3.credentials.uid is None && origin.1.3.credentials.gid is None
        &&& files::captured_bindings(hooks,origin.2)
        &&& origin.1.4 is Some && native_parent::no_callers(hooks)
        &&& exists|state:caller::CallerState| #[trigger] caller::decodes(capture,state) && {
            &&& crate::native_pipes::tool_actions(prefix,if caller::restore_needed(state) {Some(state)} else {None})
            &&& captured_lease(prefix,0) == if owners.len() == 0 { None } else { Some(owners) }
        }
        &&& lease matches Some(file) ==> captured_lease(hooks,0) matches Some(extra) && {
            &&& extra.len() == 1 && crate::staged::duplicate_of(&file,&extra[0])
            &&& files::marked(extra[0],origin.2,true)
            &&& !files::captured(owners,extra[0].slot())
        }
    }

    // The launch receipt is shared by the public report and completion paths.
    // A borrowed lease appends one fresh owner after the original Tool hooks.
    pub(crate) proof fn submit_tool<K:native_parent::ForkTimeline,S:crate::raw_sigaction::Kernel,const MUSL:bool>(
        tool:&Tool,owners:Seq<Lease>,words:Seq<Seq<u8>>,capture:u8,identity:int,cmd:&NativeCommand,before:&K,lease:Option<Lease>,
        release:&ParentRelease<Signals<S,MUSL>,K>,admission:Admission,prior:&Signals<S,MUSL>,report:launch::Report<Error>,
    )
        requires tool_image(tool,owners,words,capture,identity,cmd),
            release.session(before,cmd,lease,prior,report),
            release.stage matches Stage::Spawned(a,_) && a == admission,
        ensures crate::native_stdio_guard::channel(before,&release.retiring).origin() matches Some(origin)
            && submitted(tool,owners,words,capture,identity,admission,origin,lease),
    {
        crate::supervised_command::accepted_input(cmd.saw_nul@,&cmd.env);
        let origin = crate::native_stdio_guard::channel(before,&release.retiring).origin()->Some_0;
        crate::supervised_command::inherited_only(&cmd.env,origin.4);
        assert(words.map_values(|w:Seq<u8>|native_word(w)) =~= words);
        let state = choose|s:caller::CallerState| #[trigger] caller::decodes(capture,s)
            && cmd.tool_caller(if caller::restore_needed(s) {Some(s)} else {None});
        if lease is Some {
            let all = owners;
            let actual = release.command.hooks@;
            let extra = actual.last().owners();
            assert(origin.1.1.drop_last() =~= cmd.hooks@);
            assert forall|j:int| 0 <= j < all.len() implies
                (#[trigger] all[j]).slot() != extra[0].slot() by {
                assert(cmd.hooks@[cmd.hooks@.len()-1].owners()[j] == all[j]);
            }
        }
        let hooks = origin.1.1;
        assert forall|i:int| 0 <= i < hooks.len() implies !(#[trigger] hooks[i] is Caller) by {
            if i < cmd.hooks@.len() { assert(hooks[i] == cmd.hooks@[i]); }
        }
    }
    impl Tool {
        pub(crate) fn supervise_entry<K,S,P,D:crate::caller_hook::Dispatch,const MUSL:bool>(
            &self, pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
            exit:&mut Ghost<ExitReceipt<S>>, word:&PAtomicU8,permission:&mut Tracked<PermissionU8>,
            identity:Ghost<int>,
        ) -> (r:(NativeRun<K,Signals<S,MUSL>,EmptyCompletion>,Ghost<NativeCommand>))
            where K:StderrActor<Child=S>+CallbackEffects<EmptyCompletion>, S:native_child::Kernel+Boundary,
                P:ProcessId<Task=K::Task>,
            requires old(signals).native is Some,
                crate::native_task::matches_target::<K>(target,MUSL), old(exit)@ is None,
                word.id() == old(permission)@.id(),

            ensures word.id() == final(permission)@.id(),
                tool_image(self,Seq::empty(),self.args@.map_values(|w:Vec<u8>| w@),old(permission)@.value(),identity@,&r.1@),
                exists|name:&[u8]| name@ == self.name_bytes()
                    && #[trigger] settled(&pipes,old(signals),r.1@,None,name,EmptyCompletion,final(signals),final(exit)@,r.0),
                !(r.0.2@.1.stage is LeaseFailed),
                r.0.2@.1.stage is Spawned ==> native_parent::command_at_fork(&pipes,&r.0.2@.1.retiring,&r.0.2@.1.command)
                    && r.0.2@.1.command.image() == r.1@.image(),
                r.0.2@.1.stage matches Stage::Spawned(admission,_) ==>
                    crate::native_stdio_guard::channel(&pipes,&r.0.2@.1.retiring).origin() matches Some(origin)
                    && submitted(self,Seq::empty(),self.args@.map_values(|w:Vec<u8>|w@),old(permission)@.value(),identity@,admission,origin,None),
                r.0.1@ == r.0.2@.2.scratch.before,
                match r.0.2@.0.result() {
                    Err(error) => r.0.0 == Err(error),
                    Ok(Outcome::LaunchFailed(_)) => r.0.0 == Ok(Some(LAUNCH_FAILED)),
                    Ok(Outcome::Exited(status)) => r.0.0 == Ok(Some(completion::returning_code(status)))
                        || (r.0.0 == Ok(None) && status.cause() is Signal),
                },
        {
            let name = self.name().as_bytes();
            let state = crate::native_invocation::load(word,Tracked(permission.borrow()));
            let command = self.assemble_slice::<D>(state,&self.args,None,Ghost(old(permission)@.value()),identity);
            let ghost built = command;
            let run = native_run_then(pipes, signals, process, target, name, exit, command, None, EmptyCompletion);
            let result = (run, Ghost(built));
            proof {
                assert(WaitStatus(0).cause() == super::child::Termination::Code(0)) by(compute_only);
                assert(settled(&pipes,old(signals),result.1@,None,name,EmptyCompletion,signals,exit@,result.0));
                let (report,release,cut) = result.0.2@;
                if let Stage::Spawned(admission,_) = release.stage {
                    submit_tool(self,Seq::empty(),self.args@.map_values(|w:Vec<u8>| w@),
                        old(permission)@.value(),identity@,&result.1@,&pipes,None,&release,admission,old(signals),report);
                }
                no_scratch_cut(cut.scratch);
                assert(physical::ordered(None,result.0.1@,cut));
                let directive = choose|directive:Result<completion::ExitDirective,Error>|
                    producer::finished(report.result(),cut.state,EmptyCompletion,directive)
                    && native_exit_signal::resolved(directive,&release.restored,signals,exit@,result.0.0);
            }
            result
        }
    }

    spec fn coordinate(cwd: Option<Seq<u8>>, output: Seq<u8>) -> Seq<u8> {
        match cwd {
            Some(dir) if output.len() > 0 && output[0] != b'/' => unix_path::prefix(dir) + output,
            _ => output,
        }
    }


}
#[path = "../files/public_producer_direct.rs"]
mod direct_native;
