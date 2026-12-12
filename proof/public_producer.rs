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
    command_words,
    entry::LAUNCH_FAILED,
    inheritance::{self as files, HookTarget},
    launch::{self, Stage},
    native_child, native_commit,
    native_delivery::{self as delivery, ProcessId},
    native_exit_signal,
    native_fcntl::Target,
    native_pipes::native_parent::{self, ParentRelease, StderrActor, StderrWriter},
    native_pipes::{Command as NativeCommand, Lease, retire_configured_stdio},
    native_signals,
    native_wait::Error,
    producer::finish_gate,
    public_exec::Tool,
    scratch_lease::{
        completion::{self as physical, CallbackEffects, EmptyCompletion, Native, ResourceCut},
        public::{ProducerScratch, holds_owner, no_scratch, no_scratch_cut, release_ready},
    },
    signals::{self, SignalIo},
    staged::Owners,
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
        requires old(runner).run() is None, old(resources).state() is Pending, old(exit).phase() is Ready,
        ensures final(runner).run() matches Some((cmd,lease,report)) && cmd == command && lease == scratch
            && completion::completed(report.result(),final(resources).state(),complete,final(exit).phase(),result),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/run-then.rs"))
    }

    #[cfg(pinned_response)]
    type Scratch = ProducerScratch;

    #[cfg(pinned_response)]
    type Signals<S,const MUSL:bool> = native_signals::LinuxSignalIo<native_signals::Bound<S,MUSL>>;

    #[cfg(pinned_response)]
    type NativeRun<K,S,C> = (
        Result<i32,Error>,K,Ghost<(RunResult<Error>,ParentRelease<S,K>,ResourceCut<K,C>)>,
    );

    #[cfg(pinned_response)]
    spec fn selected_lease(scratch:Scratch) -> Option<Lease> {
        match scratch { Some(dir) => dir.held_file(), None => None }
    }

    #[cfg(pinned_response)]
    pub(crate) closed spec fn supervised<K:StderrActor,S:signals::SignalIo<Mask=delivery::Mask,Child=native_signals::Action,Error=Error>>(
        before:&K, prior:&S, command:NativeCommand, scratch:Scratch, name:Option<&[u8]>,
        report:RunResult<Error>, release:ParentRelease<S,K>, after:&K,
    ) -> bool {
        let lease = selected_lease(scratch);
        &&& release.session(before,&command,lease is Some,prior,report)
        &&& match lease {
            Some(file) => release.lease_failure(before,&command,Some(&file),report)
                && (release.stage is Spawned ==> files::lease_capture(file,command.captures(),release.command.captures())),
            None => !(release.stage is LeaseFailed)
                && (release.stage is Spawned ==> release.command.captures() == command.captures()),
        }
        &&& release.command.identity@ == command.identity@
        &&& release.diagnosed::<StderrWriter>(native_parent::launch_message(name,release.command.line.program(),report))
        &&& release.stage matches Stage::Spawned(admission,_,_) ==> (
            release.inherited() matches Some((owner,table)) && owner == (admission.handle,admission.pid)
            && files::captured_bindings(release.command.captures(),table)
            && native_parent::original_image(&release.retiring,
                files::supplied_image(&command,&release.command,lease is Some)))
        &&& command_drop::complete(release.command.hooks@,release.callbacks.0,release.retiring.table(),release.callbacks.1)
        &&& after.table() == retire_configured_stdio(release.callbacks.1,&release.command)
        &&& native_commit::retains(before,&release.retiring)
        &&& native_commit::retains(&release.retiring,after)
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
    type ExitReceipt<S> = Option<(native_exit_signal::Exit<S>,native_exit_signal::Exit<S>)>;

    #[cfg(pinned_response)]
    spec fn exit_phase<S:native_exit_signal::Kernel>(receipt:ExitReceipt<S>) -> completion::ExitPhase {
        match receipt { Some((_,after)) => after.phase(), None => completion::ExitPhase::Ready }
    }

    #[cfg(pinned_response)]
    spec fn continued<S:native_exit_signal::Kernel>(
        outcome: Result<Outcome<Error>,Error>, restored: Option<S>, live: Option<S>, receipt: ExitReceipt<S>,
    ) -> bool {
        match outcome {
            Ok(Outcome::Exited(status)) if status.0 != 0 => {
                &&& restored matches Some(prior)
                &&& receipt matches Some((before,after))
                &&& native_exit_signal::returning_cut(&prior,&before.thread(),status)
                &&& before.phase() is Ready && completion::exit_path(status,&before,&after)
                &&& native_exit_signal::fatal_fallback(status,&before,&after)
                &&& live == Some(after.thread())
            },
            _ => receipt is None,
        }
    }

    #[cfg(pinned_response)]
    fn propagate_restored<S:native_exit_signal::Kernel,G:Completion<C,Error=Error>,C,const MUSL:bool>(
        effects:&G, signals:&mut Signals<S,MUSL>, receipt:&mut Ghost<ExitReceipt<S>>, status:WaitStatus,
    ) -> (r:i32)
        requires effects.state() is Discarded, !(old(signals).phase() is Supervising),
            old(receipt)@ is None, status.0 != 0,
        ensures signals::extended(old(signals),final(signals),0),
            continued(Ok(Outcome::Exited(status)),old(signals).signal_actor(),final(signals).signal_actor(),final(receipt)@),
            completion::exit_phase(status,exit_phase(final(receipt)@)),
            r == completion::returning_code(status),
    {
        let native = signals.lend();
        let ghost lent = *signals;
        let mut exit = native_exit_signal::Exit::from_return(native,status);
        let ghost before = exit;
        let code = native_exit_signal::exit_status(&mut exit,status);
        *receipt = Ghost(Some((before,exit)));
        signals.resume(exit.into_thread());
        proof { signals::chain(old(signals),&lent,signals,0,0); }
        code
    }

    #[cfg(pinned_response)]
    fn native_finish<S:native_exit_signal::Kernel,G:Completion<C,Error=Error>,C,const MUSL:bool>(
        effects:&mut G, signals:&mut Signals<S,MUSL>, exit:&mut Ghost<ExitReceipt<S>>,
        report:RunResult<Error>, scratch:G::Scratch, callback:C,
    ) -> (r:Result<i32,Error>)
        requires old(effects).state() is Pending, !(old(signals).phase() is Supervising), old(exit)@ is None,
        ensures completion::completed(report.result(),final(effects).state(),callback,exit_phase(final(exit)@),r),
            signals::extended(old(signals),final(signals),0),
            continued(report.result(),old(signals).signal_actor(),final(signals).signal_actor(),final(exit)@),
            final(effects).origin() == old(effects).origin(),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-finish.rs"))
    }

    #[cfg(pinned_response)]
    pub(crate) trait RunContext<S:native_child::Kernel,C>: StderrActor<Child=S> + CallbackEffects<C> {
        // The reserved original owner remains live through returning Rust
        // command teardown. A cleanup scope is attached to the current path
        // binding at that cut, which caller destructors may have changed.
        proof fn scratch_at_retirement<const MUSL:bool>(
            &self,before:&Self,prior:&Signals<S,MUSL>,command:NativeCommand,scratch:Scratch,name:&[u8],
            report:RunResult<Error>,release:ParentRelease<Signals<S,MUSL>,Self>,
        )
            requires holds_owner(before,scratch),
                supervised(before,prior,command,scratch,Some(name),report,release,self),
            ensures release_ready(self,scratch);
    }

    #[cfg(pinned_response)]
    pub(crate) closed spec fn settled<K:RunContext<S,C>,S:native_child::Kernel+native_exit_signal::Kernel,C,const MUSL:bool>(
        before:&K, prior:&Signals<S,MUSL>, command:NativeCommand, scratch:Scratch, name:&[u8], callback:C,
        signals:&Signals<S,MUSL>, exit:ExitReceipt<S>, r:NativeRun<K,Signals<S,MUSL>,C>,
    ) -> bool {
        let (report,release,resources) = r.2@;
        &&& supervised(before,prior,command,scratch,Some(name),report,release,&resources.command_retired)
        &&& physical::ordered(resources.command_retired,scratch,r.1,resources.state,Some(resources.scratch))
        &&& native_commit::retains(before,&r.1)
        &&& completion::completed(report.result(),resources.state,callback,exit_phase(exit),r.0)
        // Exit propagation may change the native actor after the final restoration call.
        &&& signals::extended(&release.restored,signals,0)
        &&& continued(report.result(),release.restored.signal_actor(),signals.signal_actor(),exit)
        &&& report.result() matches Ok(Outcome::Exited(status))
            ==> crate::reaped_status(release.stage,report,status)
    }

    #[cfg(pinned_response)]
    fn finish_retired<K,S,C,const MUSL:bool>(
        actor:K, original:Ghost<(K,NativeCommand,Signals<S,MUSL>)>, release:Ghost<ParentRelease<Signals<S,MUSL>,K>>,
        name:&[u8], target:Target, signals:&mut Signals<S,MUSL>, exit:&mut Ghost<ExitReceipt<S>>,
        report:RunResult<Error>, scratch:Scratch, callback:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:RunContext<S,C>, S:native_child::Kernel+native_exit_signal::Kernel,
        requires holds_owner(&original@.0,scratch),
            supervised(&original@.0,&original@.2,original@.1,scratch,Some(name),report,release@,&actor),
            *old(signals)==release@.restored, !(old(signals).phase() is Supervising), old(exit)@ is None,
        ensures settled(&original@.0,&original@.2,original@.1,scratch,name,callback,final(signals),final(exit)@,r),
    {
        proof { actor.scratch_at_retirement(&original@.0,&original@.2,original@.1,scratch,name,report,release@); }
        let mut resources = Native::from_retired(actor,target,scratch);
        let result = native_finish(&mut resources,signals,exit,report,(),callback);
        let (after,observed) = resources.finish();
        proof {
            native_commit::retain(&original@.0,&release@.retiring,&observed@.command_retired);
            native_commit::retain(&original@.0,&observed@.command_retired,&after);
        }
        (result,after,Ghost((report,release@,observed@)))
    }

    #[cfg(pinned_response)]
    fn native_run<K,S,P,C,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
        name:&[u8], exit:&mut Ghost<ExitReceipt<S>>, command:NativeCommand, scratch:Scratch, callback:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:RunContext<S,C>, S:native_child::Kernel+native_exit_signal::Kernel, P:ProcessId<Task=K::Task>,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            crate::native_task::matches_target::<K>(target,MUSL),
            files::captured_bindings(command.captures(),pipes.table()), holds_owner(&pipes,scratch), old(exit)@ is None,
        ensures settled(&pipes,old(signals),command,scratch,name,callback,final(signals),final(exit)@,r),
    {
        let original = Ghost((pipes,command,*signals));
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-run.rs"))
    }

    #[cfg(pinned_response)]
    pub(crate) fn native_run_then<K,S,P,C,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
        name:&[u8], exit:&mut Ghost<ExitReceipt<S>>, command:NativeCommand, scratch:Scratch, complete:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:RunContext<S,C>, S:native_child::Kernel+native_exit_signal::Kernel, P:ProcessId<Task=K::Task>,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            crate::native_task::matches_target::<K>(target,MUSL),
            files::captured_bindings(command.captures(),pipes.table()), holds_owner(&pipes,scratch), old(exit)@ is None,
        ensures settled(&pipes,old(signals),command,scratch,name,complete,final(signals),final(exit)@,r),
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
    pub(crate) closed spec fn tool_image(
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
    impl Tool<Owners<Arc<Lease>>> {
        fn build_for_supervise(&self,word:&PAtomicU8,permission:&mut Tracked<PermissionU8>,
            args:&[Vec<u8>],identity:Ghost<int>,
        ) -> (command:NativeCommand)
            requires word.id() == old(permission)@.id(),
            ensures word.id() == final(permission)@.id(),
                tool_image(self,args@.map_values(|w:Vec<u8>| w@),old(permission)@.value(),identity@,&command),
        {
            use crate::command_words::Image;
            let image:Physical<Lease> = self.command(word,permission,args);
            let ghost words = args@.map_values(|w:Vec<u8>| w@);
            let ghost state = choose|state:caller::CallerState| #[trigger] caller::decodes(old(permission)@.value(),state)
                && image.settings()==command_words::settings(self.argv0@,state,self.inputs,words);
            proof {
                image.identifies(self.argv0@,state,self.inputs,words);
                assert(image.restoration() =~= if caller::restore_needed(state) {seq![state]} else {Seq::empty()});
            }
            image.into_supervised(identity)
        }

        pub(crate) fn supervise_entry<K,S,P,const MUSL:bool>(
            &self, pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
            exit:&mut Ghost<ExitReceipt<S>>, word:&PAtomicU8,permission:&mut Tracked<PermissionU8>,
            identity:Ghost<int>,
        ) -> (r:(NativeRun<K,Signals<S,MUSL>,EmptyCompletion>,Ghost<NativeCommand>))
            where K:RunContext<S,EmptyCompletion>, S:native_child::Kernel+native_exit_signal::Kernel,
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
                r.0.1 == r.0.2@.2.command_retired,
                r.0.0 == match r.0.2@.0.result() {
                    Err(error) => Err(error),
                    Ok(Outcome::LaunchFailed(_)) => Ok(LAUNCH_FAILED),
                    Ok(Outcome::Exited(status)) => Ok(completion::returning_code(status)),
                },
        {
            proof { no_scratch(&pipes); }
            let name = self.name.as_slice();
            let result = include!(concat!(env!("PUBLIC_PRODUCER"),"/supervise.rs"));
            proof {
                assert(settled(&pipes,old(signals),result.1@,None,name,EmptyCompletion,signals,exit@,result.0));
                let (report,_,cut) = result.0.2@;
                no_scratch_cut(cut.scratch);
                assert(physical::ordered(cut.command_retired,None,result.0.1,cut.state,Some(cut.scratch)));
                assert(completion::completed(report.result(),cut.state,EmptyCompletion,exit_phase(exit@),result.0.0));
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
