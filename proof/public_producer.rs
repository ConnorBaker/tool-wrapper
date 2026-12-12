//! Connect the library producer wrappers to their checked operations.

use crate::completion::{self, Completion, ExitIo, Resources};
use crate::direct::{self, DirectEditOutcome, Output};
use crate::generated_file::{DirectEditError, inner, public_result};
use crate::producer::{self, RunResult, Runner};
use crate::unix_path;
use vstd::prelude::*;

#[cfg(pinned_response)]
use crate::{
    child::{Outcome, WaitStatus},
    command_drop,
    entry::LAUNCH_FAILED,
    inheritance::{self as files, HookTarget},
    launch::{self, Stage},
    native_child, native_commit,
    native_delivery::{self as delivery, Architecture, Libc, ProcessId},
    native_exit_signal,
    native_fcntl::Target,
    native_pipes::native_parent::{self, ParentRelease, StderrActor, StderrWriter},
    native_pipes::{Command as NativeCommand, Lease, retire_configured_stdio},
    native_signals,
    native_wait::Error,
    producer::finish_gate,
    scratch_lease::{
        completion::{self as physical, CallbackEffects, Native, ResourceCut},
        public::{ProducerScratch, holds_owner, release_ready},
    },
    signals::{self, SignalIo},
};

verus! {

    fn complete<E,C: FnOnce() -> Result<(),E>>(callback: C) -> (result: Result<(),E>)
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
    pub(crate) closed spec fn supervised<K:StderrActor,S:signals::SignalIo<Mask=crate::native_delivery::Mask,Error=Error>>(
        before:&K, command:NativeCommand, scratch:Scratch, name:Option<&[u8]>,
        report:RunResult<Error>, release:ParentRelease<S,K>, after:&K,
    ) -> bool {
        &&& launch::reported(release.stage,delivery::watched_mask(),Error::ImplicitPipes,report)
        &&& launch::signal_reported(release.stage,&release.restored,report)
        &&& release.command.identity@ == command.identity@
        &&& release.diagnosed::<StderrWriter>(native_parent::launch_message(name,release.command.line.program(),report))
        &&& release.stage matches Stage::Spawned(admission,_,_) ==> (
            release.inherited() matches Some((owner,table)) && owner == (admission.handle,admission.pid)
            && files::captured_bindings(release.command.captures(),table)
            && match selected_lease(scratch) {
                Some(lease) => files::lease_capture(lease,command.captures(),release.command.captures()),
                None => release.command.captures() == command.captures(),
            })
        &&& command_drop::complete(release.command.hooks@,release.callbacks.0,release.retiring.table(),release.callbacks.1)
        &&& after.table() == retire_configured_stdio(release.callbacks.1,&release.command)
        &&& native_commit::retains(before,&release.retiring)
        &&& native_commit::retains(&release.retiring,after)
    }

    #[cfg(pinned_response)]
    fn native_supervise<K,S,P,const MUSL:bool>(
        pipes:K, name:&[u8], command:NativeCommand, scratch:&Scratch, diagnose_launch:bool,
        signals:&mut Signals<S,MUSL>, process:&mut P, arch:Architecture, libc:Libc,
    ) -> (r:(RunResult<Error>,Ghost<ParentRelease<Signals<S,MUSL>,K>>,K))
        where K:StderrActor<Child=S>, S:native_child::Kernel, P:ProcessId,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            files::captured_bindings(command.captures(),pipes.table()),
        ensures supervised(&pipes,command,*scratch,if diagnose_launch { Some(name) } else { None },r.0,r.1@,&r.2),
            *final(signals) == r.1@.restored, !(final(signals).phase() is Supervising),
    {
        let (command,lease,diagnostic_name) = include!(concat!(env!("PUBLIC_PRODUCER"),"/supervisor-inputs.rs"));
        native_parent::run_command(pipes,command,lease,signals,process,arch,libc,&mut StderrWriter,diagnostic_name)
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
        ensures continued(Ok(Outcome::Exited(status)),old(signals).signal_actor(),final(signals).signal_actor(),final(receipt)@),
            completion::exit_phase(status,exit_phase(final(receipt)@)),
            r == completion::returning_code(status),
    {
        let native = signals.lend();
        let mut exit = native_exit_signal::Exit::from_return(native,status);
        let ghost before = exit;
        let code = native_exit_signal::exit_status(&mut exit,status);
        *receipt = Ghost(Some((before,exit)));
        signals.resume(exit.into_thread());
        code
    }

    #[cfg(pinned_response)]
    fn native_finish<S:native_exit_signal::Kernel,G:Completion<C,Error=Error>,C,const MUSL:bool>(
        effects:&mut G, signals:&mut Signals<S,MUSL>, exit:&mut Ghost<ExitReceipt<S>>,
        report:RunResult<Error>, scratch:G::Scratch, callback:C,
    ) -> (r:Result<i32,Error>)
        requires old(effects).state() is Pending, !(old(signals).phase() is Supervising), old(exit)@ is None,
        ensures completion::completed(report.result(),final(effects).state(),callback,exit_phase(final(exit)@),r),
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
            &self,before:&Self,command:NativeCommand,scratch:Scratch,name:&[u8],
            report:RunResult<Error>,release:ParentRelease<Signals<S,MUSL>,Self>,
        )
            requires holds_owner(before,scratch),
                supervised(before,command,scratch,Some(name),report,release,self),
            ensures release_ready(self,scratch);
    }

    #[cfg(pinned_response)]
    pub(crate) closed spec fn settled<K:RunContext<S,C>,S:native_child::Kernel+native_exit_signal::Kernel,C,const MUSL:bool>(
        before:&K, command:NativeCommand, scratch:Scratch, name:&[u8], callback:C,
        signals:&Signals<S,MUSL>, exit:ExitReceipt<S>, r:NativeRun<K,Signals<S,MUSL>,C>,
    ) -> bool {
        let (report,release,resources) = r.2@;
        &&& supervised(before,command,scratch,Some(name),report,release,&resources.command_retired)
        &&& physical::ordered(resources.command_retired,scratch,r.1,resources.state,Some(resources.scratch))
        &&& native_commit::retains(before,&r.1)
        &&& completion::completed(report.result(),resources.state,callback,exit_phase(exit),r.0)
        &&& continued(report.result(),release.restored.signal_actor(),signals.signal_actor(),exit)
        &&& report.result() matches Ok(Outcome::Exited(status))
            ==> crate::reaped_status(release.stage,report,status)
    }

    #[cfg(pinned_response)]
    fn finish_retired<K,S,C,const MUSL:bool>(
        actor:K, original:Ghost<(K,NativeCommand)>, release:Ghost<ParentRelease<Signals<S,MUSL>,K>>,
        name:&[u8], target:Target, signals:&mut Signals<S,MUSL>, exit:&mut Ghost<ExitReceipt<S>>,
        report:RunResult<Error>, scratch:Scratch, callback:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:RunContext<S,C>, S:native_child::Kernel+native_exit_signal::Kernel,
        requires holds_owner(&original@.0,scratch),
            supervised(&original@.0,original@.1,scratch,Some(name),report,release@,&actor),
            *old(signals)==release@.restored, !(old(signals).phase() is Supervising), old(exit)@ is None,
        ensures settled(&original@.0,original@.1,scratch,name,callback,final(signals),final(exit)@,r),
    {
        proof { actor.scratch_at_retirement(&original@.0,original@.1,scratch,name,report,release@); }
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
        where K:RunContext<S,C>, S:native_child::Kernel+native_exit_signal::Kernel, P:ProcessId,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            old(signals).signal_target() == target,
            files::captured_bindings(command.captures(),pipes.table()), holds_owner(&pipes,scratch), old(exit)@ is None,
        ensures settled(&pipes,command,scratch,name,callback,final(signals),final(exit)@,r),
    {
        let original = Ghost((pipes,command));
        let (arch,libc) = delivery::platform(target);
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-run.rs"))
    }

    #[cfg(pinned_response)]
    pub(crate) fn native_run_then<K,S,P,C,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, target:Target,
        name:&[u8], exit:&mut Ghost<ExitReceipt<S>>, command:NativeCommand, scratch:Scratch, complete:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>,C>)
        where K:RunContext<S,C>, S:native_child::Kernel+native_exit_signal::Kernel, P:ProcessId,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            old(signals).signal_target() == target,
            files::captured_bindings(command.captures(),pipes.table()), holds_owner(&pipes,scratch), old(exit)@ is None,
        ensures settled(&pipes,command,scratch,name,complete,final(signals),final(exit)@,r),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-run-then.rs"))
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
