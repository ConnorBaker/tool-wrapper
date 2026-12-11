//! Connect the library producer wrappers to their checked operations.

use crate::completion::{self, Completion, ExitIo, Resources};
use crate::direct::{self, DirectEditOutcome, Output};
use crate::generated_file::{DirectEditError, inner, public_result};
use crate::producer::{self, RunResult, Runner};
use crate::unix_path;
use vstd::prelude::*;

#[cfg(pinned_response)]
use crate::{
    child::Outcome,
    command_drop,
    inheritance::{self as files, HookTarget},
    launch::{self, Stage},
    native_child, native_commit,
    native_delivery::{self as delivery, Architecture, Libc, ProcessId},
    native_exit_signal,
    native_pipes::native_parent::{self, ForkTimeline, LaunchWriter, ParentRelease},
    native_pipes::{Command as NativeCommand, Lease, retire_configured_stdio},
    native_signals,
    native_wait::Error,
    scratch_lease::{Owner, public::ScratchDirectory},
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
    type Scratch = Option<ScratchDirectory<Owner>>;

    #[cfg(pinned_response)]
    type Signals<S,const MUSL:bool> = native_signals::LinuxSignalIo<native_signals::Bound<S,MUSL>>;

    #[cfg(pinned_response)]
    type NativeRun<K,S> = (Result<i32,Error>,K,Ghost<(RunResult<Error>,ParentRelease<S,K>)>);

    #[cfg(pinned_response)]
    spec fn selected_lease(scratch:Scratch) -> Option<Lease> {
        match scratch { Some(dir) => dir.held_file(), None => None }
    }

    #[cfg(pinned_response)]
    spec fn supervised<K:ForkTimeline,S:signals::SignalIo<Mask=crate::native_delivery::Mask,Error=Error>>(
        before:&K, command:NativeCommand, scratch:Scratch, name:Option<&[u8]>,
        report:RunResult<Error>, release:ParentRelease<S,K>, after:&K,
    ) -> bool {
        &&& launch::reported(release.stage,delivery::watched_mask(),Error::ImplicitPipes,report)
        &&& launch::signal_reported(release.stage,&release.restored,report)
        &&& release.command.identity@ == command.identity@
        &&& release.diagnostic == native_parent::launch_message(name,release.command.line.program(),report)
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
    fn native_supervise<K,S,P,D,const MUSL:bool>(
        pipes:K, name:&[u8], command:NativeCommand, scratch:&Scratch, diagnose_launch:bool,
        signals:&mut Signals<S,MUSL>, process:&mut P, diagnostic:&mut D, arch:Architecture, libc:Libc,
    ) -> (r:(RunResult<Error>,Ghost<ParentRelease<Signals<S,MUSL>,K>>,K))
        where K:ForkTimeline<Child=S>+command_drop::Runtime, S:native_child::Kernel, P:ProcessId, D:LaunchWriter<K>,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            files::captured_bindings(command.captures(),pipes.table()),
            diagnose_launch ==> old(diagnostic).enabled(),
        ensures supervised(&pipes,command,*scratch,if diagnose_launch { Some(name) } else { None },r.0,r.1@,&r.2),
            final(diagnostic).attempts() == match r.1@.diagnostic {
                Some(attempt) => old(diagnostic).attempts().push(attempt),
                None => old(diagnostic).attempts(),
            },
    {
        let (command,lease,diagnostic_name) = include!(concat!(env!("PUBLIC_PRODUCER"),"/supervisor-inputs.rs"));
        native_parent::run_command(pipes,command,lease,signals,process,arch,libc,diagnostic,diagnostic_name)
    }

    #[cfg(pinned_response)]
    pub(crate) closed spec fn settled<K:ForkTimeline,S:signals::SignalIo<Mask=crate::native_delivery::Mask,Error=Error>,
        X:native_exit_signal::Kernel,C>(
        before:&K, command:NativeCommand, scratch:Scratch, name:&[u8], callback:C,
        state:completion::CompletionState<C,Error>, exit_before:&native_exit_signal::Exit<X>,
        exit_after:&native_exit_signal::Exit<X>, r:NativeRun<K,S>,
    ) -> bool {
        let (report,release) = r.2@;
        &&& supervised(before,command,scratch,Some(name),report,release,&r.1)
        &&& completion::completed(report.result(),state,callback,exit_after.phase(),r.0)
        &&& completion::completed_exit(report.result(),exit_before,exit_after)
        &&& report.result() matches Ok(Outcome::Exited(status))
            ==> crate::reaped_status(release.stage,report,status)
    }

    #[cfg(pinned_response)]
    fn native_run<K,S,P,D,G,X,C,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, diagnostic:&mut D, arch:Architecture, libc:Libc,
        name:&[u8], resources:&mut G, exit:&mut native_exit_signal::Exit<X>, command:NativeCommand, scratch:Scratch, callback:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>>)
        where K:ForkTimeline<Child=S>+command_drop::Runtime, S:native_child::Kernel, P:ProcessId, D:LaunchWriter<K>,
            G:Completion<C,Scratch=Scratch,Error=Error>, X:native_exit_signal::Kernel,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            files::captured_bindings(command.captures(),pipes.table()), old(diagnostic).enabled(),
            old(resources).state() is Pending, old(exit).phase() is Ready,
        ensures settled(&pipes, command, scratch, name, callback, final(resources).state(),old(exit),final(exit),r),
            final(diagnostic).attempts() == match r.2@.1.diagnostic {
                Some(attempt) => old(diagnostic).attempts().push(attempt), None => old(diagnostic).attempts(),
            },
    {
        include!(concat!(env!("PUBLIC_PRODUCER"),"/native-run.rs"))
    }

    #[cfg(pinned_response)]
    pub(crate) fn native_run_then<K,S,P,D,G,X,C,const MUSL:bool>(
        pipes:K, signals:&mut Signals<S,MUSL>, process:&mut P, diagnostic:&mut D, arch:Architecture, libc:Libc,
        name:&[u8], resources:&mut G, exit:&mut native_exit_signal::Exit<X>, command:NativeCommand, scratch:Scratch, complete:C,
    ) -> (r:NativeRun<K,Signals<S,MUSL>>)
        where K:ForkTimeline<Child=S>+command_drop::Runtime, S:native_child::Kernel, P:ProcessId, D:LaunchWriter<K>,
            G:Completion<C,Scratch=Scratch,Error=Error>, X:native_exit_signal::Kernel,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
            files::captured_bindings(command.captures(),pipes.table()), old(diagnostic).enabled(),
            old(resources).state() is Pending, old(exit).phase() is Ready,
        ensures settled(&pipes, command, scratch, name, complete, final(resources).state(),old(exit),final(exit),r),
            final(diagnostic).attempts() == match r.2@.1.diagnostic {
                Some(attempt) => old(diagnostic).attempts().push(attempt), None => old(diagnostic).attempts(),
            },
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
        requires old(fs).events().len() == 0, old(runner).run() is None, old(resources).state() is Pending,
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
        requires old(fs).events().len() == 0, old(runner).run() is None, old(resources).state() is Pending,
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
