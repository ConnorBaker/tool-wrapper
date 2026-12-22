//! The public report projection and its native diagnostic.

use crate::child::{Outcome, WaitStatus};
use crate::completion;
use crate::diagnostic::Line;
use crate::diagnostic_exit::WriteResult;
use crate::launch::{CommandResult, Report};
use crate::native_diagnostic::{self as diag, WriteLine};
use crate::native_exit_signal::{self as signal, Boundary, CliResult, Frame, Receipt};
use crate::signals::{self, SignalIo};
use crate::{
    inheritance::{self as files, HookTarget},
    native_child,
    native_delivery::{self as delivery, ProcessId},
    native_fcntl::Target,
    native_pipes::{
        Command, Lease,
        native_parent::{self, ParentRelease, StderrActor},
    },
    native_wait::Error,
};
use vstd::prelude::*;

verus! {

    struct ReportLaunchFailure<W,E> { writer: W, attempt: Ghost<Option<(E,WriteResult)>> }

    impl<E,K:diag::Actor> ReportLaunchFailure<K,E> where K::Stderr:WriteLine<E> {
        closed spec fn reported(&self, before:&Self, error:E) -> bool {
            let text = diag::line_text::<K::Stderr,_>(Line::Producer(error));
            &&& self.attempt@ matches Some((original,reply))
            &&& original == error
            &&& diag::actor_frame(&before.writer,&self.writer)
            &&& diag::actor_message(&before.writer,&self.writer,text,reply)
        }

        fn report(&mut self, error: &E)
            ensures final(self).reported(old(self),*error),
        {
            let stderr = self.writer.stderr_mut();
            let reply = stderr.write_line(Line::Producer(error));
            self.attempt = Ghost(Some((*error,reply)));
        }
    }

    impl<E> Report<E> {
        pub(super) open spec fn cli_error(self,error:E) -> bool {
            ||| self.outcome == CommandResult::SetupFailed(error)
            ||| self.outcome matches CommandResult::SupervisionFailed { error: original, .. } && original == error
            ||| self.outcome == CommandResult::Exited(WaitStatus(0)) && self.restored() == Err(error)
        }
    }

    spec fn projected<E,S:Boundary,K:diag::Actor,const MUSL:bool>(
        report:Report<E>, restored:&Frame<S,MUSL>, live:&Frame<S,MUSL>, exit:Receipt<S>,
        before:&ReportLaunchFailure<K,E>, after:&ReportLaunchFailure<K,E>, result:CliResult<E>,
    ) -> bool where K::Stderr:WriteLine<E> {
        // Invert what the caller observes. The unprojected report, including
        // a possible restoration failure, is the only source of each result.
        match result {
            Err(error) => exit is None && restored == live && before == after && report.cli_error(error),
            Ok(code) if exit is None => code == Some(127) && restored == live
                && (report.outcome matches CommandResult::LaunchFailed(error) && after.reported(before,error)),
            Ok(code) => before == after && (report.outcome matches CommandResult::Exited(status)
                && (status.0 != 0 || report.restored() is Ok)
                && signal::propagated(status,restored,live,exit,code)),
        }
    }

    struct RestoredExit<S:Boundary,const MUSL:bool> {
        signals: Frame<S,MUSL>,
        exit: Ghost<Receipt<S>>,
    }

    // Direct composition of the public calls. The writer belongs to the
    // retired command's caller and the wait word comes from its owned child.
    fn command_status<K,S,P,const MUSL:bool>(
        pipes:K, command:Command, lease:Option<&Lease>, mut io:RestoredExit<S,MUSL>,
        process:&mut P, target:Target,
    ) -> (r:(CliResult<Error>,RestoredExit<S,MUSL>,Ghost<(Report<Error>,ParentRelease<Frame<S,MUSL>,K>,K,ReportLaunchFailure<K,Error>)>))
        where K:StderrActor<Child=S>, K::Stderr:WriteLine<Error>,
            S:native_child::Kernel+Boundary, P:ProcessId<Task=K::Task>,
        requires io.signals.phase() == signals::Phase::Setup(delivery::watched_mask()), io.exit@ is None,
            files::captured_bindings(command.captures(),pipes.table()), crate::native_task::matches_target::<K>(target,MUSL),
        ensures ({
            let (report,release,retired,diagnostic) = r.2@;
            &&& release.returned(&pipes,&command,native_parent::borrowed(lease),&io.signals,report,&retired)
            &&& release.diagnostic is None
            &&& report.outcome matches CommandResult::Exited(status) ==> crate::owned_wait_status(release.stage,&release.restored,report,status)
            &&& projected(report,&release.restored,&r.1.signals,r.1.exit@,
                &ReportLaunchFailure { writer:retired, attempt:Ghost(None) },&diagnostic,r.0)
            &&& r.1.exit@ is Some ==> (report.outcome matches CommandResult::Exited(status)
                && crate::reaped_status(release.stage,&release.restored,report,status))
            &&& r.0 == Ok(None) ==> (report.outcome matches CommandResult::Exited(status)
                && status.cause() is Signal && r.1.signals.signal_actor() is None)
        }),
    {
        let (report,release,retired) = native_parent::run_public(pipes,command,lease,&mut io.signals,process,target);
        assert(!(io.signals.phase() is Supervising)) by { reveal(crate::launch::signal_reported); }
        let mut diagnostic = ReportLaunchFailure { writer:retired, attempt:Ghost(None) };
        let ghost before = diagnostic;
        let write = |output:&mut ReportLaunchFailure<K,Error>, error:&Error|
            ensures final(output).reported(old(output),*error),
        { output.report(error); };
        let directive = completion::directive(report,&mut diagnostic,write);
        let result = signal::apply(directive,&mut io.signals,&mut io.exit);
        proof {
            if let Ok(crate::child::Outcome::LaunchFailed(error)) = report.result() {
                let d = choose|d:&mut ReportLaunchFailure<K,Error>| *d == before && *final(d) == diagnostic
                    && #[trigger] write.ensures((d,&error),());
                assert(diagnostic.reported(&before,error));
            }
            reveal(Report::result);
        }
        (result,io,Ghost((report,release@,retired,diagnostic)))
    }

}
