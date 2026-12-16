//! The public report projection and its native diagnostic.

use crate::child::{Outcome, WaitStatus};
use crate::completion::{self, LaunchDiagnostic, ReportExit};
use crate::diagnostic_exit::WriteResult;
use crate::entry::LAUNCH_FAILED;
use crate::launch::{CommandResult, Report};
use crate::native_diagnostic::{self as diag, ErrorLine};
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

    impl<E,K:diag::Actor> ReportLaunchFailure<K,E> where K::Stderr:ErrorLine<E> {
        fn stderr(&mut self, prefix:&[u8], error:&E)
            requires old(self).ready(), prefix@ == b"wrapper: error launching producer: "@,
            ensures final(self).reported(old(self),*error),
        {
            let stderr = self.writer.stderr_mut();
            let parts = stderr.line_fragments(None,prefix,error);
            let reply = diag::write_fragments(stderr,parts.as_slice());
            self.attempt = Ghost(Some((*error,reply)));
        }
    }

    impl<E,K:diag::Actor> LaunchDiagnostic for ReportLaunchFailure<K,E> where K::Stderr:ErrorLine<E> {
        type Error = E;

        closed spec fn ready(&self) -> bool {
            self.attempt@ is None
        }

        closed spec fn reported(&self, before:&Self, error:E) -> bool {
            let text = b"wrapper: error launching producer: "@ + K::Stderr::display(error) + b"\n"@;
            &&& self.attempt@ matches Some((original,reply))
            &&& original == error
            &&& diag::actor_frame(&before.writer,&self.writer)
            &&& diag::actor_message(&before.writer,&self.writer,text,reply)
        }

        fn report(&mut self, error: &E) {
            self.stderr(b"wrapper: error launching producer: ", error);
        }
    }

    impl<E> Report<E> {
        pub(super) open spec fn cli_error(self,error:E) -> bool {
            ||| self.outcome == CommandResult::SetupFailed(error)
            ||| self.outcome matches CommandResult::SupervisionFailed { error: original, .. } && original == error
            ||| self.outcome == CommandResult::Exited(WaitStatus(0)) && self.restored() == Err(error)
        }
    }

    spec fn projected<E,S:Boundary,D:LaunchDiagnostic<Error=E>,const MUSL:bool>(
        report:Report<E>, restored:&Frame<S,MUSL>, live:&Frame<S,MUSL>, exit:Receipt<S>,
        before:&D, after:&D, result:CliResult<E>,
    ) -> bool {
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

    impl<S:Boundary,const MUSL:bool> ReportExit for RestoredExit<S,MUSL> {
        type Code = Option<i32>;

        closed spec fn exit_ready(&self) -> bool {
            !(self.signals.phase() is Supervising) && self.exit@ is None
        }

        open spec fn failure_code() -> Option<i32> {
            Some(LAUNCH_FAILED)
        }

        closed spec fn propagated(status:WaitStatus, before:&Self, after:&Self, result:Option<i32>) -> bool {
            signal::propagated(status,&before.signals,&after.signals,after.exit@,result)
        }

        fn launch_failure() -> Option<i32> {
            Some(LAUNCH_FAILED)
        }

        fn finish_status(&mut self, status:WaitStatus) -> Option<i32> {
            signal::propagate_restored(&mut self.signals,&mut self.exit,status)
        }
    }

    // Direct composition of the public calls. The writer belongs to the
    // retired command's caller and the wait word comes from its owned child.
    fn command_status<K,S,P,const MUSL:bool>(
        pipes:K, command:Command, lease:Option<&Lease>, mut io:RestoredExit<S,MUSL>,
        process:&mut P, target:Target,
    ) -> (r:(CliResult<Error>,RestoredExit<S,MUSL>,Ghost<(Report<Error>,ParentRelease<Frame<S,MUSL>,K>,K,ReportLaunchFailure<K,Error>)>))
        where K:StderrActor<Child=S>, K::Stderr:ErrorLine<Error>,
            S:native_child::Kernel+Boundary, P:ProcessId<Task=K::Task>,
        requires io.signals.phase() == signals::Phase::Setup(delivery::watched_mask()), io.exit@ is None,
            files::captured_bindings(command.captures(),pipes.table()), crate::native_task::matches_target::<K>(target,MUSL),
        ensures ({
            let (report,release,retired,diagnostic) = r.2@;
            &&& release.returned(&pipes,&command,native_parent::borrowed(lease),&io.signals,report,&retired)
            &&& release.diagnostic is None
            &&& report.outcome matches CommandResult::Exited(status) ==> crate::owned_wait_status(release.stage,status)
            &&& projected(report,&release.restored,&r.1.signals,r.1.exit@,
                &ReportLaunchFailure { writer:retired, attempt:Ghost(None) },&diagnostic,r.0)
            &&& r.1.exit@ is Some ==> (report.outcome matches CommandResult::Exited(status)
                && crate::reaped_status(release.stage,report,status))
            &&& r.0 == Ok(None) ==> (report.outcome matches CommandResult::Exited(status)
                && status.cause() is Signal && r.1.signals.signal_actor() is None)
        }),
    {
        let (report,release,retired) = native_parent::run_public(pipes,command,lease,&mut io.signals,process,target);
        assert(!(io.signals.phase() is Supervising)) by { reveal(crate::launch::signal_reported); }
        let mut diagnostic = ReportLaunchFailure { writer:retired, attempt:Ghost(None) };
        let result = completion::cli_status(report,&mut io,&mut diagnostic);
        proof {
            reveal(Report::result);
        }
        (result,io,Ghost((report,release@,retired,diagnostic)))
    }

}
