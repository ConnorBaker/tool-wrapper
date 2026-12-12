//! The public report projection and its native diagnostic.

use crate::child::{Outcome, WaitStatus};
use crate::completion::LaunchDiagnostic;
use crate::diagnostic_exit::WriteResult;
use crate::entry::LAUNCH_FAILED;
use crate::launch::{CommandResult, Report};
use crate::native_diagnostic::{self as diag, ErrorLine};
use crate::native_exit_signal::{self as signal, Boundary, CliResult, Frame, Receipt};
use crate::reap::ChildCleanup;
use crate::signals::{self, SignalIo};
#[cfg(pinned_response)]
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
            include!(concat!(env!("REPORT_CLI"), "/writer.rs"));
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

    fn into_cli_status<E,S:Boundary,K:diag::Actor,const MUSL:bool>(
        report:Report<E>, signals:&mut Frame<S,MUSL>, exit:&mut Ghost<Receipt<S>>,
        diagnostic:&mut ReportLaunchFailure<K,E>,
    ) -> (r:CliResult<E>)
        where K::Stderr:ErrorLine<E>,
        requires !(old(signals).phase() is Supervising), old(exit)@ is None, old(diagnostic).ready(),
        ensures projected(report,old(signals),final(signals),final(exit)@,
                old(diagnostic),final(diagnostic),r),
    {
        include!(concat!(env!("REPORT_CLI"), "/entry.rs"))
    }

    // Direct composition of the public calls. The writer belongs to the
    // retired command's caller and the wait word comes from its owned child.
    #[cfg(pinned_response)]
    fn command_status<K,S,P,const MUSL:bool>(
        pipes:K, command:Command, lease:Option<&Lease>, signals:&mut Frame<S,MUSL>,
        process:&mut P, target:Target, exit:&mut Ghost<Receipt<S>>,
    ) -> (r:(CliResult<Error>,Ghost<(Report<Error>,ParentRelease<Frame<S,MUSL>,K>,K,ReportLaunchFailure<K,Error>)>))
        where K:StderrActor<Child=S>, K::Stderr:ErrorLine<Error>,
            S:native_child::Kernel+Boundary, P:ProcessId<Task=K::Task>,
        requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()), old(exit)@ is None,
            files::captured_bindings(command.captures(),pipes.table()), crate::native_task::matches_target::<K>(target,MUSL),
        ensures ({
            let (report,release,retired,diagnostic) = r.1@;
            &&& release.returned(&pipes,&command,native_parent::borrowed(lease),old(signals),report,&retired)
            &&& release.diagnostic is None
            &&& report.outcome matches CommandResult::Exited(status) ==> crate::owned_wait_status(release.stage,status)
            &&& projected(report,&release.restored,final(signals),final(exit)@,
                &ReportLaunchFailure { writer:retired, attempt:Ghost(None) },&diagnostic,r.0)
            &&& final(exit)@ is Some ==> (report.outcome matches CommandResult::Exited(status)
                && crate::reaped_status(release.stage,report,status))
            &&& r.0 == Ok(None) ==> (report.outcome matches CommandResult::Exited(status)
                && status.cause() is Signal && final(signals).signal_actor() is None)
        }),
    {
        let (report,release,retired) = native_parent::run_public(pipes,command,lease,signals,process,target);
        assert(!(signals.phase() is Supervising)) by { reveal(crate::launch::signal_reported); }
        let mut diagnostic = ReportLaunchFailure { writer:retired, attempt:Ghost(None) };
        let result = into_cli_status(report,signals,exit,&mut diagnostic);
        (result,Ghost((report,release@,retired,diagnostic)))
    }

    // The two newtypes are the checked LP64 std representation. The only
    // observable value is the complete wait word.
    struct UnixStatus(i32);
    struct ExitStatus(UnixStatus);

    impl UnixStatus {
        fn from(a: i32) -> (r: Self)
            ensures r.0 == a,
        { include!(concat!(env!("REPORT_CLI"), "/unix-status-from.rs")) }

        fn into_raw(&self) -> (r: i32)
            ensures r == self.0,
        { include!(concat!(env!("REPORT_CLI"), "/unix-status-into.rs")) }
    }

    impl ExitStatus {
        spec fn word(&self) -> i32 { self.0.0 }

        fn from_inner(s: UnixStatus) -> (r: Self)
            ensures r.word() == s.0,
        { include!(concat!(env!("REPORT_CLI"), "/status-wrap.rs")) }

        fn as_inner(&self) -> (r: &UnixStatus)
            ensures r.0 == self.word(),
        { include!(concat!(env!("REPORT_CLI"), "/status-inner.rs")) }

        fn from_raw(raw: i32) -> (r: Self)
            ensures r.word() == raw,
        { include!(concat!(env!("REPORT_CLI"), "/std-status-from.rs")) }

        fn into_raw(self) -> (r: i32)
            ensures r == self.word(),
        { include!(concat!(env!("REPORT_CLI"), "/std-status-into.rs")) }
    }

    impl WaitStatus {
        fn into_exit_status(self) -> (r: ExitStatus)
            ensures r.word() == self.0,
        { include!(concat!(env!("REPORT_CLI"), "/status-into.rs")) }

        fn from_exit_status(status: ExitStatus) -> (r: Self)
            ensures r.0 == status.word(),
        { include!(concat!(env!("REPORT_CLI"), "/status-from.rs")) }
    }

    enum Detail<'a,E> { Literal, Status(ExitStatus), Error(&'a E) }
    enum Text<E> { Literal, Status(i32), Error(E) }

    impl<'a,E> Detail<'a,E> {
        spec fn input(self) -> Text<E> {
            match self {
                Self::Literal => Text::Literal,
                Self::Status(status) => Text::Status(status.word()),
                Self::Error(error) => Text::Error(*error),
            }
        }
    }

    trait Formatter<E> {
        spec fn attempts(&self) -> Seq<(Seq<u8>,Text<E>,Result<(),()>)>;
        fn emit(&mut self, prefix: &[u8], detail: Detail<'_,E>) -> (r: Result<(),()>)
            ensures final(self).attempts() == old(self).attempts().push((prefix@,detail.input(),r));
    }

    spec fn cleanup<E>(report: &ChildCleanup<E>) -> (Seq<u8>,Text<E>) {
        match report {
            ChildCleanup::Reaped(status) => (b"direct child reaped with "@,Text::Status(status.0)),
            ChildCleanup::OwnershipLost => (b"supervision reported ECHILD before cleanup"@,Text::Literal),
            ChildCleanup::ProbeFailed(error) => (b"failed to probe the direct child: "@,Text::Error(*error)),
            ChildCleanup::KillFailed(error) => (b"failed to terminate the direct child: "@,Text::Error(*error)),
            ChildCleanup::WaitFailed(error) => (b"failed to reap the direct child: "@,Text::Error(*error)),
        }
    }

    impl<E> ChildCleanup<E> {
        fn fmt_for<F: Formatter<E>>(&self, f: &mut F) -> (r: Result<(),()>)
            ensures final(f).attempts() == old(f).attempts().push((cleanup(self).0,cleanup(self).1,r)),
        { include!(concat!(env!("REPORT_CLI"), "/cleanup.rs")) }
    }
}
