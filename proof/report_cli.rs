//! The public report projection and its native diagnostic.

use crate::child::WaitStatus;
use crate::completion::{self, ExitIo, ExitPhase, LaunchDiagnostic};
use crate::launch::Report;
use crate::reap::ChildCleanup;
use vstd::prelude::*;

verus! {

    trait Writer<E> {
        spec fn reports(&self) -> Seq<E>;

        // Formatting the original error and attempting its stderr write can
        // produce a partial diagnostic. The CLI discards the write result.
        fn stderr(&mut self, prefix: &[u8], error: &E)
            requires prefix@ == b"wrapper: error launching producer: "@,
            ensures final(self).reports() == old(self).reports().push(*error);
    }

    struct ReportLaunchFailure<W,E> { writer: W, kind: Ghost<E> }

    impl<E,W: Writer<E>> LaunchDiagnostic for ReportLaunchFailure<W,E> {
        type Error = E;

        closed spec fn reports(&self) -> Seq<E> { self.writer.reports() }

        fn report(&mut self, error: &E) {
            include!(concat!(env!("REPORT_CLI"), "/writer.rs"));
        }
    }

    fn into_cli_status<E,I: ExitIo,W: Writer<E>>(report: Report<E>, exit: &mut I,
        diagnostic: &mut ReportLaunchFailure<W,E>) -> (result: Result<i32,E>)
        requires old(exit).phase() is Ready,
        ensures completion::cli_projection(report.result(), old(exit), final(exit),
            old(diagnostic).reports(), final(diagnostic).reports(), result),
    {
        include!(concat!(env!("REPORT_CLI"), "/entry.rs"))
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
