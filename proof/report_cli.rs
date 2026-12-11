//! The public report projection and its native diagnostic.

use crate::completion::{self, ExitIo, ExitPhase, LaunchDiagnostic};
use crate::launch::Report;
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
        ensures completion::cli_projection(report.result(), final(exit).phase(),
            old(diagnostic).reports(), final(diagnostic).reports(), result),
    {
        include!(concat!(env!("REPORT_CLI"), "/entry.rs"))
    }
}
