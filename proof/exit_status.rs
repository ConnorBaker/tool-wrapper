//! Check the public exit-status boundary against the five modeled Linux calls.

use std::os::unix::process::ExitStatusExt;

use tool_wrapper::process::{self, completion_kani};

#[kani::proof]
fn supervised_result_at_wrapper_entry() {
    completion_kani::supervised_result_at_wrapper_entry();
}

#[kani::proof]
fn restoration_failure_withholds_completion() {
    completion_kani::restoration_failure_withholds_completion();
}

#[kani::proof]
fn public_exit_requests_signal_and_returns_the_fallback() {
    let raw: i32 = kani::any();
    let status = std::process::ExitStatus::from_raw(raw);
    let signal = status.signal();
    let (code, outcomes) = completion_kani::with_signals(signal, || {
        process::exit_status(process::WaitStatus::from_exit_status(status))
    });
    assert_eq!(
        code,
        signal.map_or_else(|| status.code().unwrap_or(1), |n| 128 + n)
    );
    kani::cover!(
        signal.is_some() && outcomes & 4 != 0,
        "signal admission fails before unblock or raise"
    );
    kani::cover!(
        signal.is_some() && outcomes == 0,
        "all five signal calls succeed and return"
    );
    kani::cover!(
        signal.is_some() && outcomes & 0x1c == 0x18,
        "admitted signal mask application and raise fail"
    );
    kani::cover!(
        signal.is_none() && status.code().is_none(),
        "nonterminal status"
    );
    kani::cover!(status.code().is_some(), "normal exit status");
}

fn main() {}
