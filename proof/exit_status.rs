//! Check the public exit-status boundary against the five modeled Linux calls.

use std::os::unix::process::ExitStatusExt;

unsafe extern "C" {
    fn exit_script(signal: i32, outcomes: u8, raise_error: i32, witness: usize) -> usize;
    fn exit_calls() -> u32;
}

#[kani::proof]
fn public_exit_requests_signal_and_returns_the_fallback() {
    let raw: i32 = kani::any();
    let status = std::process::ExitStatus::from_raw(raw);
    let signal = status.signal();
    // Low bits select five independent failures. High bits select the previous disposition.
    let outcomes: u8 = kani::any();
    let witness: usize = kani::any();
    kani::assume(witness < size_of::<libc::sigset_t>());
    let raise_error: i32 = kani::any();
    kani::assume(raise_error != 0);
    // SAFETY: The selected byte lies inside the ABI-sized signal set.
    let set_size = unsafe { exit_script(signal.unwrap_or(0), outcomes, raise_error, witness) };
    assert_eq!(set_size, size_of::<libc::sigset_t>());
    let code = tool_wrapper::process::exit_status(
        tool_wrapper::process::WaitStatus::from_exit_status(status),
    );
    // SAFETY: The linked model returns its call count without any arguments.
    assert_eq!(
        unsafe { exit_calls() },
        if signal.is_none() {
            0
        } else if outcomes & 4 != 0 {
            3
        } else {
            5
        }
    );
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
