//! Assertions for a single synchronous Linux signal receipt.
use super::{
    LinuxSupervision,
    supervision::{SignalKind, Supervision},
    wake::Notice,
    watched_signals,
};

unsafe extern "C" {
    fn receipt_script(
        number: i32,
        code: i32,
        error: i32,
        interrupted: i32,
        kernel_origin: i32,
    ) -> usize;
    fn receipt_calls() -> u32;
    fn receipt_errno_reads() -> u32;
}

/// Check the returning adapter for one selected syscall result.
pub fn check() {
    let number: i32 = kani::any();
    let code: i32 = kani::any();
    let error: i32 = kani::any();
    // Failure returns -1 and a Linux errno. A successful wait consumes a watched signal.
    kani::assume(number != -1 || (1..=4095).contains(&error));
    // SAFETY: The model accepts every input and restricts successful numbers to the watched set.
    let size = unsafe { receipt_script(number, code, error, libc::EINTR, libc::SI_KERNEL) };
    assert_eq!(size, size_of::<libc::siginfo_t>());
    let result = LinuxSupervision {
        watched: watched_signals(),
        unrestored_stop: None,
    }
    .receive();
    // SAFETY: Both getters return counters owned by the linked single-receipt model.
    assert_eq!(
        unsafe { (receipt_calls(), receipt_errno_reads()) },
        (1, u32::from(number == -1))
    );
    match result {
        Err(err) => {
            assert!(number == -1 && error != libc::EINTR);
            assert_eq!(err.raw_os_error(), Some(error));
            kani::cover!(true, "non-EINTR errno preserved");
        }
        Ok(Notice::Retry) => {
            assert!(number == -1 && error == libc::EINTR);
            kani::cover!(true, "EINTR ignores stale siginfo");
        }
        Ok(Notice::ChildChanged) => {
            assert_eq!(number, libc::SIGCHLD);
            kani::cover!(true, "child change wakes the waiter");
        }
        Ok(Notice::Signal(delivery)) => {
            assert_eq!(delivery.signal.as_raw(), number);
            assert_eq!(delivery.from_kernel, code == libc::SI_KERNEL);
            match delivery.kind {
                SignalKind::Stop(sig) => {
                    assert_eq!(sig, number);
                    assert!(matches!(
                        number,
                        libc::SIGTSTP | libc::SIGTTIN | libc::SIGTTOU
                    ));
                }
                SignalKind::InterruptOrQuit => {
                    assert!(matches!(number, libc::SIGINT | libc::SIGQUIT))
                }
                SignalKind::Continue => assert_eq!(number, libc::SIGCONT),
                SignalKind::Other => assert!(matches!(
                    number,
                    libc::SIGHUP | libc::SIGUSR1 | libc::SIGUSR2 | libc::SIGTERM
                )),
            }
            kani::cover!(
                number == libc::SIGTSTP && delivery.from_kernel,
                "SI_KERNEL job-control stop"
            );
            kani::cover!(
                number == libc::SIGINT && !delivery.from_kernel,
                "non-SI_KERNEL interrupt"
            );
            kani::cover!(number == libc::SIGCONT, "continue delivery");
            kani::cover!(number == libc::SIGTERM, "ordinary signal delivery");
        }
    }
}
