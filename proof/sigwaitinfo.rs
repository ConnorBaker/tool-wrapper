//! Assertions for a single synchronous Linux signal receipt.
use super::{
    linux::{receive_signal, watched_signals},
    supervision::JobControl,
    wake::Notice,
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
    let result = receive_signal(&watched_signals());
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
            assert_eq!(delivery.signal, number);
            assert_eq!(delivery.from_kernel, code == libc::SI_KERNEL);
            let previous = kani::any::<Option<i32>>();
            let job = JobControl {
                stopped_by: None,
                requested: previous,
            };
            let stop = matches!(number, libc::SIGTSTP | libc::SIGTTIN | libc::SIGTTOU);
            assert_eq!(
                job.request(delivery.signal).requested,
                if stop {
                    Some(number)
                } else if number == libc::SIGCONT {
                    None
                } else {
                    previous
                }
            );
            assert_eq!(
                delivery.kernel_tty_group_signal(),
                code == libc::SI_KERNEL && (stop || matches!(number, libc::SIGINT | libc::SIGQUIT))
            );
            assert_ne!(number, libc::SIGCHLD);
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
