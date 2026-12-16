//! Check the returning native stop path over one Linux ABI call sequence.
use super::linux::suspend_linux;
use super::signals::UnrestoredStop;

unsafe extern "C" {
    fn stop_script(
        errors: *const u16,
        set_size: usize,
        witness: usize,
        handlers: u8,
        signal: i32,
        process_id: i32,
        thread_id: i32,
    ) -> usize;
    fn setup_calls() -> u32;
}

/// Exercise the same suspension and report code as the supervisor.
pub fn check() {
    let signal: i32 = kani::any();
    kani::assume(matches!(
        signal,
        libc::SIGTSTP | libc::SIGTTIN | libc::SIGTTOU
    ));
    let errors: [u16; 7] = kani::any();
    let [install, send, unblock, reblock, restore, pid, tid] = errors;
    kani::assume(
        install <= 4095
            && send <= 4095
            && unblock <= 4095
            && reblock <= 4095
            && restore <= 4095
            && pid <= 4095
            && tid <= 4095,
    );
    let raise = if pid != 0 {
        pid
    } else if tid != 0 {
        tid
    } else {
        send
    };
    let send_calls = if pid != 0 {
        1
    } else if tid != 0 {
        2
    } else {
        3
    };
    let witness: usize = kani::any();
    kani::assume(witness < size_of::<libc::sigset_t>());
    let process_id: i32 = kani::any();
    let thread_id: i32 = kani::any();
    kani::assume(process_id > 0 && thread_id > 0);
    // SAFETY: The linked script uses its seven outcomes and one valid byte
    // position only within this proof.
    let size = unsafe {
        stop_script(
            errors.as_ptr(),
            size_of::<libc::sigset_t>(),
            witness,
            kani::any(),
            signal,
            process_id,
            thread_id,
        )
    };
    assert_eq!(size, size_of::<libc::sigaction>());
    let prior: Option<(i32, u16)> = kani::any();
    kani::assume(prior.is_none_or(|(number, error)| {
        matches!(number, libc::SIGTSTP | libc::SIGTTIN | libc::SIGTTOU)
            && (1..=4095).contains(&error)
    }));
    let mut unrestored = prior.map(|(signal, error)| UnrestoredStop {
        signal,
        error: std::io::Error::from_raw_os_error(i32::from(error)),
    });
    let result = suspend_linux(signal, &mut unrestored);
    let primary = [
        install,
        if raise == 0 { unblock } else { raise },
        reblock,
        restore,
    ]
    .into_iter()
    .find(|&error| error != 0)
    .map(i32::from);
    assert_eq!(result.err().map(|e| e.raw_os_error().unwrap()), primary);
    // SAFETY: The getter checks pending errno and returns the model's count.
    let calls = unsafe { setup_calls() };
    assert_eq!(
        calls,
        if install != 0 {
            4
        } else {
            6 + send_calls + u32::from(raise == 0)
        }
    );
    assert_eq!(
        unrestored.map(|failure| (failure.signal, failure.error.raw_os_error().unwrap())),
        if install == 0 && restore != 0 {
            Some((signal, i32::from(restore)))
        } else {
            prior.map(|(number, error)| (number, i32::from(error)))
        }
    );

    kani::cover!(
        install == 0 && raise == 0 && unblock == 0 && reblock == 0 && restore == 0,
        "complete a returning stop"
    );
    kani::cover!(install != 0, "failed stop install avoids further calls");
    kani::cover!(
        install == 0 && raise != 0 && unblock != 0 && raise != unblock,
        "failed raise skips unblock"
    );
    kani::cover!(
        install == 0 && raise == 0 && unblock != 0,
        "failed unblock still restores"
    );
    kani::cover!(
        install == 0
            && raise == 0
            && unblock == 0
            && reblock != 0
            && restore != 0
            && reblock != restore,
        "reblock error retains distinct failed disposition"
    );
    kani::cover!(
        install == 0 && raise == 0 && unblock == 0 && reblock == 0 && restore != 0,
        "disposition error without an earlier error"
    );
}
