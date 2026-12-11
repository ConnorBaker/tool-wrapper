//! Check the returning native stop path over one Linux ABI call sequence.
use super::suspend_linux;

unsafe extern "C" {
    fn stop_script(
        errors: *const u16,
        set_size: usize,
        witness: usize,
        handlers: u8,
        signal: i32,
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
    let errors: [u16; 5] = kani::any();
    for error in errors {
        kani::assume(error <= 4095);
    }
    let [install, raise, unblock, reblock, restore] = errors;
    let witness: usize = kani::any();
    kani::assume(witness < size_of::<libc::sigset_t>());
    // SAFETY: The linked script uses its five outcomes and one valid byte
    // position only within this proof.
    let size = unsafe {
        stop_script(
            errors.as_ptr(),
            size_of::<libc::sigset_t>(),
            witness,
            kani::any(),
            signal,
        )
    };
    assert_eq!(size, size_of::<libc::sigaction>());
    let mut unrestored = None;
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
            7 + u32::from(raise == 0)
        }
    );
    assert_eq!(
        unrestored.map(|failure| (failure.signal, failure.error.raw_os_error().unwrap())),
        (install == 0 && restore != 0).then_some((signal, i32::from(restore)))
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
