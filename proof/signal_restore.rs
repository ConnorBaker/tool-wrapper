//! Run signal setup, rollback and restoration through the Linux ABI.
use std::mem::MaybeUninit;

unsafe extern "C" {
    fn setup_script(
        watched: *mut libc::sigset_t,
        errors: *const u16,
        set_size: usize,
        witness: usize,
        handlers: u8,
    ) -> usize;
    fn setup_calls() -> u32;
}

#[kani::proof]
#[kani::unwind(6)]
fn signal_setup_and_restore_match_linux_abi() {
    let errors: [u16; 4] = kani::any();
    for error in errors {
        kani::assume(error <= 4095);
    }
    let [block, install, action, mask] = errors;
    let witness: usize = kani::any();
    kani::assume(witness < size_of::<libc::sigset_t>());
    let mut watched = MaybeUninit::<libc::sigset_t>::uninit();
    // SAFETY: The C model initializes watched and uses the four errors within this scope.
    let size = unsafe {
        setup_script(
            watched.as_mut_ptr(),
            errors.as_ptr(),
            size_of::<libc::sigset_t>(),
            witness,
            kani::any(),
        )
    };
    assert_eq!(size, size_of::<libc::sigaction>());
    // SAFETY: setup_script initialized the complete object.
    let result = tool_wrapper::process::check_signal_setup_and_restoration(unsafe {
        watched.assume_init_ref()
    });
    // SAFETY: The model returns the number of calls for this scenario.
    let calls = unsafe { setup_calls() };
    assert_eq!(
        calls,
        if block != 0 {
            1
        } else if install != 0 {
            4
        } else {
            5
        }
    );
    let first_error = errors.into_iter().find(|&error| error != 0).map(i32::from);
    assert_eq!(
        result.map_err(|error| error.raw_os_error()),
        first_error.map_or(Ok(()), |error| Err(Some(error)))
    );

    kani::cover!(block != 0, "block failure");
    kani::cover!(
        block == 0 && install != 0 && mask == 0,
        "setup failure with successful rollback"
    );
    kani::cover!(
        block == 0 && install != 0 && mask != 0 && install != mask,
        "setup error beats rollback error"
    );
    if block == 0 && install == 0 {
        kani::cover!(action == 0 && mask == 0, "both restorations succeed");
        kani::cover!(
            action != 0 && mask == 0,
            "mask restored after action failure"
        );
        kani::cover!(action == 0 && mask != 0, "mask restoration error");
        kani::cover!(
            action != 0 && mask != 0 && action != mask,
            "action error beats mask error"
        );
    }
}
fn main() {}
