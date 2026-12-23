//! Check the ELF constructor's native body, its saved byte and the selected pre-exec closure.

use tool_wrapper::process::{caller_state, save_invocation};

unsafe extern "C" {
    fn caller_script(
        queries: *const u16,
        restores: *const u16,
        interrupts: u32,
        flags: u32,
        handler: u32,
    ) -> usize;
    fn caller_effects() -> u32;
    fn caller_descriptor_control(fd: i32, command: i32, flags: i32) -> i32;
}

fn descriptor_control(fd: i32, command: i32, flags: i32) -> i32 {
    // SAFETY: The linked model checks these scalar operands before using them.
    unsafe { caller_descriptor_control(fd, command, flags) }
}

#[kani::proof]
#[kani::unwind(9)]
#[kani::stub(tool_wrapper::process::descriptor_control, descriptor_control)]
fn native_caller_capture_and_restore() {
    // Each probe can be interrupted once before its final answer. The Verus
    // driver covers arbitrarily many finite consecutive interruptions.
    let queries: [u16; 4] = kani::any();
    let restores: [u16; 4] = kani::any();
    for error in queries {
        kani::assume(error <= 4095 && i32::from(error) != libc::EINTR);
    }
    for error in restores {
        kani::assume(error <= 4095);
    }
    let interrupts = u32::from(kani::any::<u8>() & 15);
    let handler = u32::from(kani::any::<u8>() & 3);
    // SAFETY: The model reads the four query and restoration errors during this harness.
    let size = unsafe {
        caller_script(
            queries.as_ptr(),
            restores.as_ptr(),
            interrupts,
            kani::any(),
            handler,
        )
    };
    assert_eq!(size, size_of::<libc::sigaction>());
    save_invocation();
    let state = caller_state();
    let slots = [queries[0] != 0, queries[1] != 0, queries[2] != 0];
    let ignored = queries[3] == 0 && handler == 1;
    assert_eq!(state.closed_stdio, slots);
    assert_eq!(state.sigpipe_ignored, ignored);

    let mut attempted = 0;
    let mut failure = None;
    for (fd, closed) in slots.into_iter().enumerate() {
        if closed {
            attempted |= 1 << fd;
            let error = i32::from(restores[fd]);
            if error != 0 && error != libc::EBADF {
                failure = Some(error);
                break;
            }
        }
    }
    if ignored && failure.is_none() {
        attempted |= 8;
        failure = (restores[3] != 0).then_some(i32::from(restores[3]));
    }
    let result = state.check_restore_hook();
    assert_eq!(result.is_some(), attempted != 0);
    assert_eq!(
        result.transpose().err().map(|e| e.raw_os_error()),
        failure.map(Some)
    );
    // SAFETY: The linked model returns the actual call mask and checks its final state.
    assert_eq!(unsafe { caller_effects() }, attempted);

    kani::cover!(attempted == 0, "no restore hook required");
    kani::cover!(
        interrupts == 15 && attempted == 15 && failure.is_none(),
        "all probes retry and all four effects succeed"
    );
    kani::cover!(
        slots[0] && restores[0] == libc::EBADF as u16 && attempted == 15,
        "already closed slot permits later restoration"
    );
    kani::cover!(
        attempted == 1 && ignored && failure == Some(libc::EINTR),
        "failed flag update prevents signal restoration"
    );
    kani::cover!(
        attempted == 15 && restores[3] != 0,
        "signal failure follows three confirmed flags"
    );
    kani::cover!(
        queries[3] != 0 && handler == 1 && !ignored,
        "failed handler query clears ignored bit"
    );
}

#[kani::proof]
#[kani::unwind(9)]
fn repeated_capture_replaces_the_installed_byte() {
    assert_eq!(caller_state().closed_stdio, [false; 3]);
    assert!(!caller_state().sigpipe_ignored);

    let initial = kani::any::<bool>();
    let restores = [0; 4];
    for absent in [initial, !initial] {
        let queries = [if absent { libc::EBADF as u16 } else { 0 }, 0, 0, 0];
        // SAFETY: Both lists stay live through save_invocation.
        let size =
            unsafe { caller_script(queries.as_ptr(), restores.as_ptr(), 0, 0, u32::from(absent)) };
        assert_eq!(size, size_of::<libc::sigaction>());
        save_invocation();
        let state = caller_state();
        assert_eq!(state.closed_stdio, [absent, false, false]);
        assert_eq!(state.sigpipe_ignored, absent);
        // SAFETY: The script was installed and the capture has returned.
        assert_eq!(unsafe { caller_effects() }, 0);
    }
}

fn main() {}
