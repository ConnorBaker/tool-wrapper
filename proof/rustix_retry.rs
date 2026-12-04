//! Check the retry and errno conversion used by the Linux adapters.

use rustix::io::{Errno, retry_on_intr};

#[kani::proof]
#[kani::unwind(6)]
fn rustix_retries_only_eintr_and_preserves_the_first_result() {
    // Zero denotes success. Any of the first three attempts can return any
    // Linux errno. The final success bounds the model when all three interrupt.
    let errors: [u16; 3] = kani::any();
    for error in errors {
        kani::assume(error <= 4095);
    }
    let outcomes = [errors[0], errors[1], errors[2], 0];
    let values: [i32; 4] = kani::any();
    let mut calls = 0;
    let observed = retry_on_intr(|| {
        let i = calls;
        calls += 1;
        if outcomes[i] == 0 {
            Ok(values[i])
        } else {
            Err(Errno::from_raw_os_error(i32::from(outcomes[i])))
        }
    });
    let first = outcomes
        .iter()
        .position(|&code| i32::from(code) != libc::EINTR)
        .unwrap();
    assert_eq!(calls, first + 1);
    let expected = if outcomes[first] == 0 {
        Ok(values[first])
    } else {
        Err(Some(i32::from(outcomes[first])))
    };
    assert_eq!(
        observed.map_err(|err| std::io::Error::from(err).raw_os_error()),
        expected
    );
}
