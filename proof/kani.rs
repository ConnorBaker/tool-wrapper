//! Model-check the wrapper's Unix and file-coordinate boundaries.

#![allow(dead_code, unexpected_cfgs)]

#[macro_use]
#[path = "../src/proof_macros.rs"]
mod proof_macros;
#[path = "../src/bytes.rs"]
mod bytes;
#[path = "../src/process/child.rs"]
mod child;
#[path = "../src/decimal.rs"]
mod decimal;
#[path = "../src/file_bytes.rs"]
mod file_bytes;
#[path = "../src/archive/header.rs"]
mod header;
#[path = "../src/archive/index.rs"]
mod index;
#[path = "../src/invoke.rs"]
mod invoke;
#[path = "../src/archive/layout.rs"]
mod layout;
#[path = "../src/archive/read.rs"]
mod read;

use child::Child;
use std::os::unix::process::ExitStatusExt;

#[kani::proof]
fn physical_member_end_matches_widened_layout() {
    let offset: u64 = kani::any();
    let declared: u64 = kani::any();
    let limit: u64 = kani::any();
    let thin: bool = kani::any();
    let table: bool = kani::any();
    let stored = if thin && !table {
        0
    } else {
        (u128::from(declared) + 1) & !1
    };
    let exact = u128::from(offset) + 60 + stored;
    let next = layout::member_end(offset, header::LENGTH as u64, declared, thin, table, limit);
    assert_eq!(
        next.map(u128::from),
        (exact <= u128::from(limit)).then_some(exact)
    );
}

#[kani::proof]
#[kani::unwind(12)]
fn thin_table_requires_a_whole_entry_at_the_requested_offset() {
    let table = b"ab/\nab/\n".to_vec();
    let at: u64 = kani::any();
    let name = index::table_path(&table, at);
    assert_eq!(name.is_some(), matches!(at, 0 | 4));
    if let Some(name) = name {
        assert_eq!(name, b"ab");
        assert_eq!(name.as_ptr(), table[at as usize..].as_ptr());
    }
    kani::cover!(at == u64::MAX, "maximum offset is outside the name table");
    kani::cover!(at == 4, "second occurrence has its own address");
}

#[kani::proof]
fn classify_linux_wait_status() {
    let raw: i32 = kani::any();
    let [low, high, _, _] = raw.to_le_bytes();
    let number = i32::from(low & 0x7f);
    let native = std::process::ExitStatus::from_raw(raw);
    assert_eq!(child::WaitStatus::from_exit_status(native).0, raw);
    match Child::from_wait(raw) {
        Some(Child::Stopped(signal)) => {
            assert!(low == 0x7f && signal == i32::from(high));
            assert_eq!(native.stopped_signal(), Some(signal));
        }
        Some(Child::Continued) => {
            assert!(raw == 0xffff && native.continued());
        }
        Some(Child::Exited(status)) => {
            let status = status.into_exit_status();
            assert_eq!(status.into_raw(), raw);
            if number == 0 {
                assert_eq!(status.code(), Some(i32::from(high)));
                assert_eq!(status.signal(), None);
                assert_eq!(status.success(), raw == 0);
            } else {
                assert!((1..127).contains(&number));
                assert!(!status.success());
                assert_eq!(status.signal(), Some(number));
                assert_eq!(status.code(), None);
                assert_eq!(status.core_dumped(), low & 0x80 != 0);
            }
        }
        None => {
            assert!(low == 0xff && raw != 0xffff);
            assert!(native.stopped_signal().is_none() && !native.continued());
            assert!(native.code().is_none() && native.signal().is_none());
        }
        Some(Child::Unchanged) => unreachable!(),
    }
}
