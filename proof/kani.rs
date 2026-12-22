//! Model-check the wrapper's Unix, ownership and file-coordinate boundaries.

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
#[path = "../src/files/hook.rs"]
mod hook;
#[path = "../src/archive/index.rs"]
mod index;
#[path = "../src/files/inheritance.rs"]
mod inheritance;
#[path = "../src/invoke.rs"]
mod invoke;
#[path = "../src/archive/layout.rs"]
mod layout;
#[path = "../src/archive/read.rs"]
mod read;

use child::Child;
use std::cell::Cell;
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

struct Owner<'a> {
    slot: u32,
    flags: &'a Flags,
    called: bool,
}

impl inheritance::OpenFile for Owner<'_> {
    fn raw_slot(&self) -> u32 {
        self.slot
    }
}

impl Drop for Owner<'_> {
    fn drop(&mut self) {
        assert_eq!(self.flags.calls[1].get(), if self.called { 3 } else { 0 });
        let closed = self.flags.closed.get();
        assert_eq!(self.slot, 3 + closed);
        self.flags.closed.set(closed + 1);
    }
}

#[derive(Default)]
struct Flags {
    // Each index is the CLOEXEC value requested by the production hook.
    failures: [u8; 2],
    calls: [Cell<u32>; 2],
    inherited: Cell<u8>,
    closed: Cell<u32>,
}

impl<'a> inheritance::DescriptorFlags for &'a Flags {
    type File = Owner<'a>;
    type Error = u32;
    type Frame = ();

    fn set(&mut self, owner: &Self::File, close: bool) -> Result<(), u32> {
        let slot = owner.slot;
        let pass = usize::from(close);
        let calls = &self.calls[pass];
        assert_eq!(slot, 3 + calls.get());
        calls.set(calls.get() + 1);
        let bit = 1u8 << slot;
        if self.failures[pass] & bit != 0 {
            return Err(slot);
        }
        let current = self.inherited.get();
        self.inherited
            .set(if close { current & !bit } else { current | bit });
        Ok(())
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn command_closure_retains_and_releases_its_files() {
    let flags = Flags {
        failures: kani::any(),
        ..Flags::default()
    };
    let [enable_failures, restore_failures] = flags.failures;
    let [enables, restores] = &flags.calls;
    let called = kani::any();
    let owner = |slot| Owner {
        slot,
        flags: &flags,
        called,
    };
    let files = vec![owner(3), owner(4), owner(5)];
    let mut callback = hook::callback(inheritance::Hook::capture(files), &flags);

    let (result, enabled, attempts) = match (called, enable_failures & 0b111000) {
        (false, _) => (Ok(()), 0, 0),
        (true, 0) => (Ok(()), 0b111000, 3),
        (true, 0b100000) => (Err(5), 0b011000, 3),
        (true, mask) if mask & 0b001000 == 0 => (Err(4), 0b001000, 2),
        (true, _) => (Err(3), 0, 1),
    };
    if called {
        assert_eq!(callback(), result);
        assert_eq!(flags.inherited.get(), enabled);
        kani::cover!(result == Err(3), "failure at first descriptor");
        kani::cover!(result == Err(4), "failure at second descriptor");
        kani::cover!(result == Err(5), "failure at third descriptor");
    }
    assert_eq!(enables.get(), attempts);
    assert_eq!(restores.get(), 0);
    assert_eq!(flags.closed.get(), 0);
    drop(callback);
    assert_eq!(restores.get(), if called { 3 } else { 0 });
    assert_eq!(flags.closed.get(), 3);
    assert_eq!(flags.inherited.get(), enabled & restore_failures);
    kani::cover!(!called, "uncalled hook dropped");
    kani::cover!(
        called && enabled == 56 && flags.inherited.get() == 8,
        "later restores succeed after the first fails"
    );
    kani::cover!(
        called && result == Err(3) && restores.get() == 3,
        "partial enable still restores every owner"
    );
}
