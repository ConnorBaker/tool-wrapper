//! Model-check the wrapper's Unix, ownership and file-coordinate boundaries.

#![allow(dead_code, unexpected_cfgs)]

#[macro_use]
#[path = "../src/proof_macros.rs"]
mod proof_macros;
#[path = "../src/bytes.rs"]
mod bytes;
#[path = "../src/process/child.rs"]
mod child;
#[path = "../src/process/completion.rs"]
mod completion;
#[path = "../src/decimal.rs"]
mod decimal;
#[path = "../src/process/entry.rs"]
mod entry;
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
#[path = "../src/archive/layout.rs"]
mod layout;
#[path = "../src/files/staged.rs"]
mod staged;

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

const fn header_bytes(tag: u8) -> header::Raw {
    let mut raw = [0; header::LENGTH];
    let mut i = 0;
    while i < raw.len() {
        raw[i] = tag + i as u8;
        i += 1;
    }
    raw
}

#[kani::proof]
#[kani::unwind(5)]
fn sparse_reads_return_the_requested_file_bytes() {
    // Move the same sparse layout anywhere in u64 address space. Distinct
    // bytes expose both selection of the wrong region and shifts within it.
    const FIRST: header::Raw = header_bytes(16);
    const SECOND: header::Raw = header_bytes(96);
    let base: u64 = kani::any();
    kani::assume((8..=u64::MAX - 132).contains(&base));
    let headers = [
        index::Indexed {
            offset: base,
            raw: FIRST,
            visit: true,
        },
        index::Indexed {
            offset: base + 64,
            raw: SECOND,
            visit: true,
        },
    ];
    let table = index::Table {
        start: base + 128,
        bytes: vec![200, 201, 202, 203],
    };
    let magic = [0, 1, 2, 3, 4, 5, 6, 7];
    let size = base + 132;
    let offset: u64 = kani::any();
    let len: u64 = kani::any();
    let end = u128::from(offset) + u128::from(len);
    let expected = end <= u128::from(size)
        && (len == 0
            || end <= 8
            || (offset >= base && end <= u128::from(base) + 60)
            || (offset >= base + 64 && end <= u128::from(base) + 124)
            || offset >= base + 128);
    let observed = index::read_snapshot(size, &magic, &headers, &table, offset, len);
    assert_eq!(observed.is_some(), expected);
    if let Some(bytes) = observed {
        assert_eq!(bytes.len() as u64, len);
        let i: u8 = kani::any();
        if u64::from(i) < len {
            let address = offset + u64::from(i);
            let byte = if address < 8 {
                address as u8
            } else if address < base + 60 {
                16 + (address - base) as u8
            } else if address < base + 124 {
                96 + (address - (base + 64)) as u8
            } else {
                200 + (address - (base + 128)) as u8
            };
            assert_eq!(bytes[usize::from(i)], byte);
        }
    }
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
        Some(Child::Continued) => assert!(raw == 0xffff && native.continued()),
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Event {
    LaunchError(u8),
    CommandDropped,
    ReleaseScratch,
    ScratchDropped,
    Called,
    Discarded,
    CallbackDropped,
    Reset(i32),
    Unblock(i32),
    Raise(i32),
    Report(u8),
}

type Trace<'a> = dyn Fn(Event) + 'a;

struct OnDrop<'a>(&'a Trace<'a>, Event);

impl Drop for OnDrop<'_> {
    fn drop(&mut self) {
        (self.0)(self.1);
    }
}

impl completion::LaunchDiagnostic for OnDrop<'_> {
    type Error = u8;
    fn report(&mut self, error: u8) {
        (self.0)(Event::LaunchError(error));
    }
}

type Callback<'a> = (OnDrop<'a>, Result<(), u8>);

impl<'a> completion::Resources<Callback<'a>> for &Trace<'_> {
    type Scratch = OnDrop<'a>;
    type Error = u8;
    fn release_scratch(&mut self, _scratch: Self::Scratch) {
        self(Event::ReleaseScratch);
    }
    fn discard(&mut self, _callback: Callback<'a>) {
        self(Event::Discarded);
    }
}

impl<'a> completion::Completion<Callback<'a>> for &Trace<'_> {
    fn complete(&mut self, callback: Callback<'a>) -> Result<(), u8> {
        self(Event::Called);
        callback.1
    }
}

impl completion::ExitIo for &Trace<'_> {
    fn reset(&mut self, signal: i32) {
        self(Event::Reset(signal));
    }
    fn unblock(&mut self, signal: i32) {
        self(Event::Unblock(signal));
    }
    fn raise(&mut self, signal: i32) {
        self(Event::Raise(signal));
    }
}

impl<C: FnOnce() -> Result<i32, u8>> entry::Startup<C> for &Trace<'_> {
    type Launch = ();
    type Tool = ();
    type Error = u8;
    fn resolve(&mut self) -> Result<(), u8> {
        Ok(())
    }
    fn prepare(&mut self, (): ()) -> Result<(), u8> {
        Ok(())
    }
    fn invoke(&mut self, callback: C, (): ()) -> Result<i32, u8> {
        callback()
    }
    fn report(&mut self, error: u8) {
        self(Event::Report(error));
    }
}

impl child::WaitError for u8 {
    fn invalid(reason: child::InvalidWait) -> Self {
        match reason {
            child::InvalidWait::WrongChild => 253,
            child::InvalidWait::UnknownStatus => 254,
        }
    }
}

#[kani::proof]
fn supervised_result_at_wrapper_entry() {
    use Event::*;
    use child::Outcome;
    let (raw, pid) = kani::any::<(i32, i32)>();
    // Spawn may fail. A successful nonblocking wait can return a PID or no change.
    let observation = kani::any::<Result<Result<Option<i32>, u8>, u8>>();
    let callback = kani::any::<Result<(), u8>>();
    let status = std::process::ExitStatus::from_raw(raw);
    let outcome = match observation {
        Err(e) => Ok(Outcome::LaunchFailed(e)),
        Ok(wait) => match child::poll(pid, wait.map(|p| p.map(|p| (p, raw)))) {
            Err(e) => Err(e),
            Ok(Child::Exited(s)) => {
                assert_eq!(wait, Ok(Some(pid)));
                assert_eq!(s.0, raw);
                Ok(Outcome::Exited(s))
            }
            Ok(Child::Unchanged) => {
                assert_eq!(wait, Ok(None));
                kani::cover!(true, "no state change");
                return;
            }
            Ok(Child::Stopped(s)) => {
                assert_eq!(wait, Ok(Some(pid)));
                assert_eq!(status.stopped_signal(), Some(s));
                kani::cover!(true, "child stopped");
                return;
            }
            Ok(Child::Continued) => {
                assert_eq!(wait, Ok(Some(pid)));
                assert!(status.continued());
                kani::cover!(true, "child continued");
                return;
            }
        },
    };
    // Length plus the event at an arbitrary position identifies the entire sequence.
    let at: u8 = kani::any();
    let count = Cell::new(0u8);
    let seen = Cell::new(None);
    let trace: &Trace<'_> = &|event| {
        if count.get() == at {
            seen.set(Some(event));
        }
        count.set(count.get() + 1);
    };
    let [mut startup, mut effects, mut exit] = [trace; 3];
    let byte = entry::run(&mut startup, || {
        completion::finish(
            &mut effects,
            &mut exit,
            OnDrop(trace, CommandDropped),
            outcome,
            OnDrop(trace, ScratchDropped),
            (OnDrop(trace, CallbackDropped), callback),
        )
    });
    macro_rules! expect {
        ($code:expr; $($event:expr),+ $(; $case:literal)?) => {{
            $(kani::cover!(true, $case);)?
            assert_eq!(byte, $code);
            let events = [$($event),+];
            assert_eq!(usize::from(count.get()), events.len());
            assert_eq!(seen.get(), events.get(usize::from(at)).copied());
        }};
    }
    let failed_wait = |e| {
        expect!(1; CommandDropped, Discarded, CallbackDropped, ReleaseScratch, ScratchDropped, Report(e));
    };
    match observation {
        Ok(Err(error)) => {
            kani::cover!(true, "wait failure");
            failed_wait(error);
        }
        Err(error) => expect!(127; LaunchError(error), CommandDropped, ReleaseScratch,
            ScratchDropped, Discarded, CallbackDropped; "launch failure"),
        Ok(Ok(None)) => unreachable!(),
        Ok(Ok(Some(other))) if other != pid => {
            kani::cover!(true, "wrong child");
            failed_wait(253);
        }
        _ if status.success() => match callback {
            Ok(()) => expect!(0; CommandDropped, ReleaseScratch, ScratchDropped,
                Called, CallbackDropped; "callback success"),
            Err(e) => expect!(1; CommandDropped, ReleaseScratch, ScratchDropped,
                Called, CallbackDropped, Report(e); "callback error"),
        },
        _ if let Some(s) = status.signal() => expect!((128 + s) as u8;
            CommandDropped, ReleaseScratch, ScratchDropped, Discarded, CallbackDropped,
            Reset(s), Unblock(s), Raise(s); "signal fallback"),
        _ if let Some(code) = status.code() => {
            kani::cover!(code == 0, "nonzero wait word with zero exit code");
            kani::cover!(code != 0, "child failure");
            kani::cover!(code == 127, "child exited 127");
            expect!(code as u8; CommandDropped, ReleaseScratch, ScratchDropped, Discarded, CallbackDropped);
        }
        _ => {
            assert!(status.stopped_signal().is_none() && !status.continued());
            kani::cover!(true, "unknown wait status");
            failed_wait(254);
        }
    }
}

impl staged::OpenFile for u32 {
    fn raw_slot(&self) -> u32 {
        *self
    }
}

#[derive(Default)]
struct Flags {
    // Each index is the CLOEXEC value requested by the production hook.
    failures: [u8; 2],
    calls: [Cell<u32>; 2],
    inherited: Cell<u8>,
}

impl inheritance::DescriptorFlags for &Flags {
    type File = u32;
    type Error = u32;

    fn set(&mut self, slot: &u32, close: bool) -> Result<(), u32> {
        let pass = usize::from(close);
        let calls = &self.calls[pass];
        assert_eq!(*slot, 3 + calls.get());
        calls.set(calls.get() + 1);
        let bit = 1u8 << slot;
        if self.failures[pass] & bit != 0 {
            return Err(*slot);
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
    use std::sync::Arc;
    let files = [Arc::new(3), Arc::new(4)];
    let [first, second] = files.each_ref().map(Arc::downgrade);
    let flags = Flags {
        failures: kani::any(),
        ..Flags::default()
    };
    let [enable_failures, restore_failures] = flags.failures;
    let [enables, restores] = &flags.calls;
    let called = kani::any();
    let mut callback = hook::callback(inheritance::Hook::capture(&files), &flags);
    drop(files);
    assert_eq!((first.strong_count(), second.strong_count()), (1, 1));

    // Bits 3 and 4 track exactly the two descriptors captured by the command.
    let (result, enabled, attempts) = match (called, enable_failures & 0b11000) {
        (false, _) => (Ok(()), 0, 0),
        (true, 0) => (Ok(()), 0b11000, 2),
        (true, 0b10000) => (Err(4), 0b01000, 2),
        (true, _) => (Err(3), 0, 1),
    };
    if called {
        assert_eq!(callback(), result);
        assert_eq!(flags.inherited.get(), enabled);
        kani::cover!(result == Err(3), "failure at first descriptor");
        kani::cover!(result == Err(4), "failure at second descriptor");
    }
    assert_eq!(enables.get(), attempts);
    assert_eq!(restores.get(), 0);
    drop(callback);
    assert_eq!(restores.get(), if called { 2 } else { 0 });
    assert_eq!(flags.inherited.get(), enabled & restore_failures);
    assert!(first.upgrade().is_none() && second.upgrade().is_none());
    kani::cover!(!called, "uncalled hook dropped");
    kani::cover!(
        called && enabled == 24 && flags.inherited.get() == 8,
        "second restore succeeds after first fails"
    );
}
