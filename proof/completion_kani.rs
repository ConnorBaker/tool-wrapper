//! Check producer admission, resource retirement and exit order at wrapper entry.

use super::{
    child::{self, Child, WaitStatus},
    entry,
    launch::{CommandResult, Report as RunReport},
    producer,
    reap::ChildCleanup,
    signals::SignalRestoration,
};
use std::cell::Cell;
use std::os::unix::process::ExitStatusExt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Event {
    LaunchError(u8),
    CommandDropped,
    ReleaseScratch,
    ScratchDropped,
    Called,
    Discarded,
    CallbackDropped,
    Report(u8),
}

type Trace<'a> = dyn Fn(Event) + 'a;

struct OnDrop<'a>(&'a Trace<'a>, Event);

impl Drop for OnDrop<'_> {
    fn drop(&mut self) {
        (self.0)(self.1);
    }
}

unsafe extern "C" {
    fn exit_script(signal: i32, outcomes: u8, raise_error: i32, witness: usize) -> usize;
    fn exit_calls() -> u32;
}

/// Observe the production signal path through the linked libc model.
pub fn with_signals<T>(signal: Option<i32>, run: impl FnOnce() -> T) -> (T, u8) {
    // Low bits select five independent failures. High bits select the previous disposition.
    let outcomes: u8 = kani::any();
    let witness: usize = kani::any();
    kani::assume(witness < size_of::<libc::sigset_t>());
    let raise_error: i32 = kani::any();
    kani::assume(raise_error != 0);
    // SAFETY: The selected byte lies inside the ABI-sized signal set.
    let set_size = unsafe { exit_script(signal.unwrap_or(0), outcomes, raise_error, witness) };
    assert_eq!(set_size, size_of::<libc::sigset_t>());
    let reply = run();
    // SAFETY: The linked model returns its call count without any arguments.
    assert_eq!(
        unsafe { exit_calls() },
        match signal {
            None => 0,
            Some(_) if outcomes & 4 != 0 => 3,
            Some(_) => 5,
        }
    );
    (reply, outcomes)
}

impl entry::Report<u8> for &Trace<'_> {
    fn report(&mut self, error: u8) {
        self(Event::Report(error));
    }
}

#[kani::proof]
fn startup_selects_one_adapter_or_reports_the_original_error() {
    let prepared = kani::any::<Result<u8, u8>>();
    let reply = kani::any::<Result<i32, u8>>();
    let mut called = None;
    let error = Cell::new(None);
    let mut trace: &Trace<'_> = &|event| assert!(error.replace(Some(event)).is_none());
    let byte = entry::run_status(&mut trace, prepared, |tool| {
        assert!(error.get().is_none());
        called = Some(tool);
        reply
    });
    assert_eq!(called, prepared.ok());
    let expected = prepared.and(reply);
    assert_eq!(error.get(), expected.err().map(Event::Report));
    assert_eq!(byte, expected.unwrap_or(1) as u8);
}

impl child::WaitError for u8 {
    fn invalid(reason: child::InvalidWait) -> Self {
        match reason {
            child::InvalidWait::WrongChild => 253,
            child::InvalidWait::UnknownStatus => 254,
        }
    }
}

fn observe(
    outcome: CommandResult<u8>,
    mask: Result<(), u8>,
    callback: Result<(), u8>,
    at: u8,
) -> (u8, u8, Option<Event>) {
    use Event::*;
    // Length plus the event at an arbitrary position identifies the entire sequence.
    let count = Cell::new(0u8);
    let seen = Cell::new(None);
    let trace: &Trace<'_> = &|event| {
        // SAFETY: The counter only observes the linked model. Every resource
        // and diagnostic event must precede the first libc signal call.
        assert_eq!(unsafe { exit_calls() }, 0);
        if count.get() == at {
            seen.set(Some(event));
        }
        count.set(count.get() + 1);
    };
    let mut startup = trace;
    let report = RunReport {
        outcome,
        restoration: SignalRestoration::Attempted {
            disposition: Ok(()),
            mask,
        },
    };
    let byte = entry::run_status(&mut startup, Ok(()), |()| {
        producer::retire_command(
            (),
            OnDrop(trace, CommandDropped),
            Some(()),
            &report,
            |(), _, (), error| ((), trace(LaunchError(*error))),
            |(), command| drop(command),
        );
        let ((), directive) = producer::finish(
            report,
            OnDrop(trace, ScratchDropped),
            (OnDrop(trace, CallbackDropped), callback),
            |scratch| {
                trace(ReleaseScratch);
                drop(scratch);
            },
            |(), unused| {
                trace(Discarded);
                drop(unused);
            },
            |(), call| {
                trace(Called);
                ((), call.1)
            },
        );
        Ok(super::apply_exit(directive?))
    });
    (byte, count.get(), seen.get())
}

fn assert_return((byte, count, seen): (u8, u8, Option<Event>), at: u8, code: u8, events: &[Event]) {
    assert_eq!(byte, code);
    assert_eq!(usize::from(count), events.len());
    assert_eq!(seen, events.get(usize::from(at)).copied());
}

fn failure(error: u8) -> [Event; 6] {
    use Event::*;
    [
        CommandDropped,
        ReleaseScratch,
        ScratchDropped,
        Discarded,
        CallbackDropped,
        Report(error),
    ]
}

/// Exercise the wait, callback and signal path with the Linux exit model.
pub fn supervised_result_at_wrapper_entry() {
    use Event::*;
    let (raw, pid) = kani::any::<(i32, i32)>();
    // Spawn may fail. A successful nonblocking wait can return a PID or no change.
    let observation = kani::any::<Result<Result<Option<i32>, u8>, u8>>();
    let callback = kani::any::<Result<(), u8>>();
    let status = std::process::ExitStatus::from_raw(raw);
    let outcome = match observation {
        Err(e) => CommandResult::LaunchFailed(e),
        Ok(wait) => match child::poll(pid, wait.map(|p| p.map(|p| (p, raw)))) {
            Err(error) => CommandResult::SupervisionFailed {
                error,
                cleanup: ChildCleanup::OwnershipLost,
                unrestored_stop: None,
            },
            Ok(Child::Exited(s)) => {
                assert_eq!(wait, Ok(Some(pid)));
                assert_eq!(s.0, raw);
                CommandResult::Exited(s)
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
    let at = kani::any();
    let signal = match observation {
        Ok(Ok(Some(returned))) if returned == pid => status.signal(),
        _ => None,
    };
    let (observed, outcomes) = with_signals(signal, || observe(outcome, Ok(()), callback, at));
    kani::cover!(
        signal.is_some() && outcomes & 4 != 0,
        "released before failed admission"
    );
    kani::cover!(
        signal.is_some() && outcomes == 0,
        "released before signal propagation"
    );
    macro_rules! expect {
        ($code:expr; $($event:expr),+ $(; $case:literal)?) => {{
            $(kani::cover!(true, $case);)?
            assert_return(observed, at, $code, &[$($event),+]);
        }};
    }
    let failed_wait = |e| assert_return(observed, at, 1, &failure(e));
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
            CommandDropped, ReleaseScratch, ScratchDropped, Discarded, CallbackDropped; "signal fallback"),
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

/// A failed restoration precludes both callback and propagation after zero.
pub fn restoration_failure_withholds_completion() {
    let at = kani::any();
    let error = kani::any();
    let (observed, _) = with_signals(None, || {
        observe(CommandResult::Exited(WaitStatus(0)), Err(error), Ok(()), at)
    });
    kani::cover!(true, "restoration failure after exact success");
    assert_return(observed, at, 1, &failure(error));
}
