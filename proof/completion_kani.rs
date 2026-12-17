//! Check the shared producer gate and resource and exit order at wrapper entry.

use super::{
    child::{self, Child, WaitStatus},
    completion, entry,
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

struct ObservedRun(Option<RunReport<u8>>);

impl<'a> producer::Runner for &'a mut ObservedRun {
    type Command = OnDrop<'a>;
    type Error = u8;
    type Scratch = OnDrop<'a>;

    fn supervise(
        &mut self,
        command: Self::Command,
        _scratch: &Self::Scratch,
        diagnose_launch: bool,
    ) -> producer::RunResult<u8> {
        let report = self.0.take().unwrap();
        if let (true, CommandResult::LaunchFailed(error)) = (diagnose_launch, &report.outcome) {
            (command.0)(Event::LaunchError(*error));
        }
        drop(command);
        report
    }
}

type Callback<'a> = (OnDrop<'a>, Result<(), u8>);

impl<'a> completion::Resources<Callback<'a>> for &Trace<'_> {
    type Scratch = OnDrop<'a>;
    type Error = u8;
    type Discarded = ();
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
    type Terminated = completion::Returned;

    fn reset(&mut self, signal: i32) -> Result<(), Self::Terminated> {
        self(Event::Reset(signal));
        Ok(())
    }
    fn unblock(&mut self, signal: i32) -> Result<bool, Self::Terminated> {
        self(Event::Unblock(signal));
        Ok(true)
    }
    fn raise(&mut self, signal: i32) -> Result<(), Self::Terminated> {
        self(Event::Raise(signal));
        Ok(())
    }
}

impl<C: FnOnce() -> Result<i32, u8>> entry::Startup<C> for &Trace<'_> {
    type Launch = ();
    type Tool = ();
    type Error = u8;
    type Complete = i32;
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
        if count.get() == at {
            seen.set(Some(event));
        }
        count.set(count.get() + 1);
    };
    let [mut startup, mut effects, mut exit] = [trace; 3];
    let mut run = ObservedRun(Some(RunReport {
        outcome,
        restoration: SignalRestoration::Attempted {
            disposition: Ok(()),
            mask,
        },
    }));
    let byte = entry::run_status(&mut startup, || {
        let directive = producer::run(
            &mut &mut run,
            &mut effects,
            OnDrop(trace, CommandDropped),
            OnDrop(trace, ScratchDropped),
            (OnDrop(trace, CallbackDropped), callback),
        )?;
        Ok(completion::returning(&mut exit, directive))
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
        Discarded,
        CallbackDropped,
        ReleaseScratch,
        ScratchDropped,
        Report(error),
    ]
}

#[kani::proof]
fn supervised_result_at_wrapper_entry() {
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
    let observed = observe(outcome, Ok(()), callback, at);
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

#[kani::proof]
fn restoration_failure_withholds_completion() {
    let at = kani::any();
    let error = kani::any();
    let observed = observe(CommandResult::Exited(WaitStatus(0)), Err(error), Ok(()), at);
    kani::cover!(true, "restoration failure after exact success");
    assert_return(observed, at, 1, &failure(error));
}
