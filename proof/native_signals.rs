//! Refine the returning Linux signal setup and restoration calls.

use crate::signals::{self, MaskChange, Phase, SignalIo};
use vstd::prelude::*;

mod libc {
    include!(concat!(env!("NATIVE_SIGNALS"), "/constants.rs"));
}
use libc::{SIG_BLOCK, SIG_DFL, SIG_IGN, SIG_SETMASK, SIG_UNBLOCK, SIGCHLD};

macro_rules! checked {
    ($kernel:ident, $call:expr) => {{
        let raw = $call;
        check($kernel, raw)
    }};
}

verus! {

// The opaque bytes provide identity. Each libc's membership and projection
// are interpreted on those bytes, independent of padding in a sigaction.
#[derive(Clone, Copy)]
struct Mask { bytes: Ghost<Seq<u8>> }

#[derive(Clone, Copy)]
struct Action {
    sa_sigaction: usize,
    sa_mask: Mask,
    sa_flags: i32,
    sa_restorer: Option<Ghost<nat>>,
}

#[derive(Clone, Copy)]
enum Request { Mask(i32, Mask, bool), Child(i32, Action, bool) }

enum Effect {
    Mask(MaskChange, Option<Mask>),
    Child { pending: Set<i32>, remaining: Set<i32>, previous: Action },
}

struct Call { request: Request, result: Result<Effect, i32> }

spec fn report(call: Call) -> Result<(), i32> {
    match call.result { Ok(_) => Ok(()), Err(errno) => Err(errno) }
}

spec fn raw(call: Call) -> i32 { if call.result is Ok { 0 } else { -1i32 } }

spec fn default_child<K: Linux>(action: Action) -> bool {
    action.sa_sigaction == SIG_DFL && action.sa_flags == 0
        && action.sa_restorer is None && K::members(action.sa_mask) =~= Set::empty()
}

trait Linux {
    spec fn calls(&self) -> Seq<Call>;
    spec fn unread_errno(&self) -> bool;
    // Interpretation of a libc input, excluding any bits the target
    // ABI or Linux drops. A saved mask can only restore this projection.
    spec fn members(mask: Mask) -> Set<i32>;
    spec fn musl() -> bool;

    fn sigemptyset(&mut self, set: &mut Mask)
        ensures Self::members(*final(set)) =~= Set::empty(),
            final(self).calls() == old(self).calls(), final(self).unread_errno() == old(self).unread_errno(),
        no_unwind;

    fn sigprocmask(&mut self, how: i32, set: &Mask, out: &mut Option<Mask>) -> (returned: i32)
        requires how == SIG_BLOCK || how == SIG_UNBLOCK || how == SIG_SETMASK,
        ensures final(self).calls() =~= old(self).calls().push(final(self).calls().last()),
            ({
                let call = final(self).calls().last();
                &&& call.request == Request::Mask(how, *set, (*old(out)) is Some)
                &&& returned == raw(call)
                &&& final(self).unread_errno() == (call.result is Err)
                &&& match call.result {
                    Ok(Effect::Mask(change, saved)) => {
                        &&& saved == *final(out)
                        &&& (saved is Some) == ((*old(out)) is Some)
                        &&& (saved matches Some(mask) ==> Self::members(mask) =~= restorable(change.before, Self::musl()))
                        &&& (how == SIG_BLOCK ==> change.after == change.before.union(Self::members(*set)))
                        &&& (how == SIG_UNBLOCK ==> change.after == change.before.difference(Self::members(*set)))
                        &&& (how == SIG_SETMASK ==> change.after == Self::members(*set))
                    },
                    Err(_) => true,
                    _ => false,
                }
            }),
        no_unwind;

    fn sigaction(&mut self, signal: i32, action: &Action, out: &mut Option<Action>) -> (returned: i32)
        ensures final(self).calls() =~= old(self).calls().push(final(self).calls().last()),
            ({
                let call = final(self).calls().last();
                &&& call.request == Request::Child(signal, *action, (*old(out)) is Some)
                &&& returned == raw(call)
                &&& final(self).unread_errno() == (call.result is Err)
                &&& match call.result {
                    Ok(Effect::Child { pending, remaining, previous }) => {
                        &&& *final(out) == if (*old(out)) is Some { Some(previous) } else { None }
                        &&& signal == SIGCHLD ==> remaining == after_action(*action, pending)
                    },
                    Err(_) => true,
                    _ => false,
                }
            }),
        no_unwind;

    fn read_errno(&mut self) -> (errno: i32)
        requires old(self).unread_errno(),
        ensures final(self).calls() == old(self).calls(), !final(self).unread_errno(),
            old(self).calls().last().result == Err(errno),
        no_unwind;
}

spec fn restorable(blocked: Set<i32>, musl: bool) -> Set<i32> {
    blocked.difference(if musl { set![32i32, 33i32, 34i32] } else { set![32i32, 33i32] })
}

spec fn after_action(action: Action, pending: Set<i32>) -> Set<i32> {
    if action.sa_sigaction == SIG_DFL || action.sa_sigaction == SIG_IGN {
        pending.remove(SIGCHLD)
    } else { pending }
}

// Used only for initialized out storage. None encodes a null out pointer.
fn zeroed() -> Mask { Mask { bytes: Ghost(Seq::new(128, |i| 0u8)) } }

fn zero_action() -> (r: Action)
    ensures r.sa_flags == 0, r.sa_restorer is None,
{
    Action { sa_sigaction: 0, sa_mask: zeroed(), sa_flags: 0, sa_restorer: None }
}

fn saved<T>(slot: Option<T>) -> (r: T)
    requires slot is Some,
    ensures Some(r) == slot,
    no_unwind
{
    match slot { Some(value) => value, None => unreachable!() }
}

mod io {
    use super::*;
    pub(super) type Error = i32;

    // std stores an OS error's number and raw_os_error returns that number.
    pub(super) fn from_raw_os_error(errno: i32) -> (error: Error)
        ensures error == errno,
        no_unwind
    { errno }
}

fn check_errno<K: Linux>(kernel: &mut K, result: i32) -> (r: Result<(), i32>)
    requires result == raw(old(kernel).calls().last()),
        old(kernel).unread_errno() == (result < 0),
    ensures r == report(old(kernel).calls().last()),
        final(kernel).calls() == old(kernel).calls(), !final(kernel).unread_errno(),
    no_unwind
{ include!(concat!(env!("NATIVE_SIGNALS"), "/check_errno.rs")) }

fn check<K: Linux>(kernel: &mut K, result: i32) -> (r: Result<(), io::Error>)
    requires result == raw(old(kernel).calls().last()),
        old(kernel).unread_errno() == (result < 0),
    ensures r == report(old(kernel).calls().last()),
        final(kernel).calls() == old(kernel).calls(), !final(kernel).unread_errno(),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/check.rs")) }

spec fn returned_mask(call: Call) -> Result<Mask, i32> {
    match call.result { Ok(Effect::Mask(_, Some(mask))) => Ok(mask), Err(e) => Err(e), _ => arbitrary() }
}

spec fn returned_action(call: Call) -> Result<Action, i32> {
    match call.result { Ok(Effect::Child { previous, .. }) => Ok(previous), Err(e) => Err(e), _ => arbitrary() }
}

type Stage = Phase<Mask, Action, io::Error>;

// Interpret the observed calls. This is the adapter's only phase state.
spec fn replay<K: Linux>(start: Stage, calls: Seq<Call>) -> Stage
    decreases calls.len()
{
    if calls.len() == 0 { start } else {
        let step = calls.last();
        let prior = replay::<K>(start, calls.drop_last());
        match (prior, step.request) {
            (Phase::Setup(watched), Request::Mask(SIG_BLOCK, input, true)) if watched == input =>
                match returned_mask(step) { Ok(mask) => Phase::Blocked(mask), Err(e) => Phase::BlockFailed(e) },
            (Phase::Blocked(mask), Request::Child(SIGCHLD, action, true)) if default_child::<K>(action) =>
                match returned_action(step) { Ok(child) => Phase::Ready(mask, child), Err(e) => Phase::SetupFailed(mask, e) },
            (Phase::Ready(mask, child), Request::Child(SIGCHLD, input, false)) if child == input =>
                Phase::ChildRestoreAttempted(mask, child, report(step)),
            (Phase::SetupFailed(mask, e), Request::Mask(SIG_SETMASK, input, false)) if mask == input =>
                Phase::RollbackAttempted(mask, e, report(step)),
            (Phase::ChildRestoreAttempted(mask, child, r), Request::Mask(SIG_SETMASK, input, false)) if mask == input =>
                Phase::RestoreAttempted(mask, child, r, report(step)),
            _ => prior,
        }
    }
}

struct LinuxSignalIo<K: Linux> { kernel: K, start: Ghost<Stage> }

impl<K: Linux> SignalIo for LinuxSignalIo<K> {
    type Mask = Mask;
    type Child = Action;
    type Error = io::Error;

    closed spec fn phase(&self) -> Stage { replay::<K>(self.start@, self.kernel.calls()) }
    closed spec fn members(mask: Mask) -> Set<i32> { K::members(mask) }
    closed spec fn mask_change(&self) -> Option<MaskChange> {
        match self.kernel.calls().last().result {
            Ok(Effect::Mask(change, _)) => Some(change),
            _ => None,
        }
    }

    fn block(&mut self, watched: &Mask) -> Result<Mask, io::Error> {
        let ghost prior = self.kernel.calls();
        let r = block(&mut self.kernel, watched);
        proof { assert(self.kernel.calls().drop_last() =~= prior); }
        r
    }

    fn default_child(&mut self) -> Result<Action, io::Error> {
        let ghost prior = self.kernel.calls();
        let r = install(&mut self.kernel);
        proof { assert(self.kernel.calls().drop_last() =~= prior); }
        r
    }

    fn restore_child(&mut self, child: &Action) -> Result<(), io::Error> {
        let ghost prior = self.kernel.calls();
        let r = restore_child(&mut self.kernel, child);
        proof { assert(self.kernel.calls().drop_last() =~= prior); }
        r
    }

    fn restore_mask(&mut self, mask: &Mask) -> Result<(), io::Error> {
        let ghost prior = self.kernel.calls();
        let r = restore_mask(&mut self.kernel, mask);
        proof { assert(self.kernel.calls().drop_last() =~= prior); }
        r
    }
}

fn block<K: Linux>(kernel: &mut K, watched: &Mask) -> (r: Result<Mask, io::Error>)
    ensures !final(kernel).unread_errno(), final(kernel).calls().drop_last() =~= old(kernel).calls(),
        final(kernel).calls().len() == old(kernel).calls().len() + 1,
        ({
            let call = final(kernel).calls().last();
            call.request == Request::Mask(SIG_BLOCK, *watched, true) && r == returned_mask(call)
        }),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/block.rs")) }

fn install<K: Linux>(kernel: &mut K) -> (r: Result<Action, io::Error>)
    ensures !final(kernel).unread_errno(), final(kernel).calls().drop_last() =~= old(kernel).calls(),
        final(kernel).calls().len() == old(kernel).calls().len() + 1,
        ({
            let call = final(kernel).calls().last();
            call.request matches Request::Child(SIGCHLD, input, true) && default_child::<K>(input)
                && r == returned_action(call)
        }),
        ({
            let call = final(kernel).calls().last();
            call.result matches Ok(Effect::Child { pending, remaining, .. }) ==> remaining == pending.remove(SIGCHLD)
        }),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/default_child.rs")) }

fn restore_child<K: Linux>(kernel: &mut K, child: &Action) -> (r: Result<(), io::Error>)
    ensures !final(kernel).unread_errno(), final(kernel).calls().drop_last() =~= old(kernel).calls(),
        final(kernel).calls().len() == old(kernel).calls().len() + 1,
        ({
            let call = final(kernel).calls().last();
            call.request == Request::Child(SIGCHLD, *child, false) && r == report(call)
        }),
        final(kernel).calls().last().result matches Ok(Effect::Child { pending, remaining, .. }) ==>
            remaining == after_action(*child, pending),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/restore_child.rs")) }

fn restore_mask<K: Linux>(kernel: &mut K, mask: &Mask) -> (r: Result<(), io::Error>)
    ensures !final(kernel).unread_errno(), final(kernel).calls().drop_last() =~= old(kernel).calls(),
        final(kernel).calls().len() == old(kernel).calls().len() + 1,
        ({
            let call = final(kernel).calls().last();
            call.request == Request::Mask(SIG_SETMASK, *mask, false) && r == report(call)
        }),
        final(kernel).calls().last().result matches Ok(effect) ==> effect is Mask,
        final(kernel).calls().last().result matches Ok(Effect::Mask(_, saved)) ==> saved is None,
        ({
            final(kernel).calls().last().result matches Ok(Effect::Mask(change, _)) ==> change.after == K::members(*mask)
        }),
{ include!(concat!(env!("NATIVE_SIGNALS"), "/restore_mask.rs")) }

// The same instantiated driver is used at launch and during child/parent
// restoration. A child starts at Ready with the pair copied through fork.
fn round_trip<K: Linux>(kernel: K, watched: &Mask) -> (r: (Result<(), io::Error>, signals::SignalRestoration<io::Error>))
    requires kernel.calls().len() == 0,
{
    let mut io = LinuxSignalIo { kernel, start: Ghost(Phase::Setup(*watched)) };
    match signals::block(&mut io, watched) {
        Err((error, restoration)) => (Err(error), restoration),
        Ok((mask, action)) => (Ok(()), signals::restore(&mut io, &mask, &action)),
    }
}

} // verus!
