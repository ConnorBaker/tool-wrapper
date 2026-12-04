//! SIGCHLD wakes the waiter. Only waitpid on the owned child establishes exit.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) enum Notice<D> {
    ChildChanged,
    Retry,
    Signal(D),
}

verus! {
    /// Positions in a fair execution. At waitable_at the direct child's
    /// terminal status is available to this parent, including any delay for
    /// other threads in the child's group or a tracer. Exclusive reaping keeps
    /// the status available. Notification can lag waitability. The pending bit
    /// can also come from another child or a stop.
    pub(super) struct Schedule {
        pub now: nat,
        pub waitable_at: nat,
        pub notify_delay: nat,
        pub pending: bool,
    }

    impl Schedule {
        pub(super) open spec fn notify_at(self) -> nat { self.waitable_at + self.notify_delay }

        pub(super) open spec fn to_exit(self) -> nat {
            if self.now < self.waitable_at { (self.waitable_at - self.now) as nat } else { 0 }
        }
    }

    pub(super) open spec fn advances(a: Schedule, b: Schedule) -> bool {
        &&& a.now <= b.now
        &&& a.waitable_at == b.waitable_at
        &&& a.notify_delay == b.notify_delay
    }

    /// SIGCHLD remains blocked with its default disposition. Only the
    /// wrapper's synchronous wait may consume it. Coalescing retains an
    /// existing pending bit.
    pub(super) open spec fn undrained(a: Schedule, b: Schedule) -> bool {
        &&& advances(a, b)
        &&& a.pending || a.now < a.notify_at() <= b.now ==> b.pending
    }

    /// On a fair continuation that gets as far as the child's notification,
    /// a waiter either consumed a signal already or has SIGCHLD available.
    pub(super) open spec fn wake_by_notification(s: Schedule) -> bool {
        forall|later: Schedule| #[trigger] undrained(s, later) && s.notify_at() <= later.now
            ==> later.pending
    }

    /// The kernel can make the child waitable during or after a poll that
    /// observed it live. Check all interleavings up to the next receive.
    pub(super) proof fn poll_to_receive(before: Schedule, after: Schedule, waiting: Schedule)
        requires before.now < before.waitable_at, undrained(before, after), undrained(after, waiting),
        ensures wake_by_notification(waiting),
    {}

    /// Only a successful synchronous receipt of SIGCHLD can clear the bit.
    /// A new notification may become pending before the system call returns.
    pub(super) open spec fn consumed(a: Schedule, b: Schedule) -> bool {
        exists|at: Schedule| #[trigger] undrained(a, at) && at.pending
            && undrained(Schedule { pending: false, ..at }, b)
    }
}
