//! Preserve and decode the Linux wait word observed for the direct child.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) enum Child {
    Unchanged,
    Stopped(i32),
    Continued,
    Exited(WaitStatus),
}

/// The direct child terminated or launch failed before its terminal status could be observed.
#[derive(Debug)]
pub enum Outcome<Error> {
    /// The complete wait status, including signal and core-dump bits.
    Exited(WaitStatus),
    /// Lease setup, spawn, or a child hook failed.
    LaunchFailed(Error),
}

/// The Linux wait word for a direct child, including signal and core-dump bits.
#[derive(Clone, Copy, Debug)]
pub struct WaitStatus(pub i32);

pub(super) enum Termination {
    Code(u8),
    Signal(i32),
    Other,
}

verus! {
    impl WaitStatus {
        pub(super) open spec fn cause(self) -> Termination {
            let number = self.0 as u8 & 127u8;
            if number == 0 { Termination::Code((self.0 >> 8) as u8) }
            else if number == 127 { Termination::Other }
            else { Termination::Signal(number as i32) }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WaitStatus {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.cause(), r matches Termination::Signal(s) ==> 0 < s < 127,
    ))]
    pub(super) fn termination(self) -> Termination {
        let low = self.0 as u8;
        let number = low & 127;
        proof! { assert((low & 127u8) <= 127u8) by(bit_vector); }
        match number {
            0 => Termination::Code((self.0 >> 8) as u8),
            127 => Termination::Other,
            signal => Termination::Signal(i32::from(signal)),
        }
    }
}

verus! {
    pub(super) open spec fn decoded(raw: i32) -> Option<Child> {
        if raw as u8 == 127 { Some(Child::Stopped(((raw >> 8) as u8) as i32)) }
        else if raw == 0xffff { Some(Child::Continued) }
        else if WaitStatus(raw).cause() is Other { None }
        else { Some(Child::Exited(WaitStatus(raw))) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Child {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == decoded(raw),))]
    pub(super) fn from_wait(raw: i32) -> Option<Self> {
        if raw as u8 == 127 {
            return Some(Self::Stopped(i32::from((raw >> 8) as u8)));
        }
        if raw == 0xffff {
            return Some(Self::Continued);
        }
        let status = WaitStatus(raw);
        match status.termination() {
            Termination::Other => None,
            _ => Some(Self::Exited(status)),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl WaitStatus {
    /// View this word through the standard library's Unix exit-status API.
    #[must_use]
    pub fn into_exit_status(self) -> std::process::ExitStatus {
        use std::os::unix::process::ExitStatusExt;
        std::process::ExitStatus::from_raw(self.0)
    }

    /// Preserve the raw wait word from a standard-library child status.
    #[must_use]
    pub fn from_exit_status(status: std::process::ExitStatus) -> Self {
        use std::os::unix::process::ExitStatusExt;
        Self(status.into_raw())
    }
}

#[derive(Clone, Copy)]
pub(super) enum InvalidWait {
    WrongChild,
    UnknownStatus,
}

proof_trait! {
    trait WaitError: Sized {
        spec {
            spec fn fault(reason: InvalidWait) -> Self;
            spec fn os(errno: i32) -> Self;
        }
        fn invalid(reason: InvalidWait) -> (r: Self) { ensures r == Self::fault(reason), }
    }
}

verus! {
    pub(super) open spec fn interpreted<E: WaitError>(expected: i32, observed: Result<Option<(i32,i32)>,E>) -> Result<Child,E> {
        match observed {
            Err(error) => Err(error),
            Ok(None) => Ok(Child::Unchanged),
            Ok(Some((actual, raw))) => if actual != expected { Err(E::fault(InvalidWait::WrongChild)) }
                else { match decoded(raw) { Some(state) => Ok(state), None => Err(E::fault(InvalidWait::UnknownStatus)) } },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == interpreted(expected, observed),
        r matches Ok(Child::Exited(s)) ==> observed == Ok(Some((expected,s.0))) && decoded(s.0) == Some(Child::Exited(s)),
))]
pub(super) fn poll<E: WaitError>(
    expected: i32,
    observed: Result<Option<(i32, i32)>, E>,
) -> Result<Child, E> {
    match observed? {
        None => Ok(Child::Unchanged),
        Some((actual, _)) if actual != expected => Err(E::invalid(InvalidWait::WrongChild)),
        Some((_, raw)) => match Child::from_wait(raw) {
            Some(state) => Ok(state),
            None => Err(E::invalid(InvalidWait::UnknownStatus)),
        },
    }
}
