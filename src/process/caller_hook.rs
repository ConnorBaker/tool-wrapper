//! Restore the captured caller state inside the registered command callback.
use super::{caller, caller::CallerState, launch};
#[cfg(verus_keep_ghost)]
use crate::{
    native_invocation::{
        self as native, Errno, Linux, controls, exec_frame, fcntl as descriptor_control,
        marks_through, prefix_closed, rejected, restore_calls, restore_effect,
    },
    std_command as unix,
};
use caller::abi;
#[cfg(not(verus_keep_ghost))]
use caller::descriptor_control;
use std::{io, process::Command};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    #[verifier::prophetic]
    pub open spec fn caller_callback(id:int,state:CallerState) -> bool {
        &&& unix::callback_ready(id)
        &&& forall|reply:io::Result<()>| #[trigger] unix::callback_returned(id,reply) ==> returned(state,reply)
    }

    #[verifier::prophetic]
    pub(super) open spec fn installed(command:&Command,state:CallerState) -> bool {
        if caller::restore_needed(state) {
            &&& unix::callbacks(command).len() == 1
            &&& caller_callback(unix::callbacks(command)[0],state)
        } else {
            unix::callbacks(command).len() == 0
        }
    }

    // At callback entry the current task supplies its live state. No
    // particular mask, descriptor occupancy or SIGPIPE handler is required.
    pub(super) trait Dispatch: Linux + Sized + 'static {
        fn at_callback() -> (io:Self)
            ensures crate::public_exec::usable(&io);
    }

    pub(super) open spec fn result(r:io::Result<()>) -> Result<(),i32> {
        match r { Ok(_) => Ok(()), Err(e) => Err(unix::errno(&e)->Some_0) }
    }

    pub closed spec fn returned(state:CallerState,reply:io::Result<()>) -> bool {
        &&& reply matches Err(e) ==> unix::errno(&e) is Some
        &&& exists|target,prior,calls,before,after|
            #[trigger] restore_calls(target,prior,calls,before,after,state,result(reply))
            && restore_effect(before,after,state,result(reply))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CallerState {
    /// Restore absent standard descriptors and an ignored `SIGPIPE` at exec.
    /// Use this for a command that inherits the caller's standard streams.
    /// For each absent standard slot, defer closure until exec. A flag-setting
    /// error other than `EBADF` stops the hook before subsequent effects.
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        if caller::restore_needed(self) {
            &&& unix::registered(old(command),final(command),unix::callbacks(final(command)).last())
            &&& caller_callback(unix::callbacks(final(command)).last(),self)
        } else { *final(command) == *old(command) },
    ))]
    pub fn restore<#[cfg(verus_keep_ghost)] D: Dispatch>(
        self,
        command: &mut Command,
        #[cfg(verus_keep_ghost)] dispatch: Ghost<D>,
    ) {
        if let Some(hook) = self.restore_hook(
            #[cfg(verus_keep_ghost)]
            dispatch,
        ) {
            // SAFETY: fcntl and signal are async-signal-safe.
            unsafe { launch::register_hook(command, hook) };
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
        selected.is_some() == caller::restore_needed(self),
        selected matches Some(hook) ==> {
            &&& hook.requires(())
            &&& forall|reply:io::Result<()>| #[trigger] hook.ensures((),reply) ==> returned(self,reply)
        },
    ))]
    fn restore_hook<#[cfg(verus_keep_ghost)] D: Dispatch>(
        self,
        #[cfg(verus_keep_ghost)] _: Ghost<D>,
    ) -> Option<impl FnMut() -> io::Result<()>> {
        if caller::needs_restore(self) {
            Some(verus_exec_expr! {
                move || -> (reply:io::Result<()>) ensures (returned(self,reply)),
                {
                    #[cfg(verus_keep_ghost)]
                    let mut io = D::at_callback();
                    proof_decl! { let ghost start = io; }
                    let reply = with_actor!((&mut io), restore(self));
                    proof! {
                        assert(restore_calls(D::fcntl_target(),controls(&start),controls(&io),start.image(),io.image(),self,result(reply)));
                    }
                    reply
                }
            })
        } else {
            None
        }
    }

    /// Exercise the same closure that a command registers with pre_exec.
    #[cfg(kani)]
    #[doc(hidden)]
    pub fn check_restore_hook(self) -> Option<io::Result<()>> {
        self.restore_hook().map(|mut hook| hook())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    fn last_error<K:Linux>(kernel:&mut K) -> (error:io::Error)
        requires old(kernel).errno_state() is Pending,
        ensures unix::errno(&error) matches Some(e) && old(kernel).errno_state() == Errno::Pending(e)
            && final(kernel).errno_state() == Errno::Read(e),
            final(kernel).image()==old(kernel).image(), controls(final(kernel))==controls(old(kernel)),
            final(kernel).installed()==old(kernel).installed(), exec_frame(final(kernel))==exec_frame(old(kernel)),
    {
        io::Error::from_raw_os_error(native::last_error(kernel))
    }
}

#[cfg(not(verus_keep_ghost))]
fn last_error() -> io::Error {
    io::Error::last_os_error()
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !(old(kernel).errno_state() is Pending), old(kernel).image().1 != abi::SIG_ERR,
    ensures native::pipe_effect(old(kernel),final(kernel),abi::SIG_IGN,result(r)),
        r matches Err(e) ==> unix::errno(&e) is Some,
        final(kernel).marks() == old(kernel).marks(), final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).image().1 != abi::SIG_ERR,
))]
pub(super) fn ignore_sigpipe<#[cfg(verus_keep_ghost)] K: Linux>(
    #[cfg(verus_keep_ghost)] kernel: &mut K,
) -> io::Result<()> {
    #[cfg(verus_keep_ghost)]
    let previous = kernel.signal(abi::SIGPIPE, abi::SIG_IGN);
    #[cfg(not(verus_keep_ghost))]
    // SAFETY: SIGPIPE is a valid catchable signal and SIG_IGN a valid action.
    let previous = unsafe { libc::signal(abi::SIGPIPE, abi::SIG_IGN) };
    if previous == abi::SIG_ERR {
        return Err(with_actor!(kernel, last_error()));
    }
    Ok(())
}

// Keep the standard slots until exec in case std needs one for a launch error.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires crate::public_exec::usable(old(kernel)),
    ensures crate::public_exec::usable(final(kernel)), exec_frame(final(kernel)) == exec_frame(old(kernel)),
        r matches Err(e) ==> unix::errno(&e) matches Some(n) && final(kernel).errno_state() == Errno::Read(n),
        restore_effect(old(kernel).image(),final(kernel).image(),state,result(r)),
        restore_calls(K::fcntl_target(),controls(old(kernel)),controls(final(kernel)),
            old(kernel).image(),final(kernel).image(),state,result(r)),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn restore<#[cfg(verus_keep_ghost)] K: Linux>(
    #[cfg(verus_keep_ghost)] kernel: &mut K,
    state: CallerState,
) -> io::Result<()> {
    proof_decl! {
        let ghost before = kernel.image();
        let ghost prior = controls(kernel);
        let ghost target = K::fcntl_target();
    }
    proof! { assert(before.0 =~= prefix_closed(before.0,state,0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant crate::public_exec::usable(kernel), exec_frame(kernel)==exec_frame(old(kernel)),
            kernel.image() == (prefix_closed(before.0,state,fd),before.1),
            kernel.pipe_calls()==prior.0, kernel.marks()==marks_through(target,prior,before.0,state,fd as int),
            prior.1.is_prefix_of(kernel.marks()),
            rejected(kernel.marks().skip(prior.1.len() as int)) is None,
    ))]
    for fd in 0u32..3 {
        proof! { reveal_with_fuel(marks_through,2); }
        if state.closed_stdio[fd as usize] {
            let raw = with_actor!(
                kernel,
                descriptor_control(fd as i32, abi::F_SETFD, abi::FD_CLOEXEC)
            );
            if raw != 0 {
                let error = with_actor!(kernel, last_error());
                if !caller::closed_slot(error.raw_os_error()) {
                    proof! {
                        assert(kernel.image().0 =~= prefix_closed(before.0,state,fd));
                        assert(kernel.marks().skip(prior.1.len() as int).last() == kernel.marks().last());
                    }
                    return Err(error);
                }
            }
            proof! { assert(kernel.marks().skip(prior.1.len() as int).last() == kernel.marks().last()); }
        }
        proof! { assert(kernel.image().0 =~= prefix_closed(before.0,state,(fd+1) as u32)); }
    }
    if state.sigpipe_ignored {
        return with_actor!(kernel, ignore_sigpipe());
    }
    Ok(())
}
