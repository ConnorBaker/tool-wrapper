//! Restore the captured caller state inside the registered command callback.
use super::{caller, caller::CallerState, launch};
#[cfg(verus_keep_ghost)]
use crate::{
    inheritance::{DescriptorTable, set_bit},
    std_command as unix,
};
#[cfg(verus_keep_ghost)]
use caller::RestoreIo as _;
use caller::abi;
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

    pub closed spec fn returned(state:CallerState,reply:io::Result<()>) -> bool {
        exists|initial:Restore,after:Restore| caller::restored(initial.table(),initial.sigpipe(),&after,state,reply)
    }

    #[verus::trusted]
    pub assume_specification[libc::signal](number:i32, action:libc::sighandler_t) -> libc::sighandler_t
        requires number == 13, action == 1;

    #[verus::trusted]
    pub assume_specification[io::Error::last_os_error]() -> (error:io::Error)
        ensures unix::errno(&error) is Some;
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
    pub fn restore(self, command: &mut Command) {
        if let Some(hook) = self.restore_hook() {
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
    fn restore_hook(self) -> Option<impl FnMut() -> io::Result<()>> {
        if caller::needs_restore(self) {
            Some(verus_exec_expr! {
                move || -> (reply:io::Result<()>) ensures (returned(self,reply)),
                {
                    let mut io = Restore::fresh();
                    proof_decl! { let ghost initial = io; }
                    let reply = caller::restore(&mut io,self);
                    proof! { assert(caller::restored(initial.table(),initial.sigpipe(),&io,self,reply)); }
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Restore {
    #[cfg(verus_keep_ghost)]
    view: Ghost<(
        DescriptorTable,
        usize,
        Set<u32>,
        Option<(u32, io::Error)>,
        Option<io::Result<()>>,
    )>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Restore {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        r.confirmed() == Set::<u32>::empty(), r.failed() is None, r.pipe() is None,
    ))]
    fn fresh() -> Self {
        // The logical view is attached to the calling task at dispatch.
        Self {
            #[cfg(verus_keep_ghost)]
            view: verus_exec_expr!(Ghost((arbitrary(), arbitrary(), Set::empty(), None, None))),
        }
    }
}

// Kani replaces this typed boundary because its C linker does not transmit the
// variadic operand. The native trace checks the actual F_SETFD call.
#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires fd < 3, flags == 1, ensures r == 0 || r == -1,))]
pub fn set_descriptor_flags(fd: u32, flags: libc::c_int) -> libc::c_int {
    caller::descriptor_control(fd as libc::c_int, abi::F_SETFD, flags)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl caller::RestoreIo for Restore {
    type Error = io::Error;
    #[cfg(verus_keep_ghost)]
    type Frame = ();
    #[cfg(verus_keep_ghost)]
    verus_trait_impl! {
        closed spec fn frame(&self) -> () { () }
        closed spec fn table(&self) -> DescriptorTable { self.view@.0 }
        closed spec fn sigpipe(&self) -> usize { self.view@.1 }
        closed spec fn confirmed(&self) -> Set<u32> { self.view@.2 }
        closed spec fn failed(&self) -> Option<(u32,io::Error)> { self.view@.3 }
        closed spec fn pipe(&self) -> Option<io::Result<()>> { self.view@.4 }
        closed spec fn ignored_pipe() -> usize { abi::SIG_IGN }
    }

    fn close_on_exec(&mut self, fd: u32) -> io::Result<()> {
        // Keep its binding until exec in case std uses it to report a launch error.
        let raw = set_descriptor_flags(fd, abi::FD_CLOEXEC);
        let result = if raw == 0 {
            Ok(())
        } else {
            // EBADF already satisfies the requested exec state.
            let error = io::Error::last_os_error();
            proof_decl! { let ghost observed = error; }
            let result = if caller::closed_slot(error.raw_os_error()) {
                Ok(())
            } else {
                Err(error)
            };
            proof! {
                assert(result == if unix::errno(&observed) == Some(abi::EBADF) {
                    Ok(())
                } else { Err(observed) });
            }
            result
        };
        proof! {
            assert(raw == 0 ==> result is Ok);
            let (confirmed,failed) = match &result {
                Ok(()) => (self.confirmed().insert(fd),None),
                Err(e) => (self.confirmed(),Some((fd,*e))),
            };
            self.view = Ghost((set_bit(self.table(),fd,true,result),self.sigpipe(),confirmed,failed,None));
        }
        result
    }

    fn ignore_pipe(&mut self) -> io::Result<()> {
        let result = ignore_sigpipe();
        proof! {
            self.view = Ghost((self.table(),if result is Ok {abi::SIG_IGN} else {self.sigpipe()},self.confirmed(),None,Some(result)));
        }
        result
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn ignore_sigpipe() -> io::Result<()> {
    // SAFETY: SIGPIPE is a valid catchable signal and SIG_IGN a valid action.
    let previous = unsafe { libc::signal(abi::SIGPIPE, abi::SIG_IGN) };
    let result = if previous == abi::SIG_ERR {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    };
    proof! { assert(result is Ok <==> previous != abi::SIG_ERR); }
    result
}
