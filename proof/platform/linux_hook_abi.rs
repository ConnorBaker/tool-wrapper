//! Rustix and libc calls made by the supervised Linux child hook.

use rustix::process::{Pid, Signal, getppid, set_parent_process_death_signal};
use std::io;
use vstd::prelude::*;

use crate::{
    std_child::number,
    std_wait::{errno, io_errno},
};

verus! {

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSignal(Signal);

#[verus::trusted]
pub uninterp spec fn signal_number(signal: Signal) -> i32;

#[verus::trusted]
pub assume_specification[Signal::KILL] -> (signal: Signal)
    ensures signal_number(signal) == 9;

// At this call's Linux boundary, success installs the requested setting
// on the child thread and failure reports the original errno.
#[verus::trusted]
pub uninterp spec fn pdeathsig_reply(signal: i32, reply: rustix::io::Result<()>) -> bool;

#[verus::trusted]
pub assume_specification[set_parent_process_death_signal](signal: Option<Signal>)
    -> (reply: rustix::io::Result<()>)
    ensures pdeathsig_reply(match signal { Some(sig) => signal_number(sig), None => 0 },reply);

// The post-fork callback returns errors to std by raw Linux errno.
#[verus::trusted]
pub assume_specification[io::Error::from_raw_os_error](code:i32) -> (e:io::Error)
    ensures io_errno(&e) == Some(code);

pub(super) open spec fn reported(raw: rustix::io::Result<()>, reply: io::Result<()>) -> bool {
    match raw {
        Ok(()) => reply == Ok(()),
        Err(e) => reply matches Err(error) && io_errno(&error) == Some(errno(e)),
    }
}

pub(super) open spec fn kill_reply(reply: io::Result<()>) -> bool {
    exists|raw: rustix::io::Result<()>| pdeathsig_reply(9,raw) && #[trigger] reported(raw,reply)
}

pub(super) open spec fn registered_parent(reply:io::Result<Option<i32>>) -> bool {
    match reply {
        Err(e) => kill_reply(Err(e)) && io_errno(&e) is Some,
        Ok(pid) => kill_reply(Ok(())) && match pid {
            Some(n) => n > 0 && ppid_at_query(n),
            None => ppid_at_query(0),
        },
    }
}

// A namespace-relative sample at the observed query. Its lifetime ends
// at that observation, and zero also permits an invisible parent.
#[verus::trusted]
pub uninterp spec fn ppid_at_query(pid: i32) -> bool;

#[verus::trusted]
pub assume_specification[getppid]() -> (pid: Option<Pid>)
    ensures match pid {
        Some(pid) => number(pid) > 0 && ppid_at_query(number(pid)),
        None => ppid_at_query(0),
    };

#[verus::trusted]
pub assume_specification[libc::_exit](status: libc::c_int) -> !
    requires status == 127,
    ensures false,
    no_unwind;

}
