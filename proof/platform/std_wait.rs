//! Actual Rustix wait operands and result projections.

use rustix::{
    io::Errno,
    process::{Pid, WaitOptions, WaitStatus, waitpid},
};
use std::io;
use vstd::prelude::*;

use crate::std_child::number;

#[verus::trusted]
pub(super) type Reply = rustix::io::Result<Option<(Pid, WaitStatus)>>;

verus! {
#[verus::trusted]
pub(super) const EINTR: i32 = 4;

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExErrno(Errno);

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWaitOptions(WaitOptions);

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWaitStatus(WaitStatus);

#[verus::trusted]
pub uninterp spec fn bits(options: WaitOptions) -> u32;
#[verus::trusted]
pub uninterp spec fn word(status: WaitStatus) -> i32;
#[verus::trusted]
pub uninterp spec fn errno(error: Errno) -> i32;
#[verus::trusted(spec)]
pub open spec fn io_errno(error: &io::Error) -> Option<i32> { crate::std_command::errno(error) }

#[verus::trusted]
pub uninterp spec fn returned_wait(pid: Option<i32>, flags: u32, r: Reply) -> bool;

pub(super) open spec fn reports(reply: Reply, report: io::Result<Option<(i32,i32)>>) -> bool {
    match reply {
        Ok(Some((pid,status))) => report == Ok(Some((number(pid),word(status)))),
        Ok(None) => report == Ok(None),
        Err(error) => report matches Err(io_error) && io_errno(&io_error) == Some(errno(error)),
    }
}

#[verus::trusted]
pub(super) open spec fn decisive<T>(attempts: Seq<rustix::io::Result<T>>, reply: rustix::io::Result<T>) -> bool {
    &&& attempts.len() > 0 && attempts.last() == reply
    &&& reply matches Err(error) ==> errno(error) != EINTR
    &&& forall|i:int| 0 <= i < attempts.len()-1 ==> (
        #[trigger] attempts[i] matches Err(error) && errno(error) == EINTR)
}

pub(super) open spec fn observed(pid: i32, flags: u32, retry: bool,
    attempts: Seq<Reply>, report: io::Result<Option<(i32,i32)>>) -> bool {
    &&& attempts.len() > 0 && reports(attempts.last(), report)
    &&& forall|i:int| 0 <= i < attempts.len() ==> returned_wait(Some(pid), flags, #[trigger] attempts[i])
    &&& if retry { decisive(attempts,attempts.last()) } else { attempts.len() == 1 }
}

pub(super) open spec fn raw_value(reply: Reply) -> Result<Option<(i32,i32)>,i32> {
    match reply {
        Ok(Some((pid,status))) => Ok(Some((number(pid),word(status)))),
        Ok(None) => Ok(None),
        Err(error) => Err(errno(error)),
    }
}

pub(super) open spec fn value(report: io::Result<Option<(i32,i32)>>) -> Result<Option<(i32,i32)>,i32> {
    match report { Ok(r) => Ok(r), Err(error) => Err(io_errno(&error)->Some_0) }
}

#[verus::trusted]
pub assume_specification[WaitOptions::from_bits_retain](flags: u32) -> (r: WaitOptions)
    ensures bits(r) == flags;

#[verus::trusted]
pub assume_specification[WaitStatus::as_raw](status: WaitStatus) -> (r: i32)
    ensures r == word(status);

#[verus::trusted]
pub assume_specification[<io::Error as From<Errno>>::from](error: Errno) -> (r: io::Error)
    ensures io_errno(&r) == Some(errno(error));

#[verus::trusted]
pub assume_specification[waitpid](pid: Option<Pid>, options: WaitOptions) -> (r: Reply)
    ensures returned_wait(match pid { Some(p) => Some(number(p)), None => None },bits(options),r);
}
