//! Offset-vector allocation boundary for the archive scan.

use crate::native_artifact::Error;
use vstd::prelude::*;

verus! {

pub(crate) type Reservation = (nat,usize,Result<(),Error>);

type Failure = Ghost<std::collections::TryReserveError>;

// The receipt retains the cause carried by io::Error::other.
pub open(crate) spec fn outcome(r:Result<(),Failure>) -> Result<(),Error> {
    match r { Ok(()) => Ok(()), Err(e) => Err(Error::ArchiveReservation(e)) }
}

pub trait Slots {
    spec fn capacity(offsets:&Vec<u64>) -> usize;
    spec fn calls(&self) -> Seq<Reservation>;
    fn try_reserve(&mut self, offsets:&mut Vec<u64>, count:usize) -> (r:Result<(),Failure>)
        ensures final(offsets)@ == old(offsets)@,
            r is Ok ==> old(offsets).len() + count <= Self::capacity(final(offsets)),
            final(self).calls() == old(self).calls().push((old(offsets).len() as nat,count,outcome(r)));
}

pub(crate) fn reservation_error(e:Failure) -> (r:Error)
    ensures r == Error::ArchiveReservation(e),
{ Error::ArchiveReservation(e) }

pub(crate) fn malformed() -> (e:Error) ensures e == Error::Malformed { Error::Malformed }

}
