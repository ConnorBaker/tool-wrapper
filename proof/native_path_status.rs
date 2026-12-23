//! Observations of the public Unix metadata interfaces.

use crate::{native_directory::Physical, native_metadata::Stat};
use vstd::prelude::*;

verus! {

pub(super) enum Subject {
    NoFollowPath(Seq<u8>),
    Descriptor(i32),
}

pub(super) struct Observation {
    pub subject: Subject,
    pub report: Result<Stat,i32>,
}

pub(super) trait History:Physical + Sized {
    spec fn status_history(&self)->Seq<Observation>;
}

pub(super) trait Kernel:History {
    // Record the reply already obtained by the caller. This cannot supply
    // an alternative metadata result or perform another filesystem operation.
    fn record_status(&mut self, sample:Ghost<Observation>)
        ensures preserved(old(self),final(self)),
            final(self).status_history()==old(self).status_history().push(sample@);
}

pub(super) open spec fn preserved<K:Physical>(before:&K,after:&K)->bool {
    &&& crate::native_commit::unchanged_history(before,after)
    &&& after.frame()==before.frame()
    &&& after.allocations()==before.allocations()
    &&& after.returning_context()==before.returning_context()
}

}
