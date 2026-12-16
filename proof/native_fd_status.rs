//! Borrowed File::metadata on the descriptor used by scratch release.

use crate::{
    native_directory::{Physical, has_slot},
    native_fcntl::Target,
    native_metadata::{self, Stat},
    native_path_status::{self as path, Observation, Subject},
};
use vstd::prelude::*;

verus! {

pub(super) trait Kernel: path::Kernel {}
impl<K: path::Kernel> Kernel for K {}

pub(super) type Receipt = Observation;

pub(super) open spec fn recorded<K:path::Kernel>(before:&K,after:&K,r:Receipt)->bool {
    &&& after.status_history()==before.status_history().push(r)
}

pub(super) closed spec fn observed(target:Target,fd:i32,receipt:Receipt,result:Result<Stat,i32>)->bool {
    receipt==Observation{subject:Subject::Descriptor(fd),report:result}
}

pub(super) fn fstat<K:Kernel>(io:&mut K,target:Target,input:i32)
    -> (r:(Result<Stat,i32>,Ghost<Receipt>))
    requires has_slot(old(io).slots(),input),
    ensures path::unchanged(old(io),final(io)),
        old(io).slots()==crate::native_commit::current_slots(old(io)),
        r.0 matches Ok(info) ==> native_metadata::matches(old(io),input,info),
        recorded(old(io),final(io),r.1@),
        observed(target,input,r.1@,r.0),
{
    proof { old(io).slots_at_current_cut(); }
    let report=io.descriptor_status(input);
    (report,Ghost(Observation{subject:Subject::Descriptor(input),report}))
}

}
