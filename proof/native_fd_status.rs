//! Borrowed File::metadata on the live descriptor used for scratch release.

use crate::{
    native_directory::{Physical, has_slot},
    native_directory_stat::{self as legacy, AT_EMPTY_PATH, BlockStat},
    native_fcntl::Target,
    native_fdopendir::State,
    native_metadata::{self, Stat},
    native_path_status::{self as path},
};
use vstd::prelude::*;

verus! {

pub(super) trait Kernel: State + legacy::Kernel + path::Kernel {}
impl<K: State + legacy::Kernel + path::Kernel> Kernel for K {}

pub(super) struct Receipt {
    pub extended: Seq<path::Observation>,
    pub legacy: Option<Seq<legacy::Call>>,
}

pub(super) open spec fn recorded<K:path::History + legacy::Observed>(before:&K,after:&K,r:Receipt)->bool {
    &&& after.status_history() =~= before.status_history()+r.extended
    &&& after.metadata() =~= before.metadata()+match r.legacy {Some(calls)=>calls,None=>Seq::empty()}
}

spec fn fields(info: Result<BlockStat,i32>) -> Result<Stat,i32> {
    match info { Ok(raw) => Ok(raw.stat), Err(e) => Err(e) }
}

spec fn legacy_fields(target:Target,fd:i32,history:Seq<legacy::Call>,result:Result<Stat,i32>) -> bool {
    exists|raw:Result<BlockStat,i32>|
        #[trigger] legacy::observed(target,fd,history,raw) && result==fields(raw)
}

pub(super) closed spec fn observed(
    target: Target, linked: bool, fd: i32, receipt: Receipt, result: Result<Stat,i32>,
) -> bool {
    match receipt.legacy {
        Some(history) => {
            &&& legacy_fields(target,fd,history,result)
            &&& if target is Gnu {
                path::statx_schedule(receipt.extended,target.abi(),linked,fd,Seq::empty(),AT_EMPTY_PATH,None)
            } else {
                receipt.extended.len()==0
            }
        },
        None => target is Gnu &&
            path::statx_schedule(receipt.extended,target.abi(),linked,fd,Seq::empty(),AT_EMPTY_PATH,Some(result)),
    }
}

// The initialized legacy status is the same record used by fdopendir.
// Dropping its allocation hint leaves the exact FileAttr fields.
fn from_stat64(info: Result<BlockStat,i32>) -> (r:Result<Stat,i32>)
    ensures r==fields(info),
{
    match info { Ok(raw) => Ok(raw.stat), Err(e) => Err(e) }
}

pub(super) fn fstat<K:Kernel>(io:&mut K,target:Target,input:i32)
    -> (r:(Result<Stat,i32>,Ghost<Receipt>))
    requires has_slot(old(io).slots(),input),
    ensures path::unchanged(old(io),final(io)),
        old(io).slots()==crate::native_commit::current_slots(old(io)),
        r.0 matches Ok(info) ==> native_metadata::matches(old(io),input,info),
        recorded(old(io),final(io),r.1@),
        observed(target,old(io).linked(),input,r.1@,r.0),
{
    proof { old(io).slots_at_current_cut(); }
    let ghost link=io.linked();
    let ghost mut extended=Seq::empty();
    include!(concat!(env!("NATIVE_PATH_STATUS"), "/rust-file-attr.rs"))
}

} // verus!
