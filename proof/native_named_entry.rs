//! The first no-follow pathname observation of pinned Rust removal.

use crate::{
    native_fcntl::Target,
    native_metadata::Stat,
    native_path_status::{self as status, Kernel},
};
use vstd::prelude::*;

verus! {

pub(super) fn probe<K:Kernel>(io:&mut K,target:Target,p:&[u8]) -> (r:Result<Stat,i32>)
    requires !p@.contains(0u8),
    ensures status::unchanged(old(io),final(io)), old(io).history().is_prefix_of(final(io).history()),
        status::observed(target,old(io).linked(),p@,final(io).history().skip(old(io).history().len() as int),r),
{
    include!(concat!(env!("RUST_SCRATCH"),"/remove_root_probe.rs"))
}

}
