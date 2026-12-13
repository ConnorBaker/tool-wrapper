//! File fields returned by one native metadata observation.

use crate::file_identity::FileIdentity;
use crate::native_commit::{Call, Observations, Reply, current_slots};
use crate::native_directory::{Slots, has_slot};
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub(crate) struct Stat {
    pub(crate) dev: u64,
    pub(crate) ino: u64,
    pub(crate) uid: u32,
    pub(crate) mode: u32,
    pub(crate) links: u64,
    // The LP64 signed st_size word as an unsigned length, preserving its bits.
    pub(crate) size: u64,
    pub(crate) modified: (i64, u64),
    pub(crate) changed: (i64, u64),
}

pub(crate) open spec fn marker_stat(info:Stat)->crate::prepare::MarkerFile {
    crate::prepare::MarkerFile{regular:info.mode & 0o170000 == 0o100000,uid:info.uid,links:info.links,size:info.size}
}

pub(crate) open spec fn describes<K:Observations+?Sized>(
    slots:Slots, fd:i32, id:FileIdentity,
) -> bool {
    has_slot(slots,fd) && id == K::inode(slots[fd as u32].descriptor.description)
}

// A successful fstat of a tracked slot samples that open description.
// No identity constraint follows from statting a name or from a failed call.
pub(crate) open spec fn sampled<K:Observations+?Sized>(slots:Slots, receipt:(Call,Reply)) -> bool {
    match receipt {
        (Call::StatFd(_,fd),Reply::Metadata(s)) => has_slot(slots,fd) ==> describes::<K>(slots,fd,(s.dev,s.ino)),
        _ => true,
    }
}

pub(crate) open spec fn matches<K:Observations+?Sized>(io:&K, fd:i32, info:Stat) -> bool {
    let slots = current_slots(io);
    has_slot(slots,fd) ==>
        describes::<K>(slots,fd,(info.dev,info.ino)) &&
        (slots[fd as u32].stable_marker matches Some(file) ==> marker_stat(info)==file && info.links <= u32::MAX)
}

pub(crate) open spec fn regular(meta: &Stat) -> bool {
    meta.mode & 0xf000 == 0x8000
}

pub(crate) fn file_identity(info: &Stat) -> (id: FileIdentity)
    ensures id == (info.dev,info.ino),
{
    include!(concat!(env!("RUST_SCRATCH"),"/identity.rs"))
}

} // verus!
