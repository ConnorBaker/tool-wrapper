//! File fields returned by one native metadata observation.

use crate::file_identity::{Entry,FileIdentity,Version,inode};
use crate::native_commit::{Call, Observations, Reply, current_slots};
use crate::native_directory::{Slots, has_slot};
use vstd::prelude::*;

verus! {

#[verus::trusted]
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

#[verus::trusted]
pub(crate) open spec fn entry_value(info: Stat) -> Entry {
    Entry {
        version: Version {
            identity: (info.dev,info.ino),
            size: info.size,
            modified: (info.modified.0,info.modified.1 as i64),
            changed: (info.changed.0,info.changed.1 as i64),
        },
        regular: info.mode & 0xf000 == 0x8000,
        links: info.links,
    }
}

pub(crate) open spec fn marker_stat(info:Stat)->crate::prepare::MarkerFile {
    crate::prepare::MarkerFile{regular:info.mode & 0o170000 == 0o100000,uid:info.uid,links:info.links,size:info.size}
}

pub(crate) open spec fn describes(
    slots:Slots, fd:i32, id:FileIdentity,
) -> bool {
    has_slot(slots,fd) && id == inode(slots[fd as u32].descriptor.description)
}

// A successful fstat of a tracked slot samples that open description.
// No identity constraint follows from statting a name or from a failed call.
pub(crate) open spec fn sampled(slots:Slots, receipt:(Call,Reply)) -> bool {
    match receipt {
        (Call::StatFd(_,fd),Reply::Metadata(s)) => has_slot(slots,fd) ==> (s.dev,s.ino) == inode(slots[fd as u32].descriptor.description),
        _ => true,
    }
}

pub(crate) open spec fn matches<K:Observations+?Sized>(io:&K, fd:i32, info:Stat) -> bool {
    let slots = current_slots(io);
    has_slot(slots,fd) ==>
        describes(slots,fd,(info.dev,info.ino)) &&
        (slots[fd as u32].stable_marker matches Some(file) ==> marker_stat(info)==file && info.links <= u32::MAX)
}

pub(crate) open spec fn regular(meta: &Stat) -> bool {
    meta.mode & 0xf000 == 0x8000
}

pub(crate) fn file_identity(info: &Stat) -> (id: FileIdentity)
    ensures id == (info.dev,info.ino),
{
    (info.dev, info.ino)
}

} // verus!
