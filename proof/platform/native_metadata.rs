//! File fields returned by one native metadata observation.

use crate::file_identity::{Entry, FileIdentity, Version, inode};
use crate::inheritance::DescriptorTable;
use crate::native_commit::{Call, Reply};
use crate::native_directory::has_slot;
use vstd::prelude::*;

verus! {

#[verus::trusted]
#[derive(Clone, Copy)]
pub struct Stat {
    pub dev: u64,
    pub ino: u64,
    pub uid: u32,
    pub mode: u32,
    pub links: u64,
    // The LP64 signed st_size word as an unsigned length, preserving its bits.
    pub size: u64,
    pub modified: (i64, u64),
    pub changed: (i64, u64),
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
        regular: regular(&info),
        links: info.links,
    }
}

pub(crate) open spec fn describes(
    slots:DescriptorTable, fd:i32, id:FileIdentity,
) -> bool {
    has_slot(slots,fd) && id == inode(slots[fd as u32].description)
}

// A successful fstat of a tracked slot samples that open description.
// No identity constraint follows from statting a name or from a failed call.
pub(crate) open spec fn sampled(slots:DescriptorTable, receipt:(Call,Reply)) -> bool {
    match receipt {
        (Call::StatFd(_,fd),Reply::Metadata(s)) => has_slot(slots,fd) ==> (s.dev,s.ino) == inode(slots[fd as u32].description),
        _ => true,
    }
}

#[verus::trusted(spec)]
pub open spec fn regular(meta: &Stat) -> bool {
    meta.mode & 0xf000 == 0x8000
}

} // verus!
