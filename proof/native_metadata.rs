//! File fields returned by one native metadata observation.

use crate::file_identity::FileIdentity;
use vstd::prelude::*;

verus! {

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

pub(crate) open spec fn regular(meta: &Stat) -> bool {
    meta.mode & 0xf000 == 0x8000
}

pub(crate) fn is_file(metadata: &Stat) -> (r: bool)
    ensures r == regular(metadata),
{
    let mode = metadata.mode;
    include!(concat!(env!("RUST_RESPONSE_OPEN"), "/is_file.rs"))
}

pub(crate) fn file_identity(info: &Stat) -> (id: FileIdentity)
    ensures id == (info.dev,info.ino),
{
    include!(concat!(env!("RUST_SCRATCH"),"/identity.rs"))
}

} // verus!
