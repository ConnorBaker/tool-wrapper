//! Compare the identity fields in Linux file metadata.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type FileIdentity = (u64, u64);

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (left == right),
))]
pub(crate) fn same_identity(left: FileIdentity, right: FileIdentity) -> bool {
    left.0 == right.0 && left.1 == right.1
}
