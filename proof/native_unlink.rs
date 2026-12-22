//! Namespace state carried across returning cleanup operations.
use crate::native_directory::Physical;
use vstd::prelude::*;

verus! {

// A resolved binding contains the native parent identity and final name.
#[verus::trusted]
pub(crate) type Name = (nat,Seq<u8>);
#[verus::trusted]
pub(crate) type Entries = Map<Name,nat>;

pub(crate) struct NamespaceFrame<S> {
    pub entries: Entries,
    pub stable: bool,
    pub scope: S,
}

pub(crate) trait Namespace: Physical<Frame=NamespaceFrame<Self::Scope>> {
    type Scope;
}


}
