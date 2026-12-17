//! Namespace state carried across returning cleanup operations.
use crate::{native_commit::Call, native_directory::Physical};
use vstd::prelude::*;

verus! {

// A resolved binding contains the native parent identity and final name.
pub(crate) type Name = (nat,Seq<u8>);
pub(crate) type Entries = Map<Name,nat>;

pub(crate) struct UnlinkObservation {
    pub(crate) request:Call,
    pub(crate) raw:i64,
    pub(crate) selection:Option<Name>,
    pub(crate) before:Entries,
    pub(crate) after:Entries,
    pub(crate) stable:bool,
}

pub(crate) struct NamespaceFrame<S> {
    pub entries: Entries,
    pub unlinks: Seq<UnlinkObservation>,
    pub stable: bool,
    pub scope: S,
}

pub(crate) trait Namespace: Physical<Frame=NamespaceFrame<Self::Scope>> {
    type Scope;
}

pub(crate) trait Kernel: Namespace {}

}
