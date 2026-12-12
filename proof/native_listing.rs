//! Raw opendir observations stored alongside the canonical directory namespace.
use crate::{file_identity::FileIdentity, native_fcntl::Target};
use vstd::prelude::*;

verus! {

pub(crate) enum DirectoryBuffer { Clamped(usize), Zeroed }

pub(crate) struct ListingContext {
    // No-follow metadata for the marker selected at directory admission.
    pub marker:(Seq<u8>,Option<crate::prepare::MarkerFile>),
    pub opened:Option<(u32,FileIdentity)>,
    pub stream:Option<(u32,usize,Target)>,
    pub open_path:Seq<u8>,
}

}
