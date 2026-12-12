//! Raw opendir observations stored alongside the canonical directory namespace.
use crate::{
    file_identity::FileIdentity,
    native_dirstream::release,
    native_fcntl::{self, Target},
};
use vstd::prelude::*;

verus! {

pub(crate) struct DirectoryOpen {
    pub number:u32,
    pub base:Option<i32>,
    pub flags:u32,
    pub mode:u32,
}

pub(crate) enum DirectoryBuffer { Clamped(usize), Zeroed }

pub(crate) enum DirectoryCall {
    Open(DirectoryOpen,Seq<u8>,i64),
    Flag(native_fcntl::Request,i64),
    Allocate(u32,DirectoryBuffer,Result<(),i32>),
}

pub(crate) struct ListingContext {
    // No-follow metadata for the marker selected at directory admission.
    pub marker:(Seq<u8>,Option<crate::prepare::MarkerFile>),
    pub operations:Seq<DirectoryCall>,
    pub opened:Option<(u32,FileIdentity)>,
    pub stream:Option<(u32,usize,Target)>,
    pub open_path:Seq<u8>,
    pub rollback:Seq<release::Event>,
}

}
