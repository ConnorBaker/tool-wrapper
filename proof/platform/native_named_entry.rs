//! The first no-follow pathname observation of pinned Rust removal.

use crate::{
    native_dirstream::DirectoryScope,
    native_metadata::Stat,
    native_path_status::{self as status, Kernel},
    native_unlink::Namespace,
    scratch_lease::CoordinateScope,
};
use vstd::prelude::*;

verus! {

pub(super) open spec fn received<K:Kernel>(
    before:&K,after:&K,path:Seq<u8>,result:Result<Stat,i32>,
) -> bool {
    &&& status::preserved(before,after)
    &&& after.status_history()==before.status_history().push(status::Observation{
        subject:status::Subject::NoFollowPath(path),report:result,
    })
}

pub(super) open spec fn current_binding<K:Namespace<Scope=CoordinateScope>>(io:&K,path:Seq<u8>,info:Stat)->bool {
    &&& io.frame().scope.root(path) matches Some((spelling,key))
    &&& spelling==path && io.frame().entries.contains_key(key)
    &&& (info.mode & 0o170000 == 0o040000) ==
        io.frame().scope.directories.contains(io.frame().entries[key])
}

}
