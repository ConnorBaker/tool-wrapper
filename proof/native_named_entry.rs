//! The first no-follow pathname observation of pinned Rust removal.

use crate::{
    native_dirstream::DirectoryScope,
    native_fcntl::Target,
    native_metadata::Stat,
    native_path_status::{self as status, Kernel},
    native_unlink::Namespace,
    scratch_lease::CoordinateScope,
};
use vstd::prelude::*;

verus! {

pub(super) open spec fn received<K:Kernel>(
    before:&K,after:&K,target:Target,path:Seq<u8>,result:Result<Stat,i32>,
) -> bool {
    let prefix=before.status_history();
    &&& status::unchanged(before,after)
    &&& prefix.is_prefix_of(after.status_history())
    &&& status::observed(target,path,after.status_history().skip(prefix.len() as int),result)
}

pub(super) open spec fn current_binding<K:Namespace<Scope=CoordinateScope>>(io:&K,path:Seq<u8>,info:Stat)->bool {
    &&& io.frame().scope.root(path) matches Some((spelling,key))
    &&& spelling==path && io.frame().entries.contains_key(key)
    &&& (info.mode & 0o170000 == 0o040000) ==
        io.frame().scope.directories.contains(io.frame().entries[key])
}

pub(super) fn probe<K:Kernel>(io:&mut K,target:Target,p:&[u8]) -> (r:Result<Stat,i32>)
    requires !p@.contains(0u8),
    ensures status::unchanged(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        status::observed(target,p@,final(io).status_history().skip(old(io).status_history().len() as int),r),
{
    status::lstat(io,target,p)
}

}
