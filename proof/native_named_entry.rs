//! The first no-follow pathname observation of pinned Rust removal.

use crate::{
    native_dirstream::DirectoryScope,
    native_fcntl::Target,
    native_metadata::Stat,
    native_path_status::{self as status, Kernel},
    scratch_lease::{Branch, admit_named_root, named_admitted, traversal_scope},
};
use vstd::prelude::*;

verus! {

pub(super) open spec fn received<K:Kernel>(
    before:&K,after:&K,target:Target,path:Seq<u8>,result:Result<Stat,i32>,
) -> bool {
    let prefix=before.status_history();
    &&& status::unchanged(before,after)
    &&& prefix.is_prefix_of(after.status_history())
    &&& status::observed(target,before.linked(),path,after.status_history().skip(prefix.len() as int),result)
}

pub(super) open spec fn current_binding<K:Branch>(io:&K,path:Seq<u8>,info:Stat)->bool {
    &&& io.frame().scope.root(path) matches Some((spelling,key))
    &&& spelling==path && io.frame().entries.contains_key(key)
    &&& (info.mode & 0o170000 == 0o040000) ==
        io.frame().scope.directories.contains(io.frame().entries[key])
}

pub(super) trait CurrentRoot: Kernel + Branch {
    // A stable local namespace frame represents this path and its finite
    // traversal layout whenever lookup succeeds. Failed lookup can have no root.
    spec fn represents_root(&self,path:Seq<u8>)->bool;

    proof fn read_root(&self,after:&Self,target:Target,path:Seq<u8>,index:int,info:Stat)
        requires self.represents_root(path), received(self,after,target,path,Ok(info)),
            self.status_history().len()<=index<after.status_history().len(),
            status::successful_named(target,path,after.status_history()[index],info),
        ensures current_binding(after,path,info), traversal_scope(after);
}

pub(super) proof fn admit_current<K:CurrentRoot>(
    before:&K,after:&K,target:Target,path:Seq<u8>,info:Stat,
)
    requires before.represents_root(path), received(before,after,target,path,Ok(info)),
    ensures current_binding(after,path,info), named_admitted(after,path),
{
    let cut=before.status_history().len() as int;
    let visit=after.status_history().skip(cut);
    let i=status::named_source(target,before.linked(),path,visit,info);
    assert(visit[i]==after.status_history()[cut+i]);
    before.read_root(after,target,path,cut+i,info);
    admit_named_root(after,path,after.frame().scope.root(path).unwrap().1);
}

pub(super) fn probe<K:Kernel>(io:&mut K,target:Target,p:&[u8]) -> (r:Result<Stat,i32>)
    requires !p@.contains(0u8),
    ensures status::unchanged(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        status::observed(target,old(io).linked(),p@,final(io).status_history().skip(old(io).status_history().len() as int),r),
{
    include!(concat!(env!("RUST_SCRATCH"),"/remove_root_probe.rs"))
}

}
