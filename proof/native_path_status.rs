//! Observations of the public Unix metadata interfaces.

use crate::{
    native_directory::{Physical, has_slot},
    native_fcntl::Target,
    native_metadata::{self, Stat},
    unix_path::prefix,
};
use vstd::prelude::*;

verus! {

pub(super) enum Subject {
    NoFollowPath(Seq<u8>),
    NoFollowEntry(i32,Seq<u8>),
    Descriptor(i32),
}

pub(super) struct Observation {
    pub subject: Subject,
    pub report: Result<Stat,i32>,
}

pub(super) trait History:Physical + Sized {
    spec fn status_history(&self)->Seq<Observation>;
}

pub(super) trait Kernel:History {
    // Path::symlink_metadata samples the final binding without following
    // a symlink in that component. A successful call supplies its status.
    fn path_status(&mut self,path:&[u8])->(r:Result<Stat,i32>)
        requires !path@.contains(0u8),
        ensures frame(old(self),final(self)),
            final(self).status_history()==old(self).status_history().push(
                Observation{subject:Subject::NoFollowPath(path@),report:r});

    // DirEntry::metadata reports the entry without following its symlink.
    // GNU queries relative to the live directory; musl uses its pathname.
    fn entry_status(&mut self,target:Target,handle:usize,root:&[u8],name:&[u8])->(r:Result<Stat,i32>)
        requires !root@.contains(0u8), crate::native_reservation::component(name@),
            !name@.contains(0u8), old(self).allocations().contains_key(handle),
            has_slot(old(self).slots(),old(self).allocations()[handle]),
        ensures frame(old(self),final(self)),
            final(self).status_history()==old(self).status_history().push(Observation{
                subject:entry_subject(target,old(self).allocations()[handle],root@,name@),report:r});

    // File::metadata samples the live descriptor, even when the pathname
    // has changed. The returned record belongs to that open description.
    fn descriptor_status(&mut self,fd:i32)->(r:Result<Stat,i32>)
        requires has_slot(old(self).slots(),fd),
        ensures frame(old(self),final(self)),
            r matches Ok(info) ==> native_metadata::matches(old(self),fd,info),
            final(self).status_history()==old(self).status_history().push(
                Observation{subject:Subject::Descriptor(fd),report:r});
}

pub(super) open spec fn preserved<K:Physical>(before:&K,after:&K)->bool {
    &&& crate::native_commit::unchanged_history(before,after)
    &&& after.frame()==before.frame()
    &&& after.slots()==before.slots()
    &&& after.allocations()==before.allocations()
    &&& after.returning_context()==before.returning_context()
}

pub(super) open spec fn unchanged<K:History>(before:&K,after:&K)->bool {
    preserved(before,after)
}

pub(super) open spec fn frame<K:History>(before:&K,after:&K)->bool {
    unchanged(before,after)
}

pub(super) open spec fn observed(
    target:Target,path:Seq<u8>,visit:Seq<Observation>,r:Result<Stat,i32>,
)->bool {
    visit==seq![Observation{subject:Subject::NoFollowPath(path),report:r}]
}

pub(super) open spec fn successful_named(target:Target,path:Seq<u8>,event:Observation,info:Stat)->bool {
    event==Observation{subject:Subject::NoFollowPath(path),report:Ok(info)}
}

pub(super) proof fn named_source(
    target:Target,path:Seq<u8>,visit:Seq<Observation>,info:Stat,
) -> (index:int)
    requires observed(target,path,visit,Ok(info)),
    ensures 0<=index<visit.len(), successful_named(target,path,visit[index],info),
{
    0
}

pub(super) fn lstat<K:Kernel>(io:&mut K,target:Target,path:&[u8])->(r:Result<Stat,i32>)
    requires !path@.contains(0u8),
    ensures frame(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        observed(target,path@,final(io).status_history().skip(old(io).status_history().len() as int),r),
{
    let r=io.path_status(path);
    assert(io.status_history().skip(old(io).status_history().len() as int)
        =~= seq![Observation{subject:Subject::NoFollowPath(path@),report:r}]);
    r
}

pub(super) fn joined(root:&[u8],name:&[u8])->(path:Vec<u8>)
    requires !root@.contains(0u8), crate::native_reservation::component(name@), !name@.contains(0u8),
    ensures path@==prefix(root@)+name@, !path@.contains(0u8),
{
    let path=crate::native_reservation::join(root,name);
    proof {
        let base=prefix(root@);
        if path@.contains(0u8) {
            let i=choose|i:int| 0<=i<path@.len() && path@[i]==0u8;
            if i>=base.len() {
                assert(name@.contains(0u8));
            } else if i>=root@.len() {
                assert(base[i]==b'/');
            } else {
                assert(root@.contains(0u8));
            }
        }
    }
    path
}

pub(super) open spec fn entry_subject(target:Target,slot:i32,root:Seq<u8>,name:Seq<u8>)->Subject {
    match target {
        Target::Gnu(_)=>Subject::NoFollowEntry(slot,name),
        Target::Musl(_)=>Subject::NoFollowPath(prefix(root)+name),
    }
}

pub(super) open spec fn entry_observed(
    target:Target,slot:i32,root:Seq<u8>,name:Seq<u8>,visit:Seq<Observation>,r:Result<Stat,i32>,
)->bool {
    visit==seq![Observation{subject:entry_subject(target,slot,root,name),report:r}]
}

pub(super) fn entry<K:Kernel>(io:&mut K,target:Target,handle:usize,root:&[u8],name:&[u8])->(r:Result<Stat,i32>)
    requires !root@.contains(0u8), crate::native_reservation::component(name@), !name@.contains(0u8),
        old(io).allocations().contains_key(handle), has_slot(old(io).slots(),old(io).allocations()[handle]),
    ensures frame(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        entry_observed(target,old(io).allocations()[handle],root@,name@,
            final(io).status_history().skip(old(io).status_history().len() as int),r),
{
    let r=io.entry_status(target,handle,root,name);
    assert(io.status_history().skip(old(io).status_history().len() as int) =~= seq![Observation{
        subject:entry_subject(target,old(io).allocations()[handle],root@,name@),report:r}]);
    r
}

}
