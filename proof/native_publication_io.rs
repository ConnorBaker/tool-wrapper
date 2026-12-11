//! The two publication path checks and opened-file check use shared Linux stat.

use crate::file_identity::Entry;
use crate::native_commit::{
    Abi, Call, File, Reply, arm, directory, finished, rename_call, sync_call, unit_reply, x86,
};
use crate::native_direct_output::{
    PathIo, entry_at, entry_from_file, entry_of, entry_reply, not_found, regular_mode, stat_at,
    stat_fd, statat,
};
use crate::publication::{self, Event, Lookup, PublicationPath, RenameMode};
use vstd::prelude::*;

macro_rules! pinned {
    ($file:literal) => {
        include!(concat!(env!("NATIVE_COMMIT"), "/", $file))
    };
}

verus! {
type History = Seq<(Call,Reply)>;

spec fn looked_up<T>(result:Result<T,i32>) -> Lookup<T,i32> {
    match result {
        Ok(value) => Lookup::Present(value),
        Err(2) => Lookup::Missing(2),
        Err(e) => Lookup::Failed(e),
    }
}

fn lookup<T>(result:Result<T,i32>) -> (r:Lookup<T,i32>)
    ensures r == looked_up(result),
{
    pinned!("publication-lookup-value.rs")
}

spec fn regular(raw:Reply) -> Result<bool,i32> {
    match raw {
        Reply::Metadata(s) => Ok(s.mode & 0xf000 == 0x8000),
        Reply::Error(e) => Err(e),
        _ => arbitrary(),
    }
}

fn regular_at<I:PathIo>(io:&mut I,abi:Abi,parent:i32,path:&[u8]) -> (r:Result<bool,i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (stat_at(abi,parent,path@,256),final(io).history().last().1)),
        r == regular(final(io).history().last().1),
        final(io).history().last().1 is Metadata || final(io).history().last().1 is Error,
{
    let nofollow = match abi { Abi::Arm => arm::AT_SYMLINK_NOFOLLOW, Abi::X86 => x86::AT_SYMLINK_NOFOLLOW };
    pinned!("publication-regular-at.rs")
}

spec fn examined(abi:Abi,fd:i32,name:Seq<u8>,seen:Lookup<bool,i32>,before:History,after:History) -> bool {
    &&& after == before.push((stat_at(abi,fd,name,256),after.last().1))
    &&& (after.last().1 is Metadata || after.last().1 is Error)
    &&& seen == looked_up(regular(after.last().1))
}

fn initial<I:PathIo>(io:&mut I,abi:Abi,path:&[u8]) -> (r:Lookup<bool,i32>)
    requires !path@.contains(0u8),
    ensures examined(abi,-100i32,path@,r,old(io).history(),final(io).history()),
{
    let cwd = match abi { Abi::Arm => arm::AT_FDCWD, Abi::X86 => x86::AT_FDCWD };
    pinned!("publication-initial.rs")
}

fn destination<I:PathIo>(io:&mut I,abi:Abi,parent:&File,name:&[u8]) -> (r:Lookup<bool,i32>)
    requires !name@.contains(0u8),
    ensures examined(abi,parent.descriptor,name@,r,old(io).history(),final(io).history()),
{
    pinned!("publication-destination.rs")
}

fn staged_stat<I:PathIo>(io:&mut I,abi:Abi,file:&File) -> (r:Result<Entry,i32>)
    ensures final(io).history() == old(io).history().push(
        (stat_fd(abi,file.descriptor),final(io).history().last().1)),
        entry_reply(r,final(io).history().last().1),
{
    pinned!("publication-staged-stat.rs")
}

fn staged_lookup<I:PathIo>(io:&mut I,abi:Abi,path:&[u8]) -> (r:Lookup<Entry,i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (stat_at(abi,-100i32,path@,256),final(io).history().last().1)),
        match r {
            Lookup::Present(v) => final(io).history().last().1 matches Reply::Metadata(s) && entry_of(v,s),
            Lookup::Missing(e) => e == 2 && final(io).history().last().1 == Reply::Error(e),
            Lookup::Failed(e) => e != 2 && final(io).history().last().1 == Reply::Error(e),
        },
{
    let seen = pinned!("publication-staged-entry.rs");
    assert(exists|r:Result<Entry,i32>| #[trigger] looked_up(r) == seen
        && entry_reply(r,io.history().last().1));
    seen
}

// Each suffix event describes a contiguous part of this caller's Linux trace.
spec fn observes<P:PublicationPath,C>(
    abi:Abi,event:Event<P,File,C,i32>,before:History,after:History,
) -> bool {
    match event {
        Event::Parent(path,reply) => finished(directory(abi,path),before,after,match reply {
            Ok(file) => Reply::Opened(file.descriptor), Err(e) => Reply::Error(e),
        }),
        Event::Destination(file,name,seen) => examined(abi,file.descriptor,name,seen,before,after),
        Event::Rename(from,file,name,exclusive,reply) =>
            after == before.push((rename_call(abi,-100i32,from.bytes(),file.descriptor,name,
                if exclusive { Some(1) } else { None }),unit_reply(reply))),
        Event::Sync(file,reply) => finished(sync_call(abi,file.descriptor),before,after,unit_reply(reply)),
        _ => false,
    }
}

proof fn commit_descriptor<P:PublicationPath,C>(
    abi:Abi,log:Seq<Event<P,File,C,i32>>,staged:P,dest:P,mode:RenameMode,
    trace:History,cuts:Seq<int>,
)
    requires publication::commit_operands(log,staged,dest,mode), log.len() >= 7,
        cuts.len() == log.len()+1, cuts.last() == trace.len(),
        forall|i:int| 5 <= i < log.len() ==> 0 <= #[trigger] cuts[i] < cuts[i+1] <= trace.len()
            && observes(abi,log[i],trace.take(cuts[i]),trace.take(cuts[i+1])),
    ensures P::parts(dest.bytes()) matches Some((path,name)) && {
        let fd = trace[cuts[6]-1].1->Opened_0;
        &&& trace[cuts[6]-1] == (directory(abi,path),Reply::Opened(fd))
        &&& trace[cuts[6]] == (stat_at(abi,fd,name,256),trace[cuts[6]].1)
        &&& log.len() >= 8 ==> trace[cuts[7]].0 ==
            rename_call(abi,-100i32,staged.bytes(),fd,name,if mode is Create { Some(1) } else { None })
        &&& log.len() == 9 ==> forall|i:int| cuts[8] <= i < trace.len() ==>
            (#[trigger] trace[i]).0 == sync_call(abi,fd)
    },
{
    assert(log[5] matches Event::Parent(_,Ok(_)));
    let path = log[5]->Parent_0;
    let parent = log[5]->Parent_1->Ok_0;
    let fd = parent.descriptor;
    assert(log[6] matches Event::Destination(dir,_,_) && dir == parent);
    let name = log[6]->Destination_1;
    assert(P::parts(dest.bytes()) == Some((path,name)));
    let opened = trace.take(cuts[6]);
    assert(observes(abi,log[5],trace.take(cuts[5]),opened));
    assert(opened.last() == (directory(abi,path),Reply::Opened(fd)));
    assert(opened.last() == trace[cuts[6]-1]);
    let examined = trace.take(cuts[7]);
    assert(observes(abi,log[6],opened,examined));
    assert(examined.len() == opened.len()+1);
    assert(examined.last() == trace[cuts[6]]);
    assert(trace[cuts[6]].0 == stat_at(abi,fd,name,256));

    if log.len() >= 8 {
        let renamed = trace.take(cuts[8]);
        let call = rename_call(abi,-100i32,staged.bytes(),fd,name,if mode is Create { Some(1) } else { None });
        assert(log[7] matches Event::Rename(from,dir,basename,exclusive,_)
            && from == staged && dir == parent && basename == name && exclusive == (mode is Create));
        assert(observes(abi,log[7],examined,renamed));
        assert(renamed.len() == examined.len()+1);
        assert(renamed.last() == trace[cuts[7]]);
        assert(trace[cuts[7]].0 == call);
    }
    if log.len() == 9 {
        let tail = trace.take(cuts[9]);
        let call = sync_call(abi,fd);
        assert(log[8] matches Event::Sync(dir,_) && dir == parent);
        assert(observes(abi,log[8],trace.take(cuts[8]),tail));
        assert(tail =~= trace);
        assert(finished(call,trace.take(cuts[8]),trace,unit_reply(log[8]->Sync_1)));
        assert forall|i:int| cuts[8] <= i < trace.len() implies
            (#[trigger] trace[i]).0 == call by {
            if i < trace.len() - 1 {
                assert(trace[i] == trace.drop_last()[i]);
                assert(trace.drop_last()[i] == (call,Reply::Error(4)));
            } else {
                assert(trace[i] == trace.last());
            }
        }
    }
}
}
