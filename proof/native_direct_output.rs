//! Connect direct pathname and descriptor observations to the returning Linux calls.

use crate::direct;
use crate::file_identity::{Entry, StatusSource};
use crate::installed_open::{self as installed, OpenMode, description, slot};
use crate::native_artifact::Error;
use crate::native_commit::{
    Abi, Call, File, Linux, Reply, allocated, arm, borrowed, carrying_close, current_slots, finished,
    opening, retain, retains, rustix_unit, unchanged_slots, unit_reply,
    unit_word, x86,
};
use crate::native_metadata::{Stat, describes, sampled};
use crate::native_publication_io::installed_files::{open_installed, retire_installed, status_installed};
use crate::{native_fcntl::Target, native_publication_io::NativeIo};
use std::{fs::File as Owner, os::fd::AsRawFd};
use vstd::prelude::*;

verus! {

pub(super) open spec fn stat_reply(result: Result<Stat,i32>) -> Reply {
    match result { Ok(s) => Reply::Metadata(s), Err(e) => Reply::Error(e) }
}

pub(super) open spec fn stat_at(abi: Abi, dir: i32, path: Seq<u8>, flags: u32) -> Call {
    Call::StatAt(if matches!(abi, Abi::Arm) { 79 } else { 262 },dir,path,flags)
}

pub(super) open spec fn stat_fd(abi: Abi, fd: i32) -> Call {
    Call::StatFd(if matches!(abi, Abi::Arm) { 80 } else { 5 },fd)
}

pub(super) open spec fn unlink_call(abi: Abi, dir: i32, path: Seq<u8>, flags: u32) -> Call {
    Call::Unlink(if matches!(abi, Abi::Arm) { 35 } else { 263 },dir,path,flags)
}

pub(super) open spec fn close_call(abi: Abi, fd: i32) -> Call {
    Call::Close(if matches!(abi, Abi::Arm) { 57 } else { 3 },fd)
}

pub(super) trait PathIo: Linux {
    fn file_trace(&mut self) -> (r:&mut Tracked<installed::State>)
        ensures crate::native_publication_io::installed_files::trace_agrees(old(self),r@),
            crate::native_publication_io::installed_files::trace_agrees(final(self),final(r)@);

    fn unlinkat(&mut self, opcode:u32, dir:i32, path:&[u8], flags:u32) -> (raw:i64)
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push(
                (Call::Unlink(opcode,dir,path@,flags),unit_word(raw))),
            unchanged_slots(old(self),final(self));


}

type PathReply = Result<Option<Entry>,i32>;

pub(super) use crate::native_metadata::entry_value;

pub(super) open spec fn entry_reply(r:Result<Entry,i32>, raw:Reply) -> bool {
    match r {
        Ok(e) => raw matches Reply::Metadata(s) && e == entry_value(s),
        Err(e) => raw == Reply::Error(e),
    }
}

pub(super) open spec fn followed_entry(
    abi:Abi, path:Seq<u8>, receipt:Seq<(Call,Reply)>, result:Result<Entry,i32>,
) -> bool {
    if path.contains(0u8) { receipt.len() == 0 && result == Err(22) }
    else {
        receipt.len() == 1 && receipt[0].0 == stat_at(abi,-100i32,path,0)
            && entry_reply(result,receipt[0].1)
    }
}

pub(super) fn entry_follow<I:PathIo>(io:&mut I, path:&[u8]) -> (r:Result<Entry,i32>)
    ensures unchanged_slots(old(io),final(io)), old(io).history().is_prefix_of(final(io).history()),
        followed_entry(installed::abi(),path@,final(io).history().skip(old(io).history().len() as int),r),
{
    let answer = status_installed(io,StatusSource::Path(None,path,true));
    proof {
        if !path@.contains(0u8) {
            assert(io.history().skip(old(io).history().len() as int) =~= seq![io.history().last()]);
        }
    }
    answer
}

spec fn lookup_reply(r:PathReply, raw:Reply) -> bool {
    match r {
        Ok(Some(e)) => raw matches Reply::Metadata(s) && e == entry_value(s),
        Ok(None) => raw == Reply::Error(2),
        Err(e) => e != 2 && raw == Reply::Error(e),
    }
}

pub(super) closed spec fn direct_lookup(abi:Abi,path:Seq<u8>,trace:Seq<(Call,Reply)>,r:PathReply) -> bool {
    if path.contains(0u8) { trace.len() == 0 && r == Err(22) }
    else { trace.len() == 1 && trace[0].0 == stat_at(abi,-100i32,path,256)
        && lookup_reply(r,trace[0].1) }
}

pub(super) fn lookup_bytes<I:PathIo>(io:&mut I,path:&[u8]) -> (r:PathReply)
    ensures old(io).history().is_prefix_of(final(io).history()),
        unchanged_slots(old(io),final(io)),
        direct_lookup(installed::abi(),path@,final(io).history().skip(old(io).history().len() as int),r),
{
    let r = match status_installed(io,StatusSource::Path(None,path,false)) {
        Ok(entry) => Ok(Some(entry)),
        Err(2) => Ok(None),
        Err(error) => Err(error),
    };
    proof {
        if !path@.contains(0u8) {
            let old_len = old(io).history().len() as int;
            assert(io.history().skip(old_len) =~= seq![io.history().last()]);
        }
    }
    r
}

pub(super) open spec fn direct_open(abi: Abi, path: Seq<u8>) -> Call {
    if matches!(abi, Abi::Arm) { Call::Open(56,Some(-100i32),path,0o2504402,0) }
    else { Call::Open(2,None,path,0o2504402,0) }
}

pub(super) open spec fn opened<I:PathIo>(
    abi:Abi, path:Seq<u8>, before:&I, after:&I,
    r:Result<(Owner,Entry),Error>,
) -> bool {
    let request = direct_open(abi,path);
    let start = before.history();
    let trace = after.history();
    &&& allocated(current_slots(before),current_slots(after),request,match r {
        Ok((file,_)) => Reply::Opened(slot(&file)), Err(Error::Os(e)) => Reply::Error(e),
        _ => arbitrary(),
    })
    &&& match r {
        _ if path.contains(0u8) => trace == start && r == Err(Error::Os(22)),
        Ok((file,e)) => trace.len() > start.len() + 1
            && finished(request,start,trace.drop_last(),Reply::Opened(slot(&file)))
            && trace.last().0 == stat_fd(abi,slot(&file))
            && entry_reply(Ok(e),trace.last().1)
            && borrowed(current_slots(after),slot(&file),description(&file))
            && describes(current_slots(after),slot(&file),e.version.identity),
        Err(Error::Os(e)) => finished(request,start,trace,Reply::Error(e)) ||
            exists|fd:i32| {
                &&& trace.len() > start.len() + 2
                &&& finished(request,start,trace.drop_last().drop_last(),Reply::Opened(fd))
                &&& trace.drop_last().last() == (stat_fd(abi,fd),Reply::Error(e))
                &&& trace.last().0 == close_call(abi,fd)
            },
        _ => false,
    }
}

pub(super) open spec fn closed<I:PathIo>(
    before:&I,after:&I,target:Target,fd:i32,result:direct::Close<Error>,
) -> bool {
    let reply = after.history().last().1;
    &&& after.history() == before.history().push((close_call(target.abi(),fd),reply))
    &&& carrying_close(before,after,fd,reply)
    &&& match reply {
        Reply::Done => result is Released,
        Reply::Error(4) => if target is Musl { result is Released } else { result is Interrupted },
        Reply::Error(e) => result == direct::Close::Failed(Error::Os(e)),
        _ => false,
    }
}

proof fn rejected_open<I:PathIo>(
    abi:Abi,path:Seq<u8>,baseline:&I,acquired:&I,inspected:&I,after:&I,fd:i32,error:i32,
)
    requires !path.contains(0u8),
        finished(direct_open(abi,path),baseline.history(),acquired.history(),Reply::Opened(fd)),
        opening(baseline,acquired,direct_open(abi,path),Reply::Opened(fd)),
        unchanged_slots(acquired,inspected),
        inspected.history() == acquired.history().push((stat_fd(abi,fd),Reply::Error(error))),
        after.history() == inspected.history().push((close_call(abi,fd),after.history().last().1)),
        carrying_close(inspected,after,fd,after.history().last().1),
    ensures retains(baseline,after), opened(abi,path,baseline,after,Err(Error::Os(error))),
{
    retain(baseline,acquired,inspected);
    retain(baseline,inspected,after);
    assert(after.history().drop_last() =~= inspected.history());
    assert(inspected.history().drop_last() =~= acquired.history());
    assert(current_slots(inspected) == current_slots(acquired));
    assert(current_slots(after) =~= current_slots(baseline));
}

pub(super) fn open<I:NativeIo>(io:&mut I,target:Target,path:&[u8]) -> (r:Result<(Owner,Entry),Error>)
    requires target.abi() == installed::abi(),
    ensures opened(target.abi(),path@,old(io),final(io),r), retains(old(io),final(io)),
{
    let abi = target.architecture();
    let ghost baseline = *io;
    let file = open_installed(io,path,OpenMode::Generated)?;
    let ghost acquired = *io;
    let fd = file.as_raw_fd();
    match status_installed(io,StatusSource::Descriptor(&file)) {
        Err(error) => {
            let ghost inspected = *io;
            retire_installed(io,file);
            proof { rejected_open(abi,path@,&baseline,&acquired,&inspected,io,fd,error); }
            Err(Error::Os(error))
        },
        Ok(entry) => {
            proof {
                retain(&baseline,&acquired,io);
                assert(io.history().drop_last() =~= acquired.history());
                assert(current_slots(io) == current_slots(&acquired));
            }
            Ok((file,entry))
        },
    }
}

fn unlinkat<I:PathIo>(io:&mut I, abi:Abi, dir:i32, path:&[u8], flags:u32) -> (r:Result<(),i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push((unlink_call(abi,dir,path@,flags),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    let opcode = if matches!(abi,Abi::Arm) { arm::__NR_UNLINKAT } else { x86::__NR_UNLINKAT };
    rustix_unit(io.unlinkat(opcode,dir,path,flags))
}

pub(super) open spec fn unlinked<I:PathIo>(
    before:&I,after:&I,abi:Abi,path:Seq<u8>,r:Result<(),i32>,
) -> bool {
    &&& unchanged_slots(before,after)
    &&& if path.contains(0u8) { after.history() == before.history() && r == Err(22) }
        else { after.history() == before.history().push((unlink_call(abi,-100i32,path,0),unit_reply(r))) }
}

pub(super) fn unlink<I:PathIo>(io:&mut I, abi:Abi, path:&[u8], _open_file:&Owner) -> (r:Result<(),i32>)
    ensures retains(old(io),final(io)), unlinked(old(io),final(io),abi,path@,r),
{
    if path.contains(&0) { return Err(22); }
    let cwd = if matches!(abi, Abi::Arm) { arm::AT_FDCWD } else { x86::AT_FDCWD };
    unlinkat(io,abi,cwd,path,0)
}

} // verus!
