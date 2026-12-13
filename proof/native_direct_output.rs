//! Connect direct pathname and descriptor observations to the returning Linux calls.

use crate::direct;
use crate::file_identity::{Entry, Version};
use crate::native_artifact::Error;
use crate::native_commit::{
    Abi, Call, File, Linux, Reply, allocated, arm, carrying_close, current_slots, finished,
    musl_return, open_nonblocking, opening, retain, retains, rustix_unit, unchanged_slots,
    unit_reply, unit_word, x86,
};
use crate::native_metadata::{Stat, describes, sampled};
use crate::native_pipes::gnu_return;
use crate::{native_dirstream::EINTR, native_fcntl::Target};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_COMMIT"), "/", $name))
    };
}

macro_rules! close_source {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_DIRSTREAM"), "/", $name))
    };
}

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

pub(super) open spec fn reported_stat(raw:i64, out: Option<Stat>) -> Reply {
    if raw < 0 { unit_word(raw) } else { Reply::Metadata(out->Some_0) }
}

pub(super) trait PathIo: Linux {
    fn newfstatat(&mut self, opcode:u32, dir:i32, path:&[u8], out:&mut Option<Stat>, flags:u32)
        -> (raw:i64)
        requires (*old(out)) is None,
        ensures -4095 <= raw <= 0, raw == 0 ==> (*final(out)) is Some,
            final(self).history() == old(self).history().push(
                (Call::StatAt(opcode,dir,path@,flags),reported_stat(raw,*final(out)))),
            unchanged_slots(old(self),final(self));

    fn fstat(&mut self, opcode:u32, fd:i32, out:&mut Option<Stat>) -> (raw:i64)
        requires (*old(out)) is None,
        ensures -4095 <= raw <= 0, raw == 0 ==> (*final(out)) is Some,
            sampled::<Self>(current_slots(old(self)),final(self).history().last()),
            final(self).history() == old(self).history().push(
                (Call::StatFd(opcode,fd),reported_stat(raw,*final(out)))),
            unchanged_slots(old(self),final(self));

    fn unlinkat(&mut self, opcode:u32, dir:i32, path:&[u8], flags:u32) -> (raw:i64)
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push(
                (Call::Unlink(opcode,dir,path@,flags),unit_word(raw))),
            unchanged_slots(old(self),final(self));

    fn kernel_close(&mut self, opcode:u32, fd:i32) -> (raw:i64)
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((Call::Close(opcode,fd),unit_word(raw))),
            carrying_close(old(self),final(self),fd,unit_word(raw));
}

fn linux_statat<I:PathIo>(io:&mut I, abi:Abi, dir:i32, path:&[u8], flags:u32)
    -> (r: Result<Stat,i32>)
    ensures final(io).history() == old(io).history().push((stat_at(abi,dir,path@,flags),stat_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    let opcode = if matches!(abi, Abi::Arm) { arm::__NR_NEWFSTATAT } else { x86::__NR_NEWFSTATAT };
    pinned!("linux-statat.rs")
}

pub(super) fn statat<I:PathIo>(io:&mut I, abi:Abi, dir:i32, path:&[u8], flags:u32)
    -> (r: Result<Stat,i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push((stat_at(abi,dir,path@,flags),stat_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    pinned!("rustix-statat.rs")
}

fn linux_fstat<I:PathIo>(io:&mut I, abi:Abi, fd:i32) -> (r:Result<Stat,i32>)
    ensures final(io).history() == old(io).history().push((stat_fd(abi,fd),stat_reply(r))),
        sampled::<I>(current_slots(old(io)),final(io).history().last()),
        unchanged_slots(old(io),final(io)),
{
    let opcode = if matches!(abi, Abi::Arm) { arm::__NR_FSTAT } else { x86::__NR_FSTAT };
    pinned!("linux-fstat.rs")
}

pub(super) fn fstat<I:PathIo>(io:&mut I, abi:Abi, file:&File) -> (r:Result<Stat,i32>)
    ensures final(io).history() == old(io).history().push((stat_fd(abi,file.descriptor),stat_reply(r))),
        sampled::<I>(current_slots(old(io)),final(io).history().last()),
        unchanged_slots(old(io),final(io)),
{
    pinned!("rustix-fstat.rs")
}

type PathReply = Result<Option<Entry>,i32>;

pub(super) open spec fn entry_value(stat: Stat) -> Entry {
    Entry {
        regular: stat.mode & 0xf000 == 0x8000,
        links: stat.links,
        version: Version {
            identity: (stat.dev,stat.ino),
            size: stat.size,
            modified: (stat.modified.0, stat.modified.1 as i64),
            changed: (stat.changed.0, stat.changed.1 as i64),
        },
    }
}

pub(super) open spec fn entry_of(entry: Entry, stat: Stat) -> bool {
    entry == entry_value(stat)
}

pub(super) fn regular_mode(st_mode:u32) -> (r:bool)
    ensures r == (st_mode & 0xf000 == 0x8000),
{
    assert(arm::S_IFMT == x86::S_IFMT && arm::S_IFREG == x86::S_IFREG);
    let (kind,regular) = (arm::S_IFMT,arm::S_IFREG);
    pinned!("regular-mode.rs")
}

pub(super) fn from_stat(info:Stat) -> (r:Entry)
    ensures entry_of(r,info),
{
    pinned!("entry-fields.rs")
}

pub(super) open spec fn entry_reply(r:Result<Entry,i32>, raw:Reply) -> bool {
    match r {
        Ok(e) => raw matches Reply::Metadata(s) && entry_of(e,s),
        Err(e) => raw == Reply::Error(e),
    }
}

fn entry_result(stat:Result<Stat,i32>) -> (r:Result<Entry,i32>)
    ensures entry_reply(r,stat_reply(stat)),
{
    match stat { Ok(s) => Ok(from_stat(s)), Err(e) => Err(e) }
}

pub(super) fn entry_at<I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:Result<Entry,i32>)
    requires !path@.contains(0u8),
    ensures ({
        let h = final(io).history();
        h == old(io).history().push((stat_at(abi,-100i32,path@,256),h.last().1))
            && entry_reply(r,h.last().1)
    }),
        unchanged_slots(old(io),final(io)),
{
    let (cwd,nofollow) = if matches!(abi, Abi::Arm) {
        (arm::AT_FDCWD,arm::AT_SYMLINK_NOFOLLOW)
    } else { (x86::AT_FDCWD,x86::AT_SYMLINK_NOFOLLOW) };
    pinned!("entry-at.rs")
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

fn statat_bytes<I:PathIo>(io:&mut I, abi:Abi, cwd:i32, path:&[u8], flags:u32)
    -> (r:Result<Stat,i32>)
    ensures unchanged_slots(old(io),final(io)), if path@.contains(0u8) {
        final(io).history() == old(io).history() && r == Err(22)
    } else {
        final(io).history() == old(io).history().push((stat_at(abi,cwd,path@,flags),stat_reply(r)))
    },
{
    // Pinned Rustix creates a C path before calling the backend. Its small
    // stack buffer and owned fallback both preserve the original spelling.
    if path.contains(&0) { Err(22) } else { statat(io,abi,cwd,path,flags) }
}

pub(super) fn entry_follow<I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:Result<Entry,i32>)
    ensures unchanged_slots(old(io),final(io)), old(io).history().is_prefix_of(final(io).history()),
        followed_entry(abi,path@,final(io).history().skip(old(io).history().len() as int),r),
{
    let cwd = match abi { Abi::Arm => arm::AT_FDCWD, Abi::X86 => x86::AT_FDCWD };
    pinned!("entry-follow.rs")
}

pub(super) fn entry_from_file<I:PathIo>(io:&mut I, abi:Abi, file:&File) -> (r:Result<Entry,i32>)
    ensures ({
        let h = final(io).history();
        h == old(io).history().push((stat_fd(abi,file.descriptor),h.last().1)) && entry_reply(r,h.last().1)
            && sampled::<I>(current_slots(old(io)),h.last())
    }),
        unchanged_slots(old(io),final(io)),
{
    pinned!("entry-file.rs")
}

spec fn lookup_reply(r:PathReply, raw:Reply) -> bool {
    match r {
        Ok(Some(e)) => raw matches Reply::Metadata(s) && entry_of(e,s),
        Ok(None) => raw == Reply::Error(2),
        Err(e) => e != 2 && raw == Reply::Error(e),
    }
}

pub(super) fn not_found(errno:i32) -> (r:bool)
    ensures r == (errno == 2),
{
    pinned!("not-found.rs")
}

fn output_metadata<I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:PathReply)
    requires !path@.contains(0u8),
    ensures ({
        let h = final(io).history();
        h == old(io).history().push((stat_at(abi,-100i32,path@,256),h.last().1))
            && lookup_reply(r,h.last().1)
    }),
        unchanged_slots(old(io),final(io)),
{
    pinned!("output-metadata.rs")
}

fn lookup<I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:PathReply)
    requires !path@.contains(0u8),
    ensures ({
        let h = final(io).history();
        h == old(io).history().push((stat_at(abi,-100i32,path@,256),h.last().1))
            && lookup_reply(r,h.last().1)
    }),
        unchanged_slots(old(io),final(io)),
{
    pinned!("direct-lookup.rs")
}

pub(super) closed spec fn direct_lookup(abi:Abi,path:Seq<u8>,trace:Seq<(Call,Reply)>,r:PathReply) -> bool {
    if path.contains(0u8) { trace.len() == 0 && r == Err(22) }
    else { trace.len() == 1 && trace[0].0 == stat_at(abi,-100i32,path,256)
        && lookup_reply(r,trace[0].1) }
}

pub(super) fn lookup_bytes<I:PathIo>(io:&mut I,abi:Abi,path:&[u8]) -> (r:PathReply)
    ensures old(io).history().is_prefix_of(final(io).history()),
        unchanged_slots(old(io),final(io)),
        direct_lookup(abi,path@,final(io).history().skip(old(io).history().len() as int),r),
{
    if path.contains(&0) { Err(22) } else {
        let r = lookup(io,abi,path);
        proof {
            let old_len = old(io).history().len() as int;
            assert(io.history().skip(old_len) =~= seq![io.history().last()]);
            assert(io.history().take(old_len) =~= old(io).history());
        }
        r
    }
}

pub(super) open spec fn direct_open(abi: Abi, path: Seq<u8>) -> Call {
    if matches!(abi, Abi::Arm) { Call::Open(56,Some(-100i32),path,0o2504402,0) }
    else { Call::Open(2,None,path,0o2504402,0) }
}

pub(super) open spec fn opened<I:PathIo>(
    abi:Abi, path:Seq<u8>, before:&I, after:&I,
    r:Result<(File,Entry),i32>,
) -> bool {
    let request = direct_open(abi,path);
    let start = before.history();
    let trace = after.history();
    &&& allocated(current_slots(before),current_slots(after),request,match r {
        Ok((file,_)) => Reply::Opened(file.descriptor), Err(e) => Reply::Error(e),
    })
    &&& match r {
        _ if path.contains(0u8) => trace == start && r == Err(22),
        Ok((file,e)) => trace.len() > start.len() + 1
            && finished(request,start,trace.drop_last(),Reply::Opened(file.descriptor))
            && trace.last().0 == stat_fd(abi,file.descriptor)
            && entry_reply(Ok(e),trace.last().1)
            && describes::<I>(current_slots(after),file.descriptor,e.version.identity),
        Err(e) => finished(request,start,trace,Reply::Error(e)) ||
            exists|fd:i32| {
                &&& trace.len() > start.len() + 2
                &&& finished(request,start,trace.drop_last().drop_last(),Reply::Opened(fd))
                &&& trace.drop_last().last() == (stat_fd(abi,fd),Reply::Error(e))
                &&& trace.last().0 == close_call(abi,fd)
            },
    }
}

pub(super) fn drop_file<I:PathIo>(io:&mut I, abi:Abi, file:File)
    ensures final(io).history() == old(io).history().push(
        (close_call(abi,file.descriptor),final(io).history().last().1)),
        carrying_close(old(io),final(io),file.descriptor,final(io).history().last().1),
{
    let opcode = if matches!(abi, Abi::Arm) { arm::__NR_CLOSE } else { x86::__NR_CLOSE };
    pinned!("drop-file.rs")
}

fn aio_slot(fd:i32) -> (r:i32)
    ensures r == fd,
{
    close_source!("stream-close-aio.rs")
}

fn close_raw<I:PathIo>(io:&mut I,target:Target,fd:i32) -> (r:(i64,i32,i32))
    ensures -4095 <= r.0 <= 0,
        if r.0 == 0 || target is Musl && r.0 == -(EINTR as i64) { r.1 == 0 }
        else { r.1 == -1 && r.2 == -(r.0 as int) },
        final(io).history() == old(io).history().push((close_call(target.abi(),fd),unit_word(r.0))),
        carrying_close(old(io),final(io),fd,unit_word(r.0)),
{
    let opcode = match target {
        Target::Gnu(Abi::Arm) | Target::Musl(Abi::Arm) => arm::__NR_CLOSE,
        Target::Gnu(Abi::X86) | Target::Musl(Abi::X86) => x86::__NR_CLOSE,
    };
    match target {
        Target::Gnu(_) => {
            let raw = close_source!("gnu-raw-close-syscall.rs");
            let (value,errno) = gnu_return(raw);
            (raw,value,errno)
        },
        Target::Musl(_) => close_source!("musl-stream-close-syscall.rs"),
    }
}

pub(super) fn interrupted(errno:i32) -> (r:bool)
    ensures r == (errno == 4),
{ pinned!("direct-interrupted.rs") }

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

pub(super) fn close<I:PathIo>(io:&mut I,target:Target,file:File) -> (r:direct::Close<Error>)
    ensures retains(old(io),final(io)), closed(old(io),final(io),target,file.descriptor,r),
{ pinned!("direct-close.rs") }

pub(super) fn retire_file<I:PathIo>(io:&mut I,target:Target,file:File) -> (reply:i64)
    ensures final(io).history() == old(io).history().push((close_call(target.abi(),file.descriptor),unit_word(reply))),
        carrying_close(old(io),final(io),file.descriptor,unit_word(reply)),
{
    let fd = file.descriptor;
    close_source!("drop-raw-owner.rs").0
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
    ensures retains(baseline,after), opened(abi,path,baseline,after,Err(error)),
{
    retain(baseline,acquired,inspected);
    retain(baseline,inspected,after);
    assert(after.history().drop_last() =~= inspected.history());
    assert(inspected.history().drop_last() =~= acquired.history());
    assert(current_slots(inspected) == current_slots(acquired));
    assert(current_slots(after) =~= current_slots(baseline));
}

pub(super) fn open<I: PathIo>(io:&mut I, target:Target, path:&[u8]) -> (r:Result<(File,Entry),i32>)
    ensures opened(target.abi(),path@,old(io),final(io),r), retains(old(io),final(io)),
{
    if path.contains(&0) { return Err(22); }
    let abi = target.architecture();
    let ghost baseline = *io;
    let (rdwr,nofollow,noctty) = if matches!(abi, Abi::Arm) {
        (arm::O_RDWR,arm::O_NOFOLLOW,arm::O_NOCTTY)
    } else { (x86::O_RDWR,x86::O_NOFOLLOW,x86::O_NOCTTY) };
    assert((2u32 | 32768u32 | 256u32 | 0o2004000u32 | 0o400000u32) == 0o2504402u32) by (bit_vector);
    assert((2u32 | 131072u32 | 256u32 | 0o2004000u32 | 0o100000u32) == 0o2504402u32) by (bit_vector);
    pinned!("direct-open.rs")
}

fn linux_unlinkat<I:PathIo>(io:&mut I, abi:Abi, dir:i32, path:&[u8], flags:u32)
    -> (r:Result<(),i32>)
    ensures final(io).history() == old(io).history().push((unlink_call(abi,dir,path@,flags),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    let opcode = if matches!(abi, Abi::Arm) { arm::__NR_UNLINKAT } else { x86::__NR_UNLINKAT };
    pinned!("linux-unlink.rs")
}

fn unlinkat<I:PathIo>(io:&mut I, abi:Abi, dir:i32, path:&[u8], flags:u32) -> (r:Result<(),i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push((unlink_call(abi,dir,path@,flags),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    pinned!("rustix-unlink.rs")
}

pub(super) open spec fn unlinked<I:PathIo>(
    before:&I,after:&I,abi:Abi,path:Seq<u8>,r:Result<(),i32>,
) -> bool {
    &&& unchanged_slots(before,after)
    &&& if path.contains(0u8) { after.history() == before.history() && r == Err(22) }
        else { after.history() == before.history().push((unlink_call(abi,-100i32,path,0),unit_reply(r))) }
}

pub(super) fn unlink<I:PathIo>(io:&mut I, abi:Abi, path:&[u8], _open_file:&File) -> (r:Result<(),i32>)
    ensures retains(old(io),final(io)), unlinked(old(io),final(io),abi,path@,r),
{
    if path.contains(&0) { return Err(22); }
    let cwd = if matches!(abi, Abi::Arm) { arm::AT_FDCWD } else { x86::AT_FDCWD };
    pinned!("direct-unlink.rs")
}

} // verus!
