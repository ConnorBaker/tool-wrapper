//! Refine publication's directory, rename and durability effects to Linux.

use crate::{
    inheritance::Descriptor,
    native_directory::{Slot, Slots, has_slot},
    native_fcntl::Target,
    native_metadata::Stat,
    native_pipes::gnu_return,
};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_COMMIT"), "/", $name))
    };
}

pub(super) mod arm {
    include!(concat!(env!("NATIVE_COMMIT"), "/aarch64.rs"));
}
pub(super) mod x86 {
    include!(concat!(env!("NATIVE_COMMIT"), "/x86_64.rs"));
}

verus! {

#[derive(Clone, Copy)]
pub(super) enum Abi { Arm, X86 }

pub(super) struct File { pub(super) descriptor: i32 }

pub(super) enum Call {
    Open(u32, Option<i32>, Seq<u8>, u32, u32),
    DirectoryBuffer(u32,crate::native_listing::DirectoryBuffer),
    Rename(u32, i32, Seq<u8>, i32, Seq<u8>, Option<u32>),
    Sync(u32, i32),
    StatFd(u32, i32),
    StatusFlags(u32,i32,u32),
    SetFlags(u32,i32,u64),
    GetProcessGroup(u32,Option<i32>),
    Duplicate(u32,i32,u32,i32),
    Memfd(u32,Seq<u8>,u32),
    StatAt(u32, i32, Seq<u8>, u32),
    Unlink(u32, i32, Seq<u8>, u32),
    UnlinkPath(u32, Seq<u8>),
    // Rust Arc::drop's fetch_sub(1, Release) and the returned strong count.
    ArcReleased(u32, int, usize),
    Close(u32, i32),
    ForegroundGroup(u32,i32,i32),
    Pipe(u32),
    Pipe2(u32, i32),
    SocketPair(crate::native_fcntl::Target,u32,i32,i32,i32),
    ForkChannel(crate::launch_channel::Event),
    ForkChannelClose(u32,i32),
    // A completed caller invocation. Done acknowledges the checkpoint.
    BuilderReturned(Seq<u8>, bool),
    UnusedBuilderDropped,
    CallerDropped(int, bool),
    GrammarReturned(nat,crate::observations::Reply),
    ImageReturned(nat, nat, Option<Seq<u8>>),
    EditorReturned(nat),
    RewriteReturned(Option<Seq<u8>>),
    ValidationReturned(nat, Seq<u8>, bool),
    GrammarDropped(nat),
    EditorDropped(nat),
}

pub(super) enum Reply { Opened(i32), PipeEnds(i32,i32), SocketPair(i32,i32), ProcessGroup(i32), Done, Error(i32), Metadata(Stat), Flags(u32) }

pub(super) open spec fn fd_reply(r: Result<i32,i32>) -> Reply {
    match r { Ok(fd) => Reply::Opened(fd), Err(e) => Reply::Error(e) }
}

pub(super) open spec fn unit_reply(r: Result<(),i32>) -> Reply {
    match r { Ok(_) => Reply::Done, Err(e) => Reply::Error(e) }
}

pub(super) open spec fn fd_word(raw: i64) -> Reply {
    if raw < 0 { Reply::Error((-(raw as int)) as i32) } else { Reply::Opened(raw as i32) }
}

pub(super) open spec fn unit_word(raw: i64) -> Reply {
    if raw < 0 { Reply::Error((-(raw as int)) as i32) } else { Reply::Done }
}

pub(super) fn errno(raw: i64) -> (r: i32)
    requires -4095 <= raw < 0,
    ensures r == -(raw as int),
{
    assert((raw as u16 as i16 as i32) == raw as i32) by (bit_vector)
        requires -4095i64 <= raw < 0;
    pinned!("decode-errno.rs")
}

pub(super) fn owned_fd(raw: i64) -> (r: Result<i32,i32>)
    requires -4095 <= raw <= i32::MAX,
    ensures r == if raw < 0 { Err((-(raw as int)) as i32) } else { Ok(raw as i32) },
        fd_reply(r) == fd_word(raw),
{
    pinned!("decode-fd.rs")
}

pub(super) fn rustix_unit(raw: i64) -> (r: Result<(),i32>)
    requires -4095 <= raw <= 0,
    ensures unit_reply(r) == unit_word(raw),
{
    pinned!("decode-unit.rs")
}

pub(super) fn musl_return(raw: i64) -> (r: (i32,i32))
    requires -4095 <= raw <= i32::MAX,
    ensures if raw < 0 { r == (-1i32,(-(raw as int)) as i32) } else { r.0 == raw },
    no_unwind
{
    assert(((raw as u64) > 0xfffffffffffff000u64) == (raw < 0)) by (bit_vector)
        requires -4095i64 <= raw <= i32::MAX as i64;
    pinned!("decode-musl.rs")
}

fn std_unit(raw: i64) -> (r: Result<(),i32>)
    requires -4095 <= raw <= 0,
    ensures unit_reply(r) == unit_word(raw),
{
    let (value,error) = musl_return(raw);
    if value == -1 { Err(error) } else { Ok(()) }
}

pub(super) trait Observations {
    // A description identifies one open lifetime. Reopening the same inode
    // can create a new description. Reusing an integer descriptor can
    // select a different inode.
    spec fn inode(description:int) -> crate::file_identity::FileIdentity;

    spec fn history(&self) -> Seq<(Call,Reply)>;
    // The Linux table at a prefix of this same observation history.
    spec fn slots_at(&self, cut:int) -> Slots;
    // A finite bound on consecutive EINTR replies to this unchanged request.
    spec fn interruptions_left(&self, call: Call) -> nat;
}

pub(super) open spec fn current_slots<I:Observations + ?Sized>(io:&I) -> Slots {
    io.slots_at(io.history().len() as int)
}

pub(super) open spec fn carries_slots<I:Observations + ?Sized>(before:&I, after:&I) -> bool {
    forall|i:int| 0 <= i <= before.history().len() ==>
        #[trigger] after.slots_at(i) == before.slots_at(i)
}

pub(super) open spec fn unchanged_slots<I:Observations + ?Sized>(before:&I, after:&I) -> bool {
    &&& carries_slots(before,after)
    &&& forall|i:int| before.history().len() <= i <= after.history().len() ==>
        #[trigger] after.slots_at(i) == current_slots(before)
}

// A temporary owner may occupy a free descriptor. All previous owners
// survive every operation, and the temporary slot is free on return.
pub(super) open spec fn restored_slots<I:Observations>(before:&I,after:&I) -> bool {
    &&& retains(before,after) && current_slots(after) == current_slots(before)
    &&& forall|i:int| before.history().len() <= i <= after.history().len() ==>
        current_slots(before).submap_of(#[trigger] after.slots_at(i))
}

pub(super) open spec fn allocated(before:Slots, after:Slots, call:Call, reply:Reply) -> bool {
    match reply {
        Reply::Opened(fd) => {
            let slot = after[fd as u32];
            &&& fd >= 0 && !has_slot(before,fd)
            &&& after == before.insert(fd as u32,slot)
            &&& slot.descriptor.close_on_exec == match call {
                Call::Memfd(_,_,flags) => flags & 1u32 != 0,
                _ => call->Open_3 & 0o2000000u32 != 0,
            }
            &&& forall|s:u32| #[trigger] before.contains_key(s) ==>
                before[s].descriptor.description != slot.descriptor.description
        },
        _ => after == before,
    }
}

pub(super) open spec fn borrowed(slots:Slots, fd:i32, description:int) -> bool {
    has_slot(slots,fd) && slots[fd as u32].descriptor.description == description
}

pub(super) proof fn new_open_is_distinct(
    before:Slots, after:Slots, call:Call, new_fd:i32, live_fd:i32, description:int,
)
    requires allocated(before,after,call,Reply::Opened(new_fd)), borrowed(before,live_fd,description),
    ensures new_fd != live_fd, after[new_fd as u32].descriptor.description != description,
{
    assert(before.contains_key(live_fd as u32));
}

pub(super) open spec fn duplicate_slots(
    before:Slots, after:Slots, source:i32, minimum:i32, cloexec:bool, raw:i64,
) -> bool {
    if raw < 0 { after == before } else {
        let copy = raw as u32;
        let borrowed = before[source as u32];
        &&& raw >= minimum && before.contains_key(source as u32) && !before.contains_key(copy)
        &&& after == before.insert(copy,Slot {
            descriptor: Descriptor { close_on_exec: cloexec, ..borrowed.descriptor }, ..borrowed
        })
    }
}

pub(super) open spec fn released(before:Slots, after:Slots, fd:i32, reply:Reply) -> bool {
    if has_slot(before,fd) {
        after == before.remove(fd as u32) && reply != Reply::Error(9)
    } else {
        after == before && reply == Reply::Error(9)
    }
}

pub(super) open spec fn carrying_close<I:Observations + ?Sized>(before:&I, after:&I, fd:i32, reply:Reply) -> bool {
    carries_slots(before,after) && released(current_slots(before),current_slots(after),fd,reply)
}

pub(super) open spec fn opening<I:Observations + ?Sized>(before:&I, after:&I, call:Call, reply:Reply) -> bool {
    &&& carries_slots(before,after)
    &&& forall|i:int| before.history().len() <= i < after.history().len() ==>
        #[trigger] after.slots_at(i) == current_slots(before)
    &&& allocated(current_slots(before),current_slots(after),call,reply)
}

pub(super) open spec fn retains<I:Observations + ?Sized>(before:&I, after:&I)->bool {
    before.history().is_prefix_of(after.history()) && carries_slots(before,after)
}

pub(super) open spec fn unchanged_history<I:Observations + ?Sized>(before:&I, after:&I)->bool {
    before.history()==after.history() && carries_slots(before,after)
}

pub(super) proof fn retain<I:Observations>(before:&I, step:&I, after:&I)
    requires retains(before,step), retains(step,after),
    ensures retains(before,after),
{
    carry_slots(before,step,after);
    assert(after.history().take(before.history().len() as int) =~= before.history());
}

pub(super) proof fn carry_slots<I:Observations>(before:&I, during:&I, after:&I)
    requires carries_slots(before,during), carries_slots(during,after),
        before.history().len() <= during.history().len(),
    ensures carries_slots(before,after),
{}

pub(super) proof fn frame_slots<I:Observations>(before:&I, during:&I, after:&I)
    requires unchanged_slots(before,during), unchanged_slots(during,after),
        before.history().len() <= during.history().len() <= after.history().len(),
    ensures unchanged_slots(before,after),
{
    carry_slots(before,during,after);
    assert forall|i:int| before.history().len() <= i <= after.history().len()
        implies #[trigger] after.slots_at(i) == current_slots(before) by {
        if i <= during.history().len() {
            assert(after.slots_at(i) == during.slots_at(i));
        } else {
            assert(after.slots_at(i) == current_slots(during));
        }
    }
}

pub(super) trait Linux: Observations + Sized {
    fn open(&mut self, opcode: u32, start: Option<i32>, path: &[u8], flags: u32, mode: u32)
        -> (r: i64)
        ensures -4095 <= r <= i32::MAX,
            retry_attempt(old(self),final(self),Call::Open(opcode,start,path@,flags,mode),fd_word(r)),
            opening(old(self),final(self),Call::Open(opcode,start,path@,flags,mode),fd_word(r));
    fn rename(&mut self, opcode: u32, start: i32, path: &[u8], parent: i32, name: &[u8], flags: Option<u32>)
        -> (r: i64)
        ensures -4095 <= r <= 0,
            final(self).history() == old(self).history().push(
                (Call::Rename(opcode,start,path@,parent,name@,flags),unit_word(r))),
            unchanged_slots(old(self),final(self));
    fn fsync(&mut self, opcode: u32, fd: i32) -> (r: i64)
        ensures -4095 <= r <= 0,
            retry_attempt(old(self),final(self),Call::Sync(opcode,fd),unit_word(r)),
            unchanged_slots(old(self),final(self));
}

pub(super) proof fn extend_opening<I:Observations>(before:&I, during:&I, after:&I, call:Call, reply:Reply)
    requires unchanged_slots(before,during), opening(during,after,call,reply),
        before.history().len() <= during.history().len(), after.history().len() == during.history().len()+1,
    ensures opening(before,after,call,reply),
        reply == Reply::Error(4) ==> unchanged_slots(before,after),
{
    carry_slots(before,during,after);
    assert forall|i:int| before.history().len() <= i < after.history().len()
        implies #[trigger] after.slots_at(i) == current_slots(before) by {
        assert(after.slots_at(i) == during.slots_at(i));
    }
}

pub(super) open spec fn retry_attempt<I:Observations>(before:&I, after:&I, call:Call, reply:Reply) -> bool {
    &&& after.history() == before.history().push((call,reply))
    &&& reply == Reply::Error(4) ==> after.interruptions_left(call) < before.interruptions_left(call)
}

pub(super) open spec fn interrupted(call: Call, start: Seq<(Call,Reply)>, seen: Seq<(Call,Reply)>) -> bool {
    &&& start.is_prefix_of(seen)
    &&& forall|i: int| start.len() <= i < seen.len() ==> #[trigger] seen[i] == (call,Reply::Error(4))
}

pub(super) open spec fn finished(call: Call, start: Seq<(Call,Reply)>, seen: Seq<(Call,Reply)>, reply: Reply) -> bool {
    &&& seen.len() > start.len()
    &&& interrupted(call,start,seen.drop_last())
    &&& seen.last() == (call,reply)
    &&& reply != Reply::Error(4)
}

pub(super) proof fn extend(call: Call, start: Seq<(Call,Reply)>, prior: Seq<(Call,Reply)>, reply: Reply)
    requires interrupted(call,start,prior),
    ensures if reply == Reply::Error(4) {
        interrupted(call,start,prior.push((call,reply)))
    } else { finished(call,start,prior.push((call,reply)),reply) },
{
    let end = prior.push((call,reply));
    assert(end.drop_last() =~= prior);
    if reply == Reply::Error(4) {
        assert forall|i:int| start.len() <= i < end.len()
            implies #[trigger] end[i] == (call,Reply::Error(4)) by {
            if i < prior.len() { assert(end[i] == prior[i]); }
        }
    }
}

pub(super) open spec fn open_call(abi: Abi, path: Seq<u8>, flags: u32, mode: u32) -> Call {
    match abi {
        Abi::Arm => Call::Open(56,Some(-100i32),path,flags | 0o400000,mode),
        Abi::X86 => Call::Open(2,None,path,flags | 0o100000,mode),
    }
}

pub(super) open spec fn directory(abi: Abi, path: Seq<u8>) -> Call {
    match abi {
        Abi::Arm => Call::Open(56,Some(-100i32),path,0o2444000,0),
        Abi::X86 => Call::Open(2,None,path,0o2304000,0),
    }
}

pub(super) open spec fn rename_call(abi: Abi, start:i32, source: Seq<u8>, fd:i32, name:Seq<u8>, flags:Option<u32>) -> Call {
    let opcode = match (abi,flags is Some) {
        (Abi::Arm,false) => 38, (Abi::Arm,true) => 276,
        (Abi::X86,false) => 264, (Abi::X86,true) => 316,
    };
    Call::Rename(opcode,start,source,fd,name,flags)
}

pub(super) open spec fn sync_call(abi: Abi, fd:i32) -> Call {
    Call::Sync(match abi { Abi::Arm => 82, Abi::X86 => 74 },fd)
}

fn open_flags(abi:Abi) -> (r:(u32,u32,u32,u32,u32))
    ensures r.0 == 0, r.1 == 0o4000, r.2 == 0o2000000,
        r.3 == (if abi is Arm { 0o40000u32 } else { 0o200000u32 }),
        r.4 == (if abi is Arm { 0o400000u32 } else { 0o100000u32 }),
{
    match abi {
        Abi::Arm => (arm::O_RDONLY,arm::O_NONBLOCK,arm::O_CLOEXEC,arm::O_DIRECTORY,arm::O_LARGEFILE),
        Abi::X86 => (x86::O_RDONLY,x86::O_NONBLOCK,x86::O_CLOEXEC,x86::O_DIRECTORY,x86::O_LARGEFILE),
    }
}

pub(super) struct OpenRequest<'a> {
    pub(super) opcode: u32,
    pub(super) start: Option<i32>,
    pub(super) path: &'a [u8],
    pub(super) flags: u32,
    pub(super) mode: u32,
}

impl OpenRequest<'_> {
    pub(super) open spec fn call(self) -> Call {
        Call::Open(self.opcode,self.start,self.path@,self.flags,self.mode)
    }
}

fn at_open(path: &[u8], flags:u32, mode:u32) -> (r:OpenRequest<'_>)
    ensures r.call() == open_call(Abi::Arm,path@,flags,mode),
{
    let (_,_,_,_,large) = open_flags(Abi::Arm);
    pinned!("linux-openat.rs")
}

fn linux_open(abi:Abi, path:&[u8], flags:u32, mode:u32) -> (r:OpenRequest<'_>)
    ensures r.call() == open_call(abi,path@,flags,mode),
{
    let (_,_,_,_,large) = open_flags(abi);
    assert(((flags | large) | large) == (flags | large)) by (bit_vector);
    pinned!("linux-open.rs")
}

pub(super) fn open_request(abi:Abi, path:&[u8], flags:u32, mode:u32) -> (r:OpenRequest<'_>)
    ensures r.call() == open_call(abi,path@,flags,mode),
{
    pinned!("rustix-open.rs")
}

pub(super) fn try_open<I:Linux>(io:&mut I, abi:Abi, path:&[u8], flags:u32, mode:u32)
    -> (r:Result<i32,i32>)
    requires !path@.contains(0u8),
    ensures retry_attempt(old(io),final(io),open_call(abi,path@,flags,mode),fd_reply(r)),
        opening(old(io),final(io),open_call(abi,path@,flags,mode),fd_reply(r)),
{
    let request = open_request(abi,path,flags,mode);
    owned_fd(io.open(request.opcode,request.start,request.path,request.flags,request.mode))
}

#[verifier::loop_isolation(false)]
fn retry_open<I:Linux>(io:&mut I, abi:Abi, path:&[u8], flags:u32, mode:u32)
    -> (r:Result<i32,i32>)
    requires !path@.contains(0u8),
    ensures finished(open_call(abi,path@,flags,mode),old(io).history(),final(io).history(),fd_reply(r)),
        opening(old(io),final(io),open_call(abi,path@,flags,mode),fd_reply(r)),
{
    let ghost baseline = *io;
    let ghost start = io.history();
    let ghost call = open_call(abi,path@,flags,mode);
    pinned!("retry-open.rs")
}

pub(super) fn from_owned_fd(fd:i32) -> (r:File)
    ensures r.descriptor == fd,
{
    pinned!("owned-file.rs")
}

pub(super) fn open_nonblocking<I:Linux>(io:&mut I, abi:Abi, path:&[u8], flags:u32) -> (r:Result<File,i32>)
    requires !path@.contains(0u8),
    ensures finished(open_call(abi,path@,flags | 0o2004000u32,0),old(io).history(),final(io).history(),match r {
        Ok(file) => Reply::Opened(file.descriptor), Err(e) => Reply::Error(e),
    }),
        opening(old(io),final(io),open_call(abi,path@,flags | 0o2004000u32,0),match r {
            Ok(file) => Reply::Opened(file.descriptor), Err(e) => Reply::Error(e),
        }),
{
    let (_,nonblock,cloexec,_,_) = open_flags(abi);
    assert(((flags | 0o4000u32) | 0o2000000u32) == (flags | 0o2004000u32)) by (bit_vector);
    pinned!("nonblocking.rs")
}

pub(super) fn parent<I:Linux>(io:&mut I, abi:Abi, directory_path:&[u8]) -> (r:Result<File,i32>)
    requires !directory_path@.contains(0u8),
    ensures finished(directory(abi,directory_path@),old(io).history(),final(io).history(),match r {
        Ok(file) => Reply::Opened(file.descriptor), Err(e) => Reply::Error(e),
    }),
        opening(old(io),final(io),directory(abi,directory_path@),match r {
            Ok(file) => Reply::Opened(file.descriptor), Err(e) => Reply::Error(e),
        }),
{
    let (rdonly,_,_,directory,_) = open_flags(abi);
    assert((0u32 | directory) == directory) by (bit_vector);
    assert((0o40000u32 | 0o2004000u32 | 0o400000u32) == 0o2444000u32) by (bit_vector);
    assert((0o200000u32 | 0o2004000u32 | 0o100000u32) == 0o2304000u32) by (bit_vector);
    pinned!("parent.rs")
}

pub(super) fn architecture(target:Target) -> (r:Abi)
    ensures r == target.abi(),
{
    match target { Target::Gnu(abi) | Target::Musl(abi) => abi }
}

fn fsync_attempt<I:Linux>(io:&mut I, target:Target, fd:i32) -> (r:Result<(),i32>)
    ensures retry_attempt(old(io),final(io),sync_call(target.abi(),fd),unit_reply(r)),
        unchanged_slots(old(io),final(io)),
{
    let opcode = match architecture(target) { Abi::Arm => arm::__NR_FSYNC, Abi::X86 => x86::__NR_FSYNC };
    match target {
        Target::Gnu(_) => {
            let raw = pinned!("gnu-fsync.rs");
            let (value,error) = gnu_return(raw);
            if value == -1 { Err(error) } else { Ok(()) }
        },
        Target::Musl(_) => {
            let raw = pinned!("musl-fsync.rs");
            std_unit(raw)
        },
    }
}

#[verifier::loop_isolation(false)]
fn cvt_r<I:Linux>(io:&mut I, target:Target, fd:i32) -> (r:Result<(),i32>)
    ensures finished(sync_call(target.abi(),fd),old(io).history(),final(io).history(),unit_reply(r)),
        unchanged_slots(old(io),final(io)),
{
    let ghost baseline = *io;
    let ghost start = io.history();
    let ghost call = sync_call(target.abi(),fd);
    pinned!("std-retry.rs")
}

fn std_fsync<I:Linux>(io:&mut I, target:Target, file:&File) -> (r:Result<(),i32>)
    ensures finished(sync_call(target.abi(),file.descriptor),old(io).history(),final(io).history(),unit_reply(r)),
        unchanged_slots(old(io),final(io)),
{
    pinned!("std-fsync.rs")
}

fn sync_all<I:Linux>(io:&mut I, target:Target, file:&File) -> (r:Result<(),i32>)
    ensures finished(sync_call(target.abi(),file.descriptor),old(io).history(),final(io).history(),unit_reply(r)),
        unchanged_slots(old(io),final(io)),
{
    pinned!("sync-all.rs")
}

pub(super) fn sync<I:Linux>(io:&mut I, target:Target, file:&File) -> (r:Result<(),i32>)
    ensures finished(sync_call(target.abi(),file.descriptor),old(io).history(),final(io).history(),unit_reply(r)),
        unchanged_slots(old(io),final(io)),
{
    pinned!("adapter-sync.rs")
}


fn linux_rename<I:Linux>(io:&mut I, abi:Abi, old_dirfd:i32, old_path:&[u8], new_dirfd:i32, new_path:&[u8])
    -> (r:Result<(),i32>)
    ensures final(io).history() == old(io).history().push(
        (rename_call(abi,old_dirfd,old_path@,new_dirfd,new_path@,None),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    let opcode = match abi { Abi::Arm => arm::__NR_RENAMEAT, Abi::X86 => x86::__NR_RENAMEAT };
    let raw = pinned!("linux-rename.rs");
    rustix_unit(raw)
}

fn linux_exclusive<I:Linux>(io:&mut I, abi:Abi, old_dirfd:i32, old_path:&[u8],
    new_dirfd:i32, new_path:&[u8], flags:u32) -> (r:Result<(),i32>)
    ensures final(io).history() == old(io).history().push(
        (rename_call(abi,old_dirfd,old_path@,new_dirfd,new_path@,Some(flags)),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    let opcode = match abi { Abi::Arm => arm::__NR_RENAMEAT2, Abi::X86 => x86::__NR_RENAMEAT2 };
    let raw = pinned!("linux-exclusive.rs");
    rustix_unit(raw)
}

fn renameat<I:Linux>(io:&mut I, abi:Abi, old_dirfd:i32, old_path:&[u8], new_dirfd:&File, new_path:&[u8])
    -> (r:Result<(),i32>)
    requires !old_path@.contains(0u8), !new_path@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (rename_call(abi,old_dirfd,old_path@,new_dirfd.descriptor,new_path@,None),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    pinned!("rustix-rename.rs")
}

fn renameat_with<I:Linux>(io:&mut I, abi:Abi, old_dirfd:i32, old_path:&[u8],
    new_dirfd:&File, new_path:&[u8], flags:u32) -> (r:Result<(),i32>)
    requires !old_path@.contains(0u8), !new_path@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (rename_call(abi,old_dirfd,old_path@,new_dirfd.descriptor,new_path@,Some(flags)),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    pinned!("rustix-exclusive.rs")
}

pub(super) fn rename<I:Linux>(io:&mut I, abi:Abi, from:&[u8], parent:&File, name:&[u8], exclusive:bool)
    -> (r:Result<(),i32>)
    requires !from@.contains(0u8), !name@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (rename_call(abi,-100i32,from@,parent.descriptor,name@,if exclusive {Some(1)} else {None}),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    let (cwd,noreplace) = match abi {
        Abi::Arm => (arm::AT_FDCWD,arm::RENAME_NOREPLACE),
        Abi::X86 => (x86::AT_FDCWD,x86::RENAME_NOREPLACE),
    };
    pinned!("adapter-rename.rs")
}

}
