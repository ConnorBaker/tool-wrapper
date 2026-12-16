//! Refine publication's directory, rename and durability effects to Linux.

use crate::{
    inheritance::Descriptor,
    native_directory::{Slot, Slots, has_slot},
    native_fcntl::Target,
    native_metadata::Stat,
};
use vstd::prelude::*;

// Linux UAPI values. The native syscall fixtures observe the selected platform binding.
pub(super) mod arm {
    vstd::prelude::verus! {
        pub const AT_FDCWD:i32 = -100;
        pub const O_RDONLY:u32 = 0;
        pub const O_RDWR:u32 = 2;
        pub const O_NOCTTY:u32 = 256;
        pub const O_NONBLOCK:u32 = 2048;
        pub const O_DIRECTORY:u32 = 16384;
        pub const O_NOFOLLOW:u32 = 32768;
        pub const O_LARGEFILE:u32 = 131072;
        pub const O_CLOEXEC:u32 = 524288;
        pub const AT_SYMLINK_NOFOLLOW:u32 = 256;
        pub const RENAME_NOREPLACE:u32 = 1;
        pub const S_IFMT:u32 = 61440;
        pub const S_IFREG:u32 = 32768;
        pub const __NR_FCNTL:u32 = 25;
        pub const __NR_UNLINKAT:u32 = 35;
        pub const __NR_RENAMEAT:u32 = 38;
        pub const __NR_OPENAT:u32 = 56;
        pub const __NR_CLOSE:u32 = 57;
        pub const __NR_NEWFSTATAT:u32 = 79;
        pub const __NR_FSTAT:u32 = 80;
        pub const __NR_FSYNC:u32 = 82;
        pub const __NR_RENAMEAT2:u32 = 276;
    }
}
pub(super) mod x86 {
    vstd::prelude::verus! {
        pub const AT_FDCWD:i32 = -100;
        pub const O_RDONLY:u32 = 0;
        pub const O_RDWR:u32 = 2;
        pub const O_NOCTTY:u32 = 256;
        pub const O_NONBLOCK:u32 = 2048;
        pub const O_DIRECTORY:u32 = 65536;
        pub const O_NOFOLLOW:u32 = 131072;
        pub const O_LARGEFILE:u32 = 32768;
        pub const O_CLOEXEC:u32 = 524288;
        pub const AT_SYMLINK_NOFOLLOW:u32 = 256;
        pub const RENAME_NOREPLACE:u32 = 1;
        pub const S_IFMT:u32 = 61440;
        pub const S_IFREG:u32 = 32768;
        pub const __NR_FCNTL:u32 = 72;
        pub const __NR_UNLINKAT:u32 = 263;
        pub const __NR_RENAMEAT:u32 = 264;
        pub const __NR_OPENAT:u32 = 257;
        pub const __NR_CLOSE:u32 = 3;
        pub const __NR_NEWFSTATAT:u32 = 262;
        pub const __NR_FSTAT:u32 = 5;
        pub const __NR_FSYNC:u32 = 74;
        pub const __NR_RENAMEAT2:u32 = 316;
        pub const __NR_OPEN:u32 = 2;
    }
}

verus! {

#[derive(Clone, Copy)]
pub(super) enum Abi { Arm, X86 }

pub(super) struct File { pub(super) descriptor: i32 }

pub(super) enum Call {
    Open(u32, Option<i32>, Seq<u8>, u32, u32),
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
    no_unwind
{
    (-raw) as i32
}

pub(super) fn owned_fd(raw: i64) -> (r: Result<i32,i32>)
    requires -4095 <= raw <= i32::MAX,
    ensures r == if raw < 0 { Err((-(raw as int)) as i32) } else { Ok(raw as i32) },
        fd_reply(r) == fd_word(raw),
{
    if raw < 0 { Err(errno(raw)) } else { Ok(raw as i32) }
}

pub(super) fn rustix_unit(raw: i64) -> (r: Result<(),i32>)
    requires -4095 <= raw <= 0,
    ensures unit_reply(r) == unit_word(raw),
{
    if raw < 0 { Err(errno(raw)) } else { Ok(()) }
}

pub(super) fn musl_return(raw: i64) -> (r: (i32,i32))
    requires -4095 <= raw <= i32::MAX,
    ensures if raw < 0 { r == (-1i32,(-(raw as int)) as i32) } else { r.0 == raw },
    no_unwind
{
    if raw < 0 { (-1,errno(raw)) } else { (raw as i32,0) }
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
    // Rustix open through retry_on_intr. Each interruption repeats exactly
    // this request. A returned descriptor owns the newly allocated slot.
    fn open_retrying(&mut self,request:OpenRequest<'_>) -> (r:Result<i32,i32>)
        requires !request.path@.contains(0u8),
        ensures finished(request.call(),old(self).history(),final(self).history(),fd_reply(r)),
            opening(old(self),final(self),request.call(),fd_reply(r));
    fn rename(&mut self, opcode: u32, start: i32, path: &[u8], parent: i32, name: &[u8], flags: Option<u32>)
        -> (r: i64)
        ensures -4095 <= r <= 0,
            final(self).history() == old(self).history().push(
                (Call::Rename(opcode,start,path@,parent,name@,flags),unit_word(r))),
            unchanged_slots(old(self),final(self));
    // File::sync_all repeats fsync after EINTR on the same descriptor.
    fn sync_all(&mut self,target:Target,fd:i32) -> (r:Result<(),i32>)
        ensures finished(sync_call(target.abi(),fd),old(self).history(),final(self).history(),unit_reply(r)),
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

pub(super) fn open_request(abi:Abi, path:&[u8], flags:u32, mode:u32) -> (r:OpenRequest<'_>)
    ensures r.call() == open_call(abi,path@,flags,mode),
{
    let (_,_,_,_,large) = open_flags(abi);
    match abi {
        Abi::Arm => OpenRequest { opcode:arm::__NR_OPENAT, start:Some(arm::AT_FDCWD), path, flags:flags | large, mode },
        Abi::X86 => OpenRequest { opcode:x86::__NR_OPEN, start:None, path, flags:flags | large, mode },
    }
}

pub(super) fn from_owned_fd(descriptor:i32) -> (r:File)
    ensures r.descriptor == descriptor,
{
    File { descriptor }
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
    let request = open_request(abi,path,flags | nonblock | cloexec,0);
    match io.open_retrying(request) {
        Ok(descriptor) => Ok(from_owned_fd(descriptor)),
        Err(errno) => Err(errno),
    }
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
    open_nonblocking(io,abi,directory_path,rdonly | directory)
}

pub(super) fn architecture(target:Target) -> (r:Abi)
    ensures r == target.abi(),
{
    match target { Target::Gnu(abi) | Target::Musl(abi) => abi }
}

pub(super) fn sync<I:Linux>(io:&mut I, target:Target, file:&File) -> (r:Result<(),i32>)
    ensures finished(sync_call(target.abi(),file.descriptor),old(io).history(),final(io).history(),unit_reply(r)),
        unchanged_slots(old(io),final(io)),
{
    io.sync_all(target,file.descriptor)
}


pub(super) fn rename<I:Linux>(io:&mut I, abi:Abi, from:&[u8], parent:&File, name:&[u8], exclusive:bool)
    -> (r:Result<(),i32>)
    requires !from@.contains(0u8), !name@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (rename_call(abi,-100i32,from@,parent.descriptor,name@,if exclusive {Some(1)} else {None}),unit_reply(r))),
        unchanged_slots(old(io),final(io)),
{
    let (opcode,flags) = match (abi,exclusive) {
        (Abi::Arm,false) => (arm::__NR_RENAMEAT,None),
        (Abi::Arm,true) => (arm::__NR_RENAMEAT2,Some(arm::RENAME_NOREPLACE)),
        (Abi::X86,false) => (x86::__NR_RENAMEAT,None),
        (Abi::X86,true) => (x86::__NR_RENAMEAT2,Some(x86::RENAME_NOREPLACE)),
    };
    rustix_unit(io.rename(opcode,-100,from,parent.descriptor,name,flags))

}

}
