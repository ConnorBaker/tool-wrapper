//! Refine staged response ownership at the pinned Rustix/std handoff.

use crate::artifact_exact_write::{Error, completed, pwrite};
use crate::inheritance::{self, Calls, Descriptor, DescriptorFlags, DescriptorTable, Table};
use crate::installed_open::{self as installed, label};
use crate::native_commit::{self, Call, Observations, carries_slots, current_slots, unit_word};
use crate::native_direct_output::PathIo;
use crate::native_directory;
use crate::native_invocation::Running;
use crate::native_wait::Error as ProcessError;
use crate::response_diagnostic::{Category, literal};
use crate::staged::{self, OpenFile, StoreError, StoreOperation};
use crate::std_wait::io_errno;
use std::{ffi::CStr, fs::File, io};
use vstd::prelude::*;

verus! {
const F_DUPFD_CLOEXEC: u32 = 1030;

#[cfg(target_arch = "aarch64")]
pub(super) const LINUX_FCNTL: u32 = 25;
#[cfg(target_arch = "x86_64")]
pub(super) const LINUX_FCNTL: u32 = 72;

// A successful Rustix allocation transfers the live slot. A refused
// allocation carries the kernel's errno into the public I/O adapter.
pub(super) open spec fn opened<F:OpenFile>(r:Result<F,i32>) -> bool {
    match r {
        Ok(file) => file.slot() <= i32::MAX,
        Err(errno) => 1 <= errno <= 4095,
    }
}

pub(super) open spec fn slot_word<F:OpenFile>(r:Result<F,i32>) -> i64 {
    match r {
        Ok(file) => file.slot() as i64,
        Err(errno) => -(errno as int) as i64,
    }
}

pub(super) open spec fn descriptor_table<K:Observations + ?Sized>(io:&K) -> DescriptorTable {
    native_directory::descriptors(current_slots(io))
}

pub(super) trait Fcntl<F: OpenFile>: Observations {
    type DuplicateFrame;
    spec fn duplicate_frame(&self) -> Self::DuplicateFrame;

    fn fcntl(&mut self, nr:u32, fd:&F, cmd:u32, min:i32) -> (r:Result<F,i32>)
        requires nr == LINUX_FCNTL, cmd == 1030, min == 3,
        ensures opened(r),
            r matches Ok(copy) ==> staged::duplicate_of(fd,&copy)
                && fd.slot() <= i32::MAX
                && inheritance::first_vacancy(descriptor_table(old(self)),min as u32,copy.slot())
                && native_commit::borrowed(current_slots(old(self)),fd.slot() as i32,fd.description()),
            final(self).duplicate_frame() == old(self).duplicate_frame(),
            final(self).history() == old(self).history().push((
                Call::Duplicate(nr,fd.slot() as i32,cmd,min), copy_reply(r))),
            carries_slots(old(self),final(self)),
            native_commit::duplicate_slots(current_slots(old(self)),current_slots(final(self)),
                fd.slot() as i32,min,true,slot_word(r));
}

// Rustix returns a kernel errno on allocation failure. Check the actual
// public error against that reply, including the Linux errno range.
pub(super) open spec fn fd_error(e: io::Error) -> bool {
    io_errno(&e) matches Some(n) && 1<=n<=4095
}

pub(super) open spec fn write_error(e:Error,source:io::Error) -> bool {
    match e {
        Error::Os(n) => n!=crate::transfers::libc::EINTR && io_errno(&source)==Some(n),
        Error::WriteZero => literal(source,Category::WriteZero,false,b"failed to write whole buffer"@),
        Error::Other(_) => false,
    }
}

// The descriptor calls made after the last callback are fixed by the
// reported operation. Positioned writes have their own per-file history.
pub(super) proof fn failed<K:PathIo>(start:&K, end:&K,
    name:&CStr, image:Option<Seq<u8>>, failure:StoreError)
    requires staged::store_error(start,end,name,image,failure),
    ensures descriptor_table(end)==descriptor_table(start), native_commit::restored_slots(start,end), ({
        let log=end.history();
        let i=start.history().len() as int;
        let e=failure.source;
        let rejected=native_commit::Reply::Error(io_errno(&e)->Some_0);
        &&& start.history().is_prefix_of(log) && log.len()>i
        &&& log[i].0==native_commit::memfd_call(crate::native_task::HOST,label(name))
        &&& if failure.operation is Create {
            fd_error(e) && log.len()==i+1 && log[i].1==rejected
        } else {
            log[i].1 matches native_commit::Reply::Opened(fd) && fd>=0
            && crate::command_drop::attempted(end,i as nat,0,fd as u32)
            && if failure.operation is Duplicate {
                &&& fd_error(e) && (image is Some ==> fd<3)
                &&& log.len()==i+3 && log[i+1]==(copy_call(fd as u32),rejected)
            } else {
                &&& image matches Some(bytes) && bytes.len()>0 && log.len()==i+2
                &&& match io_errno(&e) {
                    Some(n)=> n!=crate::transfers::libc::EINTR,
                    None=> write_error(Error::WriteZero,e),
                }
            }
        }
    }),
{
    assert(current_slots(end) =~= current_slots(start));
}

// A staged argument preserves each earlier slot at each observation.
// A reserved writer adds a second binding to the same description.
pub(super) open spec fn appended<K:Observations>(
    before:&K,after:&K,owner:u32,writer:Option<u32>,
) -> bool {
    let prior=current_slots(before);
    let end=current_slots(after);
    let slot=end[owner];
    let both=match writer { None=>prior, Some(fd)=>prior.insert(fd,slot) };
    &&& native_commit::retains(before,after)
    &&& end==both.insert(owner,slot) && slot.directory is None
    &&& forall|i:int| before.history().len()<=i<=after.history().len() ==>
        prior.submap_of(#[trigger] after.slots_at(i))
}

// The descriptor and open description always come from the installed File.
// Its registration snapshot supplies only the private file's stream state.
#[verus::trusted]
pub struct Snapshot {
    pub image:Seq<u8>,
    pub offset:int,
    pub cloexec:bool,
    pub buffered:bool,
    pub calls:Seq<pwrite::RawCall>,
    pub errno_reads:nat,
}

#[verus::trusted]
pub uninterp spec fn snapshot<T>(file:&T)->Snapshot;

#[verus::trusted(spec)]
pub(crate) open spec fn fresh<T>(file:&T)->bool {
    let s=snapshot(file);
    s.image.len()==0 && s.offset==0 && s.cloexec && s.buffered
}

impl pwrite::Kernel for File {
    type WriteFrame=();
    open spec fn write_frame(&self)->() { () }
    open spec fn buffered(&self)->bool { snapshot(self).buffered }
    open spec fn calls(&self)->Seq<pwrite::RawCall> { snapshot(self).calls }
    open spec fn errno_reads(&self)->nat { snapshot(self).errno_reads }
}

#[verus::trusted(spec)]
pub(crate) open spec fn write_result(r:io::Result<()>)->Result<(),Error> {
    match r {
        Ok(())=>Ok(()),
        Err(e)=>match io_errno(&e) { Some(n)=>Err(Error::Os(n)), None=>Err(Error::WriteZero) },
    }
}

pub(super) open spec fn copy_call(slot:u32) -> Call {
    Call::Duplicate(LINUX_FCNTL,slot as i32,1030,3)
}

pub(super) open spec fn copy_reply<F:OpenFile>(reply:Result<F,i32>) -> native_commit::Reply {
    match reply {
        Ok(file) => native_commit::Reply::Opened(file.slot() as i32),
        Err(errno) => native_commit::Reply::Error(errno),
    }
}

// Keep the complete Linux slot, including any caller-owned directory
// binding hidden by the public descriptor table.
pub(super) open spec fn copy_slots<K:Observations,F:OpenFile,E>(
    before:&K,after:&K,file:&F,r:Result<F,E>,
) -> bool {
    match r {
        Err(_) => current_slots(after)==current_slots(before),
        Ok(copy) => native_commit::duplicate_slots(current_slots(before),current_slots(after),
            file.slot() as i32,3,true,copy.slot() as i64),
    }
}

pub(super) fn above_stdio<F: OpenFile,K: Fcntl<F>>(io: &mut K, file:&F) -> (r: Result<F,i32>)
    ensures r matches Ok(copy) ==> staged::duplicate_of(file,&copy),
        r matches Err(e) ==> 1 <= e <= 4095,
        final(io).duplicate_frame() == old(io).duplicate_frame(),
        native_commit::retains(old(io),final(io)),
        final(io).history() == old(io).history().push((
            copy_call(file.slot()),copy_reply(r))),
        copy_slots(old(io),final(io),file,r),
        inheritance::duplicated_table(descriptor_table(old(io)),descriptor_table(final(io)),file,r),
{
    let r = io.fcntl(LINUX_FCNTL,file,F_DUPFD_CLOEXEC,3);
    proof {
        if let Ok(copy) = &r {
            let prior = descriptor_table(old(io));
            let entry = Descriptor { description: file.description(), close_on_exec: true };
            assert(descriptor_table(io) =~= prior.insert(copy.slot(),entry));
        }
        assert(io.history().take(old(io).history().len() as int) =~= old(io).history());
    }
    r
}

const F_SETFD: u32 = 2;

struct FdFlags;

impl FdFlags {
    const CLOEXEC: u32 = 1;
    fn empty() -> (r: u32)
        ensures r == 0,
    { 0 }
}

// Project a descriptor pass from the native events between its entry and return.
type FlagObservation = (Call,native_commit::Reply);

pub(super) open spec fn flags(events:Seq<FlagObservation>) -> Calls<ProcessError> {
    events.map_values(|entry:FlagObservation| (entry.0->SetFlags_1 as u32,
        match entry.1 { native_commit::Reply::Error(e) => Err(ProcessError::Os(e)), _ => Ok(()) }))
}

pub(super) closed spec fn outcome(raw: i64) -> Result<(),ProcessError> {
    if raw == 0 { Ok(()) } else { Err(ProcessError::Os((-raw) as i32)) }
}

pub(super) trait SetFd<F: OpenFile>: Table + Running + Observations {
    type FlagFrame;
    spec fn flag_frame(&self) -> Self::FlagFrame;

    fn setfd(&mut self, number: u32, fd: &F, command: u32, flags: u32) -> (raw: i64)
        requires number == LINUX_FCNTL, command == 2, flags <= 1,
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((
                Call::SetFlags(number,fd.slot() as i32,flags as u64),unit_word(raw))),
            carries_slots(old(self),final(self)),
            raw == 0 ==> native_commit::borrowed(current_slots(old(self)),fd.slot() as i32,fd.description()),
            current_slots(final(self)) == native_directory::with_cloexec(
                current_slots(old(self)),fd.slot() as i32,flags != 0,raw),
            final(self).pid() == old(self).pid(),
            final(self).flag_frame() == old(self).flag_frame(),
            raw == 0 ==> old(self).table().contains_key(fd.slot())
                && old(self).table()[fd.slot()].description == fd.description(),
            final(self).table() == inheritance::set_bit(old(self).table(),fd.slot(),flags != 0,outcome(raw)),
        no_unwind;
}

pub(super) struct LinuxFlags<K: SetFd<F>, F: OpenFile>(pub(super) K, pub(super) Ghost<F>);

impl<K: SetFd<F>, F: OpenFile> LinuxFlags<K,F> {
    pub(super) fn new(kernel: K) -> (r: Self)
        ensures r.0 == kernel,
    {
        LinuxFlags(kernel,Ghost(arbitrary()))
    }

    pub(super) proof fn errors_are_os(&self)
        ensures forall|i:int| 0 <= i < self.calls().len() ==>
            ((#[trigger] self.calls()[i]).1 matches Err(error) ==> error is Os),
    {}
}

impl<K: SetFd<F>, F: OpenFile> LinuxFlags<K,F> {
    fn set_fd(&mut self, fd: &F, flags: u32) -> (r: Result<(),ProcessError>)
        requires flags <= 1,
        ensures native_commit::retains(&old(self).0,&final(self).0),
            final(self).calls() == old(self).calls().push((fd.slot(),r)),
            final(self).0.pid() == old(self).0.pid(),
            final(self).0.flag_frame() == old(self).0.flag_frame(),
            final(self).0.history() == old(self).0.history().push((
                Call::SetFlags(LINUX_FCNTL,fd.slot() as i32,flags as u64),
                match r { Ok(_) => native_commit::Reply::Done, Err(e) => native_commit::Reply::Error(e->Os_0) })),
            r matches Err(e) ==> e is Os,
            r is Ok ==> old(self).0.table().contains_key(fd.slot())
                && old(self).0.table()[fd.slot()].description == fd.description(),
            final(self).0.table() == inheritance::set_bit(old(self).0.table(),fd.slot(),flags != 0,r),
    {
        let raw = self.0.setfd(LINUX_FCNTL,fd,F_SETFD,flags);
        proof {
            broadcast use Seq::lemma_push_map_commute;
            let slot = fd.slot();
            assert(slot as i32 as u32 == slot) by (bit_vector);
            assert(self.0.history().last().0 == Call::SetFlags(LINUX_FCNTL,slot as i32,flags as u64));
        }
        if raw == 0 {
            Ok(())
        } else {
            Err(ProcessError::Os(native_commit::errno(raw)))
        }
    }
}

impl<K: SetFd<F>, F: OpenFile> DescriptorFlags for LinuxFlags<K,F> {
    type File = F;
    type Error = ProcessError;
    type Frame = (i32,K::FlagFrame);
    type Actor = K;
    open spec fn actor(&self) -> K { self.0 }
    open spec fn frame(&self) -> Self::Frame { (self.0.pid(),self.0.flag_frame()) }
    open spec fn table(&self) -> DescriptorTable { self.0.table() }
    open spec fn calls(&self) -> Calls<ProcessError> {
        flags(self.0.history())
    }

    fn set(&mut self, file: &F, close: bool) -> Result<(),ProcessError> {
        let flags = if close { FdFlags::CLOEXEC } else { FdFlags::empty() };
        self.set_fd(file,flags)
    }
}

// The installed ABI takes i32. Registration uses the decimal u32 spelling.
pub(super) proof fn slot_number(file:&File)
    ensures installed::slot(file)==file.slot() as i32,
{
    let fd=installed::slot(file);
    assert(fd as u32 as i32==fd) by (bit_vector);
}

// Each result below comes from the installed operation on the caller's
// descriptor history, including the original error on failure.
pub(super) open spec fn created<K:PathIo>(before:&K,after:&K,name:&CStr,r:io::Result<File>) -> bool {
    let call=native_commit::memfd_call(crate::native_task::HOST,label(name));
    let reply=installed::open_reply(installed::convert(r));
    let prior=descriptor_table(before);
    &&& native_commit::retains(before,after)
    &&& after.history()==before.history().push((call,reply))
    &&& native_commit::opening(before,after,call,reply)
    &&& match r {
        Err(e) => fd_error(e) && descriptor_table(after)==prior,
        Ok(file) => {
            &&& fresh(&file) && installed::slot(&file)>=0 && !prior.contains_key(file.slot())
            &&& current_slots(after)[file.slot()].directory is None
            &&& descriptor_table(after)==prior.insert(file.slot(),Descriptor { description:file.description(),close_on_exec:true })
            &&& forall|s:u32| prior.contains_key(s) ==> (#[trigger] prior[s]).description!=file.description()
        },
    }
}

pub(super) open spec fn copied<K:PathIo>(before:&K,after:&K,file:&File,r:io::Result<File>) -> bool {
    &&& native_commit::retains(before,after)
    &&& copy_slots(before,after,file,r)
    &&& r matches Err(e) ==> fd_error(e)
    &&& after.history() == before.history().push((copy_call(file.slot()),installed::open_reply(installed::convert(r))))
    &&& inheritance::duplicated_table(descriptor_table(before),descriptor_table(after),file,r)
    &&& r matches Ok(copy) ==> staged::duplicate_of(file,&copy)
}

pub(super) open spec fn closed<K:PathIo>(before:&K,after:&K,file:File) -> bool {
    &&& crate::command_drop::closed_owner(before,after,file.slot(),file.description())
    &&& descriptor_table(after) == descriptor_table(before).remove(file.slot())
}

pub(super) open spec fn written(prior:File,file:File,contents:Seq<u8>,r:io::Result<()>) -> bool {
    &&& completed(&prior,&file,0,contents,write_result(r))
    &&& match r {
        Ok(()) => file.bytes()==contents,
        Err(e) => file.bytes().is_prefix_of(contents) && file.bytes().len()<contents.len()
            && write_error(write_result(r)->Err_0,e),
    }
}

}
