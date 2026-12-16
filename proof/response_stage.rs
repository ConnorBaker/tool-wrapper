//! Refine staged response ownership at the pinned Rustix/std handoff.

use crate::artifact_exact_write::{
    Error,
    pwrite::{self, Scoped, fill_file},
};
use crate::inheritance::{self, Calls, Descriptor, DescriptorFlags, DescriptorTable, Table};
use crate::native_commit::{self, Call, Observations, carries_slots, current_slots, unit_word};
use crate::native_directory;
use crate::native_invocation::Running;
use crate::native_wait::Error as ProcessError;
use crate::response_diagnostic::{Category, IoDiagnostic, Literal, literal};
use crate::response_input::response_open::{Namespace, Os};
use crate::staged::{self, Duplicate, OpenFile, Storage, StoreError, StoreOperation};
use vstd::prelude::*;

verus! {
const MFD_CLOEXEC: u32 = 1;
const F_DUPFD_CLOEXEC: u32 = 1030;

#[cfg(target_arch = "aarch64")]
pub(super) const LINUX_MEMFD: u32 = 279;
#[cfg(target_arch = "x86_64")]
pub(super) const LINUX_MEMFD: u32 = 319;
#[cfg(target_arch = "aarch64")]
pub(super) const LINUX_FCNTL: u32 = 25;
#[cfg(target_arch = "x86_64")]
pub(super) const LINUX_FCNTL: u32 = 72;

pub(super) trait Memfd: pwrite::Kernel {
    proof fn buffered_memfd(&self) ensures self.buffered();
}

// A successful Rustix allocation transfers the live slot. A refused
// allocation carries the kernel's errno into the public I/O adapter.
pub(super) open spec fn opened<F:OpenFile>(r:Result<F,Error>) -> bool {
    match r {
        Ok(file) => file.slot() <= i32::MAX,
        Err(Error::Os(errno)) => 1 <= errno <= 4095,
        Err(_) => false,
    }
}

pub(super) open spec fn slot_word<F:OpenFile>(r:Result<F,Error>) -> i64 {
    match r {
        Ok(file) => file.slot() as i64,
        Err(Error::Os(errno)) => (-errno) as i64,
        Err(_) => arbitrary(),
    }
}

pub(super) open spec fn descriptor_table<K:Observations + ?Sized>(io:&K) -> DescriptorTable {
    native_directory::descriptors(current_slots(io))
}

pub(super) trait Fcntl<F: OpenFile>: Observations {
    type DuplicateFrame;
    spec fn duplicate_frame(&self) -> Self::DuplicateFrame;
    spec fn duplicated(&self, nr:u32, fd:u32, cmd:u32, min:i32, r:Result<F,Error>) -> bool;

    fn fcntl(&mut self, nr:u32, fd:&F, cmd:u32, min:i32) -> (r:Result<F,Error>)
        requires nr == LINUX_FCNTL, cmd == 1030, min == 3,
        ensures opened(r), old(self).duplicated(nr,fd.slot(),cmd,min,r),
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

// Format-independent descriptor requests have two result forms. On
// failure Rustix preserves the kernel's errno in the standard I/O value.
pub(super) open spec fn os<N:Namespace>(e:Os<N>,n:i32) -> bool {
    e==N::os_error(n) && e.raw_errno()==Some(n)
}

pub(super) open spec fn fd_error<N:Namespace>(e:Os<N>) -> bool {
    let code=e.raw_errno();
    code matches Some(n) && 1<=n<=4095 && e==N::os_error(n)
}

pub(super) open spec fn raw<N:Namespace,T>(r:Result<T,Os<N>>)->Result<T,Error> {
    match r {
        Ok(file) => Ok(file),
        Err(e) => Err(Error::Os(e.raw_errno()->Some_0)),
    }
}

fn descriptor<N:Namespace,T>(reply:Result<T,Error>) -> (r:Result<T,Os<N>>)
    requires reply matches Err(error) ==> (error matches Error::Os(e) && 1<=e<=4095),
    ensures raw::<N,_>(r)==reply, r matches Err(e) ==> fd_error::<N>(e),
{
    match reply {
        Ok(file) => Ok(file),
        Err(Error::Os(errno)) => Err(N::from_raw_os_error(errno)),
        _ => { proof { assert(false); } verus_exec_expr! { unreachable!() } },
    }
}

pub(super) open spec fn write_error<K:Namespace>(e:Error,source:Os<K>) -> bool {
    match e {
        Error::Os(n) => n!=crate::transfers::libc::EINTR && os::<K>(source,n),
        Error::WriteZero => literal(source,Category::WriteZero,false,b"failed to write whole buffer"@),
        Error::Other(_) => false,
    }
}

// The descriptor calls made after the last callback are fixed by the
// reported operation. Positioned writes have their own per-file history.
pub(super) proof fn failed<K:Kernel>(start:&LinuxDescriptors<K>, end:&LinuxDescriptors<K>,
    name:&[u8], image:Option<Seq<u8>>, failure:StoreError<Os<K>>)
    requires staged::store_error(start,end,name,image,failure),
    ensures end.table()==start.table(), native_commit::restored_slots(&start.0,&end.0), ({
        let log=end.0.history();
        let i=start.0.history().len() as int;
        let e=failure.source;
        let rejected=native_commit::Reply::Error(e.raw_errno()->Some_0);
        &&& start.0.history().is_prefix_of(log) && log.len()>i
        &&& log[i].0==Call::Memfd(LINUX_MEMFD,name@,1)
        &&& if failure.operation is Create {
            fd_error::<K>(e) && log.len()==i+1 && log[i].1==rejected
        } else {
            log[i].1 matches native_commit::Reply::Opened(fd) && fd>=0
            && crate::command_drop::attempted(&end.0,i as nat,0,fd as u32)
            && if failure.operation is Duplicate {
                &&& fd_error::<K>(e) && (image is Some ==> fd<3)
                &&& log.len()==i+3 && log[i+1]==(copy_call(fd as u32),rejected)
            } else {
                &&& image matches Some(bytes) && bytes.len()>0 && log.len()==i+2
                &&& match e.raw_errno() {
                    Some(n)=> n!=crate::transfers::libc::EINTR && e==K::os_error(n),
                    None=> write_error::<K>(Error::WriteZero,e),
                }
            }
        }
    }),
{
    assert(current_slots(&end.0) =~= current_slots(&start.0));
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

pub(super) trait Kernel: Namespace + Sized + Fcntl<Scoped<Self::File>, DuplicateFrame=Seq<(u32,int)>> {
    type File: Memfd;
    fn memfd(&mut self, nr:u32, name:&[u8], flags:u32) -> (r:Result<Scoped<Self::File>,Error>)
        requires nr == LINUX_MEMFD, flags == 1,
        ensures opened(r), final(self).duplicate_frame() == old(self).duplicate_frame(),
            r matches Ok(file) ==> file.bytes().len() == 0 && file.offset() == 0 && file.close_on_exec()
                && native_commit::borrowed(current_slots(final(self)),file.slot() as i32,file.description())
                && current_slots(final(self))[file.slot()].directory is None,
            final(self).history() == old(self).history().push((
                Call::Memfd(nr,name@,flags),copy_reply(r))),
            native_commit::opening(old(self),final(self),Call::Memfd(nr,name@,flags),copy_reply(r));

    fn close(&mut self, file:Scoped<Self::File>)
        requires file.slot() <= i32::MAX,
            native_commit::borrowed(current_slots(old(self)),file.slot() as i32,file.description()),
        ensures final(self).duplicate_frame() == old(self).duplicate_frame().push((file.slot(),file.description())),
            crate::command_drop::closed_owner(old(self),final(self),file.slot(),file.description());
}

pub(super) struct LinuxDescriptors<K>(pub(super) K);

impl<K: Kernel> LinuxDescriptors<K> {
    fn make(&mut self, name:&[u8], flags:u32) -> (r:Result<Scoped<K::File>,Os<K>>)
        requires flags == 1,
        ensures old(self).creates(final(self),name,r), final(self).releases() == old(self).releases(),
            staged::created_table(old(self).table(),final(self).table(),r),
    {
        let r = descriptor::<K,_>(self.0.memfd(LINUX_MEMFD,name,flags));
        proof {
            let ghost result = r;
            if let Ok(file) = result {
                let descriptor = Descriptor { description:file.description(), close_on_exec:true };
                assert((1u32 & 1u32) == 1u32) by (bit_vector);
                assert(self.table() =~= old(self).table().insert(file.slot(),descriptor));
                assert forall|s:u32| old(self).table().contains_key(s) implies
                    (#[trigger] old(self).table()[s]).description != file.description() by {
                    assert(current_slots(&old(self).0).contains_key(s));
                }
            }
        }
        r
    }

    fn close_owned(&mut self, file:Scoped<K::File>)
        requires file.slot() <= i32::MAX, old(self).table().contains_key(file.slot()),
            old(self).table()[file.slot()].description == file.description(),
        ensures final(self).0.duplicate_frame() == old(self).0.duplicate_frame().push((file.slot(),file.description())),
            old(self).closes(final(self),file),
            final(self).table() == old(self).table().remove(file.slot()),
    {
        let ghost owner = file;
        self.0.close(file);
        proof {
            crate::command_drop::kept_on_close(&old(self).0,&self.0,owner.slot(),owner.description());
            native_directory::project_close(current_slots(&old(self).0),owner.slot() as i32);
        }
    }
}

pub(super) open spec fn copied<F: OpenFile,K: Fcntl<F>>(io: &K, file: F, r: Result<F,Error>) -> bool {
    io.duplicated(LINUX_FCNTL,file.slot(),1030,3,r)
}

pub(super) open spec fn copy_call(slot:u32) -> Call {
    Call::Duplicate(LINUX_FCNTL,slot as i32,1030,3)
}

pub(super) open spec fn copy_reply<F:OpenFile>(reply:Result<F,Error>) -> native_commit::Reply {
    match reply {
        Ok(file) => native_commit::Reply::Opened(file.slot() as i32),
        Err(Error::Os(errno)) => native_commit::Reply::Error(errno),
        _ => arbitrary(),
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

pub(super) fn above_stdio<F: OpenFile,K: Fcntl<F>>(io: &mut K, file:&F) -> (r: Result<F,Error>)
    ensures copied(old(io),*file,r), r matches Ok(copy) ==> staged::duplicate_of(file,&copy),
        r matches Err(error) ==> (error matches Error::Os(e) && 1 <= e <= 4095),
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

// Read the descriptor pass directly from the native call history. The
// frame fixes its starting offset even across a failed or empty pass.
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

pub(super) struct LinuxFlags<K: SetFd<F>, F: OpenFile>(pub(super) K, pub(super) Ghost<F>, pub(super) Ghost<nat>);

impl<K: SetFd<F>, F: OpenFile> LinuxFlags<K,F> {
    #[verifier::type_invariant]
    pub(super) open spec fn started(&self) -> bool { self.2@ <= self.0.history().len() }

    pub(super) fn new(kernel: K) -> (r: Self)
        ensures r.0 == kernel, r.calls().len() == 0, r.2@ == kernel.history().len(),
    {
        let ghost start = kernel.history().len();
        LinuxFlags(kernel,Ghost(arbitrary()),Ghost(start))
    }

    pub(super) fn begin(&mut self)
        ensures final(self).0 == old(self).0, final(self).calls().len() == 0,
    {
        self.2 = Ghost(self.0.history().len());
    }

    pub(super) proof fn errors_are_os(&self)
        ensures forall|i:int| 0 <= i < self.calls().len() ==>
            ((#[trigger] self.calls()[i]).1 matches Err(error) ==> error is Os),
    {}
}

impl<K: SetFd<F>, F: OpenFile> LinuxFlags<K,F> {
    fn set_fd(&mut self, fd: &F, flags: u32) -> (r: Result<(),ProcessError>)
        requires flags <= 1,
        ensures final(self).2@ == old(self).2@,
            native_commit::retains(&old(self).0,&final(self).0),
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
        proof { use_type_invariant(&*self); }
        let raw = self.0.setfd(LINUX_FCNTL,fd,F_SETFD,flags);
        proof {
            broadcast use Seq::lemma_push_map_commute;
            let slot = fd.slot();
            assert(slot as i32 as u32 == slot) by (bit_vector);
            assert(self.0.history().last().0 == Call::SetFlags(LINUX_FCNTL,slot as i32,flags as u64));
            let prior = old(self).0.history().skip(self.2@ as int);
            let after = self.0.history().skip(self.2@ as int);
            assert(after =~= prior.push(self.0.history().last()));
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
    type Frame = (i32,K::FlagFrame,nat);
    type Actor = K;
    open spec fn actor(&self) -> K { self.0 }
    open spec fn frame(&self) -> Self::Frame { (self.0.pid(),self.0.flag_frame(),self.2@) }
    open spec fn table(&self) -> DescriptorTable { self.0.table() }
    open spec fn calls(&self) -> Calls<ProcessError> {
        flags(self.0.history().skip(self.2@ as int))
    }

    fn set(&mut self, file: &F, close: bool) -> Result<(),ProcessError> {
        proof { use_type_invariant(&*self); }
        let r = { let flags = if close { FdFlags::CLOEXEC } else { FdFlags::empty() }; self.set_fd(file,flags) };
        r
    }
}

impl<K: Kernel> Duplicate for LinuxDescriptors<K> {
    type Native = K;
    open spec fn descriptor_actor(&self) -> Self::Native { self.0 }
    type File = Scoped<K::File>;
    type Error = Os<K>;

    closed spec fn duplicates(&self, file:Self::File, r:Result<Self::File,Os<K>>) -> bool {
        copied(&self.0,file,raw::<K,_>(r))
    }

    open spec fn table(&self) -> DescriptorTable { descriptor_table(&self.0) }
    open spec fn duplicate_scope(&self, after: &Self, file:&Self::File, result:Result<Self::File,Os<K>>) -> bool {
        &&& native_commit::retains(&self.0,&after.0)
        &&& self.0.duplicate_frame() == after.0.duplicate_frame()
        &&& copy_slots(&self.0,&after.0,file,result)
        &&& result matches Err(error) ==> fd_error::<K>(error)
        &&& after.0.history() == self.0.history().push((
            copy_call(file.slot()),copy_reply(raw::<K,_>(result))))
    }
    closed spec fn releases(&self) -> Seq<(u32,int)> { self.0.duplicate_frame() }

    fn above_stdio(&mut self, file:&Self::File) -> Result<Self::File,Os<K>> {
        descriptor::<K,_>(above_stdio(&mut self.0,file))
    }
}

impl<'a,K: Kernel> Storage<&'a [u8]> for LinuxDescriptors<K> {
    open spec fn creates(&self, after:&Self, name:&'a [u8], r:Result<Self::File,Os<K>>) -> bool {
        &&& r matches Err(error) ==> fd_error::<K>(error)
        &&& r matches Ok(file) ==> current_slots(&after.0)[file.slot()].directory is None
        &&& after.0.history() == self.0.history().push((Call::Memfd(LINUX_MEMFD,name@,1),copy_reply(raw::<K,_>(r))))
        &&& native_commit::opening(&self.0,&after.0,Call::Memfd(LINUX_MEMFD,name@,1),copy_reply(raw::<K,_>(r)))
    }

    open spec fn closes(&self, after:&Self,file:Self::File) -> bool {
        &&& crate::command_drop::closed_owner(&self.0,&after.0,file.slot(),file.description())
        &&& native_commit::retains(&self.0,&after.0)
        &&& after.0.history()==self.0.history().push(after.0.history().last())
        &&& crate::command_drop::attempted(&after.0,self.0.history().len(),0,file.slot())
    }

    open spec fn writes(&self, prior:Self::File, file:Self::File, contents:Seq<u8>, r:Result<(),Os<K>>) -> bool {
        match r {
            Ok(()) => pwrite::filling(&prior,&file,contents,Ok(())),
            Err(e) => exists|raw:Error| #[trigger] pwrite::filling(&prior,&file,contents,Err(raw)) && write_error::<K>(raw,e),
        }
    }

    fn create(&mut self, name:&'a [u8]) -> Result<Self::File,Os<K>> {
        self.make(name,MFD_CLOEXEC)
    }

    fn write_at_zero(&self, file:&mut Self::File, contents:&[u8]) -> Result<(),Os<K>> {
        let ghost before = *file;
        proof { file.0.buffered_memfd(); }
        let reply = fill_file(file,contents,0);
        match reply {
            Ok(unit) => { assert(unit==()); Ok(()) },
            Err(e) => {
                let err=if let Error::Os(n)=e { K::from_raw_os_error(n) } else {
                    let ghost msg=(Category::WriteZero,b"failed to write whole buffer"@);
                    Os::<K>::constant(Ghost(msg))
                };
                proof { pwrite::failed_fill(&before,file,contents@,e); }
                Err(err)
            },
        }
    }

    fn release(&mut self, file:Self::File) {
        self.close_owned(file)
    }
}

}
