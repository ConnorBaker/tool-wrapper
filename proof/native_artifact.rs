//! Public descriptor admission and artifact mutation through the native operations.

use crate::artifact_admission::{self as admission, Inspection as _};
use crate::artifact_exact_write::{self as write, pwrite};
use crate::elf_exact_read as read;
use crate::file_bytes::positioned_write;
use crate::rewrite;
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::advancing;
use crate::transfers::libc::EINTR;
use vstd::prelude::*;

verus! {

pub(crate) const F_GETFL: u32 = 3;
#[verus::trusted]
pub const APPEND: u32 = 0o2000;
pub(crate) const KIND: u32 = 0o170000;
pub(crate) const REGULAR: u32 = 0o100000;

#[derive(Clone, Copy)]
#[verus::trusted]
pub(crate) enum Error {
    Os(i32),
    NotRegular,
    Append,
    Outside,
    ChangedLength,
    WrongLength,
    AddressRange,
    Allocation,
    UnexpectedEof,
    WriteZero,
    Malformed,
    Identification,
    UnsupportedVersion,
    CompressedNames,
    CompressedSection,
    InvalidSize,
    EmptyDestination,
    StagingPath { source: crate::native_mkdir::Error, path: Ghost<Seq<u8>> },
    Cleanup(Ghost<std::io::Error>),
    StagingNamesExhausted { parent: Ghost<Seq<u8>> },
    Other(u64),
}

pub(crate) fn outside() -> (e: Error)
    ensures e == Error::Outside,
{ Error::Outside }

pub(crate) struct Metadata { pub(crate) st_mode: u32, pub(crate) st_size: i64 }

pub(crate) enum Control {
    Stat(u32, Result<Metadata,Error>),
    Flags(u32, u32, Result<u32,Error>),
    Resize(u32, i64, Result<(),Error>),
}

// A positioned operation can extend its own transfer history. The live
// descriptor's control and opposite transfer observations survive it.
type ReadFrame = (bool,u32,Seq<Control>,Seq<pwrite::RawCall>,nat);
type WriteFrame = (u32,Seq<Control>,Seq<read::Call>,nat);

pub(crate) open spec fn transfers_unchanged<K:read::Reader+pwrite::Kernel>(before:&K,after:&K) -> bool {
    &&& read::Reader::calls(before) == read::Reader::calls(after)
    &&& pwrite::Kernel::calls(before) == pwrite::Kernel::calls(after)
    &&& read::Reader::errno_reads(before) == read::Reader::errno_reads(after)
    &&& pwrite::Kernel::errno_reads(before) == pwrite::Kernel::errno_reads(after)
}

pub(crate) trait Kernel: read::Reader<ReadFrame=ReadFrame> + pwrite::Write<WriteFrame=WriteFrame> + Copy {
    spec fn control(&self) -> Seq<Control>;
    spec fn flags(&self) -> u32;

    // A live descriptor exposes the control state framed by each transfer.
    proof fn live(&self)
        ensures self.read_frame() == (self.buffered(),self.flags(),self.control(),
                pwrite::Kernel::calls(self),pwrite::Kernel::errno_reads(self)),
            self.write_frame() == (self.flags(),self.control(),read::Reader::calls(self),read::Reader::errno_reads(self)),
            self.fd() as int == self.slot();

    fn fstat(&mut self, fd: u32) -> (r: Result<Metadata,Error>)
        ensures transfers_unchanged(old(self),final(self)), same_descriptor(old(self), final(self)),
            final(self).bytes() == old(self).bytes(),
            final(self).flags() == old(self).flags(), final(self).buffered() == old(self).buffered(),
            final(self).control() == old(self).control().push(Control::Stat(fd,r)),
            r matches Ok(meta) ==> (fd == old(self).slot() && meta.st_mode & KIND == REGULAR
                ==> meta.st_size == old(self).bytes().len()),
            r matches Err(e) ==> e is Os,
        no_unwind;

    fn fcntl_getfl(&mut self, fd: u32, command: u32) -> (r: Result<u32,Error>)
        requires command == F_GETFL,
        ensures transfers_unchanged(old(self),final(self)), same_descriptor(old(self), final(self)),
            final(self).bytes() == old(self).bytes(),
            final(self).flags() == old(self).flags(), final(self).buffered() == old(self).buffered(),
            final(self).control() == old(self).control().push(Control::Flags(fd,command,r)),
            r matches Ok(flags) ==> (fd == old(self).slot() ==> flags == old(self).flags()),
            r matches Err(e) ==> e is Os,
        no_unwind;

    // The pinned File::set_len checks the signed extent and retries EINTR on the same fd.
    fn set_len(&mut self, size: u64) -> (r: Result<(),Error>)
        ensures same_descriptor(old(self),final(self)),
            final(self).buffered() == old(self).buffered(),
            final(self).bytes() == if r is Ok { rewrite::resized(old(self).bytes(),size) }
                else { old(self).bytes() },
            final(self).flags() == old(self).flags(), transfers_unchanged(old(self),final(self)),
            size > i64::MAX ==> *old(self) == *final(self),
            truncate_receipt(old(self).slot(),old(self).control(),final(self).control(),size,r);
}

// Earlier control, pread and pwrite observations survive each returning operation.
pub(crate) open spec fn retains<K:Kernel>(before:&K, after:&K) -> bool {
    &&& before.flags() == after.flags()
    &&& before.control().is_prefix_of(after.control())
    &&& read::Reader::calls(before).is_prefix_of(read::Reader::calls(after))
    &&& pwrite::Kernel::calls(before).is_prefix_of(pwrite::Kernel::calls(after))
    &&& read::Reader::errno_reads(before) <= read::Reader::errno_reads(after)
    &&& pwrite::Kernel::errno_reads(before) <= pwrite::Kernel::errno_reads(after)
}

pub(crate) closed spec fn flag_event<K: Kernel>(before: K, after: K, r: Result<(),Error>) -> bool {
    &&& transfers_unchanged(&before,&after)
    &&& same_descriptor(&before, &after)
    &&& before.bytes() == after.bytes() && before.buffered() == after.buffered()
    &&& before.flags() == after.flags()
    &&& match after.control().last() {
        Control::Flags(fd,command,reply) => {
            &&& after.control() == before.control().push(Control::Flags(fd,command,reply))
            &&& fd == before.slot() && command == F_GETFL
            &&& match reply {
                Ok(flags) => flags == before.flags() && r == if flags & APPEND != 0 { Err(Error::Append) } else { Ok(()) },
                Err(error) => error is Os && r == Err(error),
            }
        },
        _ => false,
    }
}

fn appends<K: Kernel>(kernel: &mut K) -> (r: Result<bool,Error>)
    ensures flag_event(*old(kernel),*final(kernel),match r {
        Ok(true) => Err(Error::Append), Ok(false) => Ok(()), Err(e) => Err(e),
    }), r matches Err(e) ==> e is Os,
{
    let fd = kernel.raw_slot();
    appends_at(kernel, fd)
}

fn positioned<K: Kernel>(file: &mut K) -> (r: Result<(),Error>)
    ensures flag_event(*old(file), *final(file), r),
        r is Ok ==> final(file).flags() & APPEND == 0,
{ admission::require_positioned(appends(file)) }

spec fn observation(c: Control) -> admission::Observation<u32> {
    match c {
        Control::Stat(fd,r) => admission::Observation::Metadata(fd,match r {
            Err(e) => Err(e),
            Ok(meta) => Ok((meta.st_mode & KIND == REGULAR, meta.st_size as u64)),
        }),
        Control::Flags(fd,_,r) => admission::Observation::Appends(fd,match r {
            Err(e) => Err(e),
            Ok(bits) => Ok(bits & APPEND != 0),
        }),
        Control::Resize(fd,_,_) => admission::Observation::Metadata(fd,Err(Error::InvalidSize)),
    }
}

// Admission can append only the metadata and flag observations. It
// cannot move either transfer cursor or change the descriptor's contents.
spec fn observed<K:Kernel>(origin:&K, c:Control) -> bool {
    match c {
        Control::Stat(fd,Ok(meta)) => fd == origin.slot() && meta.st_mode & KIND == REGULAR ==>
            meta.st_size == origin.bytes().len(),
        Control::Stat(_,Err(e)) => e is Os,
        Control::Flags(fd,command,r) => command == F_GETFL && match r {
            Ok(flags) => fd == origin.slot() ==> flags == origin.flags(),
            Err(e) => e is Os,
        },
        Control::Resize(..) => false,
    }
}

spec fn inspected<K:Kernel>(origin:&K, end:&K) -> bool {
    &&& same_descriptor(origin,end) && origin.bytes() == end.bytes()
    &&& origin.flags() == end.flags() && origin.buffered() == end.buffered()
    &&& transfers_unchanged(origin,end) && origin.control().is_prefix_of(end.control())
    &&& forall|i:int| origin.control().len() <= i < end.control().len() ==>
        observed(origin,#[trigger] end.control()[i])
}

impl<K: Kernel> admission::Inspection<u32> for K {
    type Key = u32;
    closed spec fn key(file:&u32) -> u32 { *file }
    closed spec fn preserved(before:&K,after:&K) -> bool { inspected(before,after) }
    proof fn preserve(before:&K,middle:&K,after:&K) {
        assert forall|i:int| before.control().len() <= i < after.control().len()
            implies observed(before,#[trigger] after.control()[i]) by {
            if i < middle.control().len() { assert(after.control()[i] == middle.control()[i]); }
        }
    }
    closed spec fn events(&self) -> Seq<admission::Observation<u32>> {
        self.control().map_values(|c:Control| observation(c))
    }

    fn metadata(&mut self,file:&u32) -> (r:Result<(bool,u64),Error>) {
        let stat = self.fstat(*file);
        assert(self.events() =~= old(self).events().push(observation(self.control().last())));
        let metadata = stat?;
        Ok((metadata.st_mode & KIND == REGULAR, #[verifier::truncate] (metadata.st_size as u64)))
    }

    fn appends(&mut self,file:&u32) -> (r:Result<bool,Error>) {
        let result = appends_at(self,*file);
        assert(self.events() =~= old(self).events().push(observation(self.control().last())));
        result
    }
}

fn inspect<K:Kernel>(io:&mut K, file:&u32, expected:Option<u64>)
    -> (r:Result<u64,Error>)
    requires *file == old(io).slot(),
    ensures
        inspected(old(io),final(io)),
        admission::admitted(final(io).events().skip(old(io).events().len() as int), *file,expected,r),
        r matches Ok(size) ==> size == final(io).bytes().len() && final(io).flags() & APPEND == 0,
{
    admission::admit(io,file,expected)
}

pub(crate) fn appends_at<K: Kernel>(kernel: &mut K, fd: u32) -> (r: Result<bool,Error>)
    ensures match final(kernel).control().last() {
        Control::Flags(observed,command,reply) => observed == fd && command == F_GETFL &&
            final(kernel).control() == old(kernel).control().push(Control::Flags(fd,F_GETFL,reply)) &&
            r == (match reply { Ok(flags) => Ok(flags & APPEND != 0), Err(e) => Err(e) }) &&
            (reply matches Ok(flags) ==> (fd == old(kernel).slot() ==> flags == old(kernel).flags()))
            && (reply matches Err(e) ==> e is Os),
        _ => false,
    },
    transfers_unchanged(old(kernel),final(kernel)), same_descriptor(old(kernel),final(kernel)), final(kernel).bytes() == old(kernel).bytes(),
    final(kernel).flags() == old(kernel).flags(), final(kernel).buffered() == old(kernel).buffered(),
    r matches Err(e) ==> e is Os,
    no_unwind
{
    let result = kernel.fcntl_getfl(fd,F_GETFL);
    match result {
        Ok(flags) => Ok(flags & APPEND != 0),
        Err(error) => Err(error),
    }
}

pub(crate) struct Backing<K: Kernel,A: read::Allocator> {
    pub(crate) kernel: K,
    pub(crate) allocator: A,
}

pub(crate) type FileArtifact<K, A> = crate::artifact_storage::FileStorage<Backing<K, A>>;
pub(crate) type Artifact<'a, K, A> = crate::artifact_storage::Storage<'a, Backing<K, A>>;

// A read into caller storage preserves every acknowledged byte even if
// a later read fails. The terminal errno or zero count selects the error.
pub(crate) closed spec fn read_attempt<K:Kernel>(before:K, after:K, offset:u64, bytes:Seq<u8>,
    result:Result<(),Error>) -> bool {
    let prior = read::Reader::calls(&before);
    let calls = read::Reader::calls(&after);
    &&& read::observed(&before,&after)
    &&& before.read_frame() == after.read_frame()
    &&& prior.is_prefix_of(calls)
    &&& result matches Err(e) ==> e is Os || e == Error::UnexpectedEof
    &&& read::ended(offset as int,offset+bytes.len(),prior.len(),calls,result)
    &&& result is Err ==> read::error_prefix(offset as int,offset+bytes.len(),prior.len(),calls,before.bytes(),bytes)
}

pub(crate) closed spec fn write_attempt<K:Kernel>(before:K, after:K, offset:u64, bytes:Seq<u8>,
    result:Result<(),Error>) -> bool {
    ||| result is Err && flag_event(before,after,result)
    ||| exists|checked:K|
        #[trigger] write::completed(&checked,&after,offset,bytes,result) &&
            flag_event(before,checked,Ok(())) && pwrite::observed(&checked,&after)
            && checked.control() == after.control()
            && checked.flags() == after.flags() && read::Reader::calls(&checked) == read::Reader::calls(&after)
            && read::Reader::errno_reads(&checked) == read::Reader::errno_reads(&after)
}

// Conditions on individual replies, including when there were no calls.
// No result, logical operation or number of transfers is assumed.
pub(crate) open spec fn readable<K:Kernel>(a:K,b:K) -> bool {
    advancing(read::Reader::calls(&a).len(),read::Reader::calls(&b))
}

pub(crate) open spec fn writable<K:Kernel>(a:K,b:K) -> bool {
    &&& advancing(pwrite::Kernel::calls(&a).len(),pwrite::Kernel::calls(&b))
    &&& forall|i:int| a.control().len() <= i < b.control().len() ==>
        match #[trigger] b.control()[i] {
            Control::Flags(_,_,reply) => reply matches Ok(bits) && bits & APPEND == 0,
            Control::Resize(_,_,reply) => reply is Ok || reply == Err(Error::Os(EINTR)),
            _ => true,
        }
}

pub(crate) open spec fn reserved<A:read::Allocator>(a:A,b:A) -> bool {
    forall|i:int| a.reservations().len() <= i < b.reservations().len() ==>
        (#[trigger] b.reservations()[i]).1 is Some
}

pub(crate) broadcast proof fn read_progress<K:Kernel>(a:K,b:K,at:u64,bytes:Seq<u8>,r:Result<(),Error>)
    requires #[trigger] read_attempt(a,b,at,bytes,r), readable(a,b),
    ensures r is Ok,
{
    read::progress(read::Reader::calls(&a).len(),read::Reader::calls(&b),at as int,at+bytes.len(),r);
}

pub(crate) broadcast proof fn mode_progress<K:Kernel>(a:K,b:K,r:Result<(),Error>)
    requires #[trigger] flag_event(a,b,r), writable(a,b),
    ensures r is Ok,
{}

pub(crate) broadcast proof fn write_progress<K:Kernel>(a:K,b:K,at:u64,bytes:Seq<u8>,r:Result<(),Error>)
    requires #[trigger] write_attempt(a,b,at,bytes,r), writable(a,b),
    ensures r is Ok,
{
    if r is Err && flag_event(a,b,r) {
        mode_progress(a,b,r);
    } else {
        let checked = choose|checked:K|
            #[trigger] write::completed(&checked,&b,at,bytes,r) &&
            flag_event(a,checked,Ok(()));
        pwrite::progress(&checked,&b,at,bytes,r);
    }
}

pub(crate) proof fn snapshot_progress<K:Kernel,A:read::Allocator>(
    a:(K,A), b:(K,A), request:(u64,u64), r:Result<Vec<u8>,Error>,
)
    requires read::exact_effect(a,b,request,r), readable(a.0,b.0), reserved(a.1,b.1),
    ensures r matches Err(e) ==> request.1 > usize::MAX && e == Error::AddressRange,
{}

spec fn retries(calls:Seq<Control>, from:int, fd:u32, size:i64) -> bool {
    forall|i:int| from <= i < calls.len() ==>
        #[trigger] calls[i] == Control::Resize(fd,size,Err(Error::Os(EINTR)))
}

pub(crate) closed spec fn truncate_receipt(fd:u32, before:Seq<Control>, after:Seq<Control>, size:u64, r:Result<(),Error>) -> bool {
    &&& before.is_prefix_of(after)
    &&& if size > i64::MAX {
        r == Err(Error::InvalidSize) && before == after
    } else {
        &&& before.len() < after.len()
        &&& retries(after.drop_last(),before.len() as int,fd,size as i64)
        &&& after.last() == Control::Resize(fd,size as i64,r)
        &&& r != Err(Error::Os(EINTR))
        &&& r matches Err(e) ==> e is Os
    }
}

pub(crate) closed spec fn truncate_effect<K:Kernel>(before:K, after:K, size:u64, r:Result<(),Error>) -> bool {
    before.flags() == after.flags() && transfers_unchanged(&before,&after)
        && (size > i64::MAX ==> before == after)
        && truncate_receipt(before.slot(),before.control(),after.control(),size,r)
}

impl<K: Kernel,A: read::Allocator> Backing<K,A> {
    pub(crate) open spec fn ready(&self) -> bool {
        self.allocator.permitted_reservations().contains(self.allocator.reservations())
    }
}

pub(crate) closed spec fn resize_attempt<K:Kernel>(before:K, after:K, size:u64, r:Result<(),Error>) -> bool {
    ||| r is Err && flag_event(before,after,r)
    ||| exists|checked:K| flag_event(before,checked,Ok(())) &&
        #[trigger] truncate_effect(checked,after,size,r)
}

impl<K: Kernel,A: read::Allocator> Backing<K,A> {
    pub(crate) open spec fn descriptor(&self) -> Option<(u32,int,int,bool)> {
        Some((self.kernel.slot(),self.kernel.description(),self.kernel.offset(),self.kernel.close_on_exec()))
    }
    pub(crate) open spec fn image(&self) -> Seq<u8> { self.kernel.bytes() }
    pub(crate) open spec fn buffered(&self) -> bool { self.kernel.buffered() }
    pub(crate) open spec fn retained(&self,end:&Self) -> bool {
        retains(&self.kernel,&end.kernel) && self.allocator.reservations().is_prefix_of(end.allocator.reservations())
    }
    pub(crate) open spec fn resize_observed(&self,end:&Self,size:u64,r:Result<(),Error>) -> bool {
        &&& self.retained(end) && self.allocator == end.allocator
        &&& same_descriptor(&self.kernel,&end.kernel) && self.kernel.buffered() == end.kernel.buffered()
        &&& end.kernel.bytes() == if r is Ok { rewrite::resized(self.kernel.bytes(),size) } else { self.kernel.bytes() }
        &&& resize_attempt(self.kernel,end.kernel,size,r)
    }

    pub(crate) open spec fn exact_read(&self, end: &Self, at: u64, output: Seq<u8>,
        r: Result<(),Error>) -> bool {
        &&& self.allocator == end.allocator
        &&& self.kernel.bytes() == end.kernel.bytes() && self.kernel.read_frame() == end.kernel.read_frame()
        &&& same_descriptor(&self.kernel,&end.kernel) && self.kernel.buffered() == end.kernel.buffered()
        &&& retains(&self.kernel,&end.kernel)
        &&& read_attempt(self.kernel,end.kernel,at,output,r)
        &&& readable(self.kernel,end.kernel) ==> r is Ok
        &&& r is Ok ==> output == self.kernel.bytes().subrange(at as int,at+output.len())
        &&& r matches Err(e) ==> e is Os || e == Error::UnexpectedEof
    }

    pub(crate) open spec fn range_read(&self, end: &Self, at: u64, count: u64,
        r: Result<Vec<u8>,Error>) -> bool {
        &&& end.ready()
        &&& self.kernel.bytes() == end.kernel.bytes() && self.kernel.buffered() == end.kernel.buffered()
        &&& retains(&self.kernel,&end.kernel) && same_descriptor(&self.kernel,&end.kernel)
        &&& r != Err(Error::Outside)
        &&& r matches Ok(bytes) ==> bytes@ == self.kernel.bytes().subrange(at as int,at+count)
        &&& count <= usize::MAX && readable(self.kernel,end.kernel) && reserved(self.allocator,end.allocator) ==> r is Ok
        &&& read::exact_effect((self.kernel,self.allocator),
                (end.kernel,end.allocator),(at,count),r)
    }

    pub(crate) open spec fn mode_checked(&self, end: &Self, r: Result<(), Error>) -> bool {
        flag_event(self.kernel, end.kernel, r) && retains(&self.kernel, &end.kernel) &&
            self.allocator == end.allocator
    }

    pub(crate) open spec fn range_written(&self, end: &Self, offset: u64, bytes: Seq<u8>, r: Result<(), Error>) -> bool {
        self.allocator == end.allocator &&
            retains(&self.kernel, &end.kernel) && write_attempt(self.kernel,end.kernel,offset,bytes,r) &&
            (writable(self.kernel,end.kernel) ==> r is Ok)
    }
}

pub(crate) fn resize<K:Kernel,A:read::Allocator>(file:&mut Backing<K,A>, size: u64) -> (r:Result<(),Error>)
    requires old(file).ready(),
    ensures final(file).ready(),old(file).resize_observed(final(file),size,r),
{
    positioned(&mut file.kernel)?;
    let ghost checked = file.kernel;
    let r = file.kernel.set_len(size);
    assert(flag_event(old(file).kernel,checked,Ok(())));
    assert(truncate_effect(checked,file.kernel,size,r));
    r
}

pub(crate) fn read_owned<K:Kernel,A:read::Allocator>(file:&mut Backing<K,A>, offset:u64, count:u64) -> (r:Result<Vec<u8>,Error>)
    requires old(file).ready(),offset+count <= old(file).image().len(),offset+count <= u64::MAX,
    ensures old(file).range_read(final(file),offset,count,r),
{
    proof { file.kernel.live(); }
    let result = read::read_file(&mut file.kernel, &mut file.allocator, offset, count);
    proof { old(file).kernel.live(); file.kernel.live(); }
    proof {
        if count <= usize::MAX && readable(old(file).kernel,file.kernel) && reserved(old(file).allocator,file.allocator) {
            snapshot_progress((old(file).kernel,old(file).allocator),
                (file.kernel,file.allocator),(offset,count),result);
        }
        assert(old(file).range_read(file,offset,count,result));
    }
    result
}

pub(crate) fn read_at<K:Kernel,A:read::Allocator>(file:&mut Backing<K,A>,offset:u64,into:&mut [u8]) -> (r:Result<(),Error>)
    requires offset+old(into).len() <= old(file).image().len(),offset+old(into).len() <= u64::MAX,
    ensures final(into).len() == old(into).len(),
        old(file).exact_read(final(file),offset,final(into)@,r),
{
    proof { file.kernel.live(); }
    let r = file.kernel.read_exact_at(into, offset);
    proof { old(file).kernel.live(); file.kernel.live(); }
    proof {
        if readable(old(file).kernel,file.kernel) {
            read_progress(old(file).kernel,file.kernel,offset,into@,r);
        }
    }
    r
}

pub(crate) open spec fn memory_allocator_ready<A:read::Allocator>(allocator: &Option<A>) -> bool {
    *allocator matches Some(a) && a.permitted_reservations().contains(a.reservations())
}

pub(crate) open spec fn memory_allocated<A:read::Allocator>(before: &Option<A>, after: &Option<A>, count: u64,
    error: Option<Error>) -> bool {
    let a = before.unwrap();
    let b = after.unwrap();
    let log = b.reservations();
    let event = log.last();
    &&& *after is Some
    &&& b.permitted_reservations() == a.permitted_reservations()
    &&& b.permitted_reservations().contains(log)
    &&& log == a.reservations().push(event)
    &&& event.0 == count
    &&& if error is None { event.1 is Some } else { error == Some(Error::Allocation) && event.1 is None }
}

pub(crate) fn reserve_bytes<A:read::Allocator>(allocator: &mut Option<A>, count: usize) -> (r:Result<Vec<u8>,Error>)
    requires memory_allocator_ready(old(allocator)),
    ensures memory_allocated(old(allocator),final(allocator),count as u64,r.err()),
        r matches Ok(bytes) ==> bytes.len() == 0 &&
            final(allocator)->Some_0.reservations().last().1 == Some(crate::bytes::borrowed::allocation(&bytes)),
{
    read::reserve_bytes(allocator.as_mut().unwrap(),count)
}

pub(crate) fn check_mode<K:Kernel,A:read::Allocator>(file:&mut Backing<K,A>) -> (r:Result<(),Error>)
    ensures old(file).mode_checked(final(file),r), final(file).image() == old(file).image(),
        final(file).ready() == old(file).ready(), final(file).descriptor() == old(file).descriptor(),
        final(file).buffered() == old(file).buffered(),
{
    positioned(&mut file.kernel)
}

pub(crate) fn write_range<K:Kernel,A:read::Allocator>(file:&mut Backing<K,A>, offset: u64, bytes: &[u8]) -> (r:Result<(),Error>)
    requires offset+bytes.len() <= old(file).image().len(),offset+bytes.len() <= u64::MAX,
    ensures old(file).range_written(final(file),offset,bytes@,r), final(file).ready() == old(file).ready(),
        final(file).descriptor() == old(file).descriptor(), final(file).buffered() == old(file).buffered(),
        positioned_write(old(file).image(),offset,bytes@,final(file).image(),old(file).buffered(),r),
{
    broadcast use {mode_progress, write_progress};
    let gate = positioned(&mut file.kernel);
    let ghost checked = file.kernel;
    if let Err(error) = gate {
        proof {
            assert(exists|n:int| 0 <= n <= bytes.len() && file.kernel.bytes() ==
                #[trigger] crate::file_bytes::overwrite(old(file).kernel.bytes(),offset as int,bytes@.take(n))) by {
                assert(bytes@.take(0) =~= Seq::<u8>::empty());
                assert(file.kernel.bytes() =~= crate::file_bytes::overwrite(old(file).kernel.bytes(),offset as int,bytes@.take(0)));
            }
        }
        return Err(error);
    }
    let result = write::all(&mut file.kernel,bytes,offset);
    proof {
        checked.live();
        file.kernel.live();
        assert(write::completed(&checked,&file.kernel,offset,bytes@,result));
    }
    assert(write_attempt(old(file).kernel,file.kernel,offset,bytes@,result));
    result
}

// Each primitive has already proved progress under conditions on its
// own replies. A failure would be the terminal operation of this rewrite.
pub(crate) proof fn rewrite_progress<K:Kernel,A:read::Allocator,C:FnOnce(&[u8])->rewrite::Decision<Error>>(
    before:&FileArtifact<K,A>, after:&FileArtifact<K,A>, edit:C,
    actual:rewrite::Actual<Error>, r:Result<(),Error>,
)
    requires rewrite::file_finished(before,after,edit,actual,r), before.size == before.file.kernel.bytes().len(), before.size <= usize::MAX,
        readable(before.file.kernel,after.file.kernel), writable(before.file.kernel,after.file.kernel),
        reserved(before.file.allocator,after.file.allocator),
        actual matches Some((_,Ok(Some(bytes)))) ==> bytes@.len() <= i64::MAX,
    ensures actual matches Some((input,reply)) && input == before.file.kernel.bytes() && rewrite::returned(edit,input,reply)
        && match reply {
            Ok(Some(bytes)) => r is Ok && after.file.kernel.bytes() == bytes@ && after.size == bytes.len(),
            Ok(None) => r is Ok && after.file.kernel.bytes() == input && after.size == before.size,
            Err(e) => r == Err(e) && after.file.kernel.bytes() == input && after.size == before.size,
        },
{
    broadcast use mode_progress;
    if let Some((_,Ok(Some(bytes)))) = actual {
        assert(after.file.kernel.bytes() =~= bytes@);
    }
}

impl<K: Kernel,A:read::Allocator> Artifact<'_,K,A> {
    fn file(inspection: &mut K, file: &u32, allocator: &mut Option<A>)
        -> (r: Result<Self,Error>)
        requires *file == old(inspection).slot(),
            *old(allocator) matches Some(a) && a.permitted_reservations().contains(a.reservations()),
        ensures
            inspected(old(inspection),final(inspection)),
            *final(allocator) == if r is Err { *old(allocator) } else { None },
            exists|status: Result<u64,Error>|
                #[trigger] admission::admitted(final(inspection).events().skip(old(inspection).events().len() as int),
                    *file,None,status) && match (r,status) {
                    (Ok(Self::File(open)),Ok(size)) => open.size == size,
                    (Err(error),Err(cause)) => error == cause,
                    _ => false,
                },
            r matches Ok(Self::File(open)) ==> open.size == final(inspection).bytes().len() &&
                open.file.kernel == *final(inspection) && open.file.kernel.flags() & APPEND == 0 && open.file.ready(),
            r matches Ok(Self::File(open)) ==> open.file.allocator == old(allocator).unwrap(),
    {
        let size = inspect(inspection,file,None)?;
        let file = Backing {
            kernel: *inspection,
            allocator: allocator.take().unwrap(),
        };
        Ok(Self::File(FileArtifact { file, size }))
    }
}
}
