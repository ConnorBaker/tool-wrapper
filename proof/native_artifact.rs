//! Public descriptor admission and artifact mutation through the native operations.

use crate::artifact_admission::{self as admission, Inspection as _};
use crate::artifact_exact_write::{self as write, pwrite};
use crate::artifact_storage::Positioned;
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

pub(crate) fn admission_error(rejection: admission::Rejection<Error>) -> (e: Error)
    ensures e == rejected(rejection),
{
    match rejection {
        admission::Rejection::Io(error) => error,
        admission::Rejection::NotRegular => Error::NotRegular,
        admission::Rejection::Append => Error::Append,
        admission::Rejection::ChangedLength => Error::ChangedLength,
    }
}

pub(crate) open spec fn rejected(rejection: admission::Rejection<Error>) -> Error {
    match rejection {
        admission::Rejection::Io(error) => error,
        admission::Rejection::NotRegular => Error::NotRegular,
        admission::Rejection::Append => Error::Append,
        admission::Rejection::ChangedLength => Error::ChangedLength,
    }
}

pub(crate) open spec fn read_error(error: read::Error) -> Error {
    match error {
        read::Error::Os(errno) => Error::Os(errno),
        read::Error::UnexpectedEof => Error::UnexpectedEof,
        read::Error::Allocation => Error::Allocation,
        read::Error::AddressRange => Error::AddressRange,
    }
}

pub(crate) open spec fn read_result(r: Result<Vec<u8>,read::Error>) -> Result<Vec<u8>,Error> {
    match r { Ok(bytes) => Ok(bytes), Err(error) => Err(read_error(error)) }
}

pub(crate) fn transfer(error: read::Error) -> (r: Error)
    ensures r == read_error(error),
{
    match error {
        read::Error::Os(errno) => Error::Os(errno),
        read::Error::UnexpectedEof => Error::UnexpectedEof,
        read::Error::Allocation => Error::Allocation,
        read::Error::AddressRange => Error::AddressRange,
    }
}

spec fn write_result(r: Result<(),write::Error>) -> Result<(),Error> {
    match r {
        Ok(()) => Ok(()),
        Err(write::Error::Os(errno)) => Err(Error::Os(errno)),
        Err(write::Error::WriteZero) => Err(Error::WriteZero),
        Err(write::Error::Other(identity)) => Err(Error::Other(identity)),
    }
}

fn written_result(r: Result<(),write::Error>) -> (out: Result<(),Error>)
    ensures out == write_result(r),
{
    match r {
        Ok(()) => Ok(()),
        Err(write::Error::Os(errno)) => Err(Error::Os(errno)),
        Err(write::Error::WriteZero) => Err(Error::WriteZero),
        Err(write::Error::Other(identity)) => Err(Error::Other(identity)),
    }
}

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
{ admission::require_positioned(appends(file)).map_err(admission_error) }

spec fn observation(c: Control) -> admission::Observation<u32,Error> {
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

impl<K: Kernel> admission::Inspection<u32,Error> for K {
    type Key = u32;
    closed spec fn key(file:&u32) -> u32 { *file }
    closed spec fn preserved(before:&K,after:&K) -> bool { inspected(before,after) }
    proof fn preserve(before:&K,middle:&K,after:&K) {
        assert forall|i:int| before.control().len() <= i < after.control().len()
            implies observed(before,#[trigger] after.control()[i]) by {
            if i < middle.control().len() { assert(after.control()[i] == middle.control()[i]); }
        }
    }
    closed spec fn events(&self) -> Seq<admission::Observation<u32,Error>> {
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
    -> (r:Result<u64,admission::Rejection<Error>>)
    requires *file == old(io).slot(),
    ensures
        inspected(old(io),final(io)),
        admission::admitted(final(io).events().skip(old(io).events().len() as int), *file,expected,r),
        r matches Ok(size) ==> size == final(io).bytes().len() && final(io).flags() & APPEND == 0,
{
    let status = admission::admit(io,file,expected);
    proof {
        if let Ok(size) = status {
            let at = old(io).events().len() as int;
            let events = io.events().skip(at);
            let history = io.control();
            assert(events[0] == observation(history[at]));
            assert(events[1] == observation(history[at+1]));
            assert(history[at] matches Control::Stat(fd,Ok(meta)) && fd == *file && meta.st_mode & KIND == REGULAR);
        }
    }
    status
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

spec fn read_status(result:Result<(),Error>) -> Result<(),read::Error> {
    match result {
        Ok(()) => Ok(()), Err(Error::Os(e)) => Err(read::Error::Os(e)),
        _ => Err(read::Error::UnexpectedEof),
    }
}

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
    &&& read::ended(offset as int,offset+bytes.len(),prior.len(),calls,read_status(result))
    &&& result is Err ==> read::error_prefix(offset as int,offset+bytes.len(),prior.len(),calls,before.bytes(),bytes)
}

pub(crate) closed spec fn write_attempt<K:Kernel>(before:K, after:K, offset:u64, bytes:Seq<u8>,
    result:Result<(),Error>) -> bool {
    ||| result is Err && flag_event(before,after,result)
    ||| exists|checked:K, raw:Result<(),write::Error>|
        #[trigger] write::completed(&checked,&after,offset,bytes,raw) &&
            flag_event(before,checked,Ok(())) && pwrite::observed(&checked,&after)
            && checked.control() == after.control()
            && checked.flags() == after.flags() && read::Reader::calls(&checked) == read::Reader::calls(&after)
            && read::Reader::errno_reads(&checked) == read::Reader::errno_reads(&after) && result == write_result(raw)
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
    read::progress(read::Reader::calls(&a).len(),read::Reader::calls(&b),at as int,at+bytes.len(),read_status(r));
}

pub(crate) broadcast proof fn mode_progress<K:Kernel>(a:K,b:K,r:Result<(),Error>)
    requires #[trigger] flag_event(a,b,r), writable(a,b),
    ensures r is Ok,
{
    assert(b.control().last() == b.control()[a.control().len() as int]);
}

pub(crate) broadcast proof fn write_progress<K:Kernel>(a:K,b:K,at:u64,bytes:Seq<u8>,r:Result<(),Error>)
    requires #[trigger] write_attempt(a,b,at,bytes,r), writable(a,b),
    ensures r is Ok,
{
    if r is Err && flag_event(a,b,r) {
        mode_progress(a,b,r);
    } else {
        let (checked,raw) = choose|checked:K,raw:Result<(),write::Error>|
            #[trigger] write::completed(&checked,&b,at,bytes,raw) &&
            flag_event(a,checked,Ok(())) && r == write_result(raw);
        pwrite::progress(&checked,&b,at,bytes,raw);
    }
}

pub(crate) proof fn snapshot_progress<K:Kernel,A:read::Allocator>(
    a:(K,A), b:(K,A), request:(u64,u64), r:Result<Vec<u8>,read::Error>,
)
    requires read::exact_effect(a,b,request,r), readable(a.0,b.0), reserved(a.1,b.1),
    ensures r matches Err(e) ==> request.1 > usize::MAX && e == read::Error::AddressRange,
{
    if let Err(e) = r {
        if request.1 <= usize::MAX {
            assert(b.1.reservations().last() == b.1.reservations()[a.1.reservations().len() as int]);
            read::progress(read::Reader::calls(&a.0).len(),read::Reader::calls(&b.0),
                request.0 as int,request.0+request.1,Err(e));
        }
    }
}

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

    fn write_positioned(&mut self, offset: u64, bytes: &[u8]) -> (r: Result<(),Error>)
        requires offset + bytes.len() <= old(self).kernel.bytes().len(), offset + bytes.len() <= u64::MAX,
        ensures final(self).ready() == old(self).ready(),
            final(self).allocator == old(self).allocator,
            same_descriptor(&old(self).kernel,&final(self).kernel),
            final(self).kernel.buffered() == old(self).kernel.buffered(),
            positioned_write(old(self).kernel.bytes(),offset,bytes@,final(self).kernel.bytes(),
                old(self).kernel.buffered(),r),
            write_attempt(old(self).kernel,final(self).kernel,offset,bytes@,r),
            retains(&old(self).kernel,&final(self).kernel),
    {
        let gate = positioned(&mut self.kernel);
        let ghost checked = self.kernel;
        if let Err(error) = gate {
            proof {
                assert(exists|n:int| 0 <= n <= bytes.len() && self.kernel.bytes() ==
                    #[trigger] crate::file_bytes::overwrite(old(self).kernel.bytes(),offset as int,bytes@.take(n))) by {
                    assert(bytes@.take(0) =~= Seq::<u8>::empty());
                    assert(self.kernel.bytes() =~= crate::file_bytes::overwrite(old(self).kernel.bytes(),offset as int,bytes@.take(0)));
                }
            }
            return Err(error);
        }
        let result = write::all(&mut self.kernel,bytes,offset);
        let out = written_result(result);
        proof {
            checked.live();
            self.kernel.live();
            assert(write::completed(&checked,&self.kernel,offset,bytes@,result));
        }
        out
    }
}

pub(crate) closed spec fn resize_attempt<K:Kernel>(before:K, after:K, size:u64, r:Result<(),Error>) -> bool {
    ||| r is Err && flag_event(before,after,r)
    ||| exists|checked:K| flag_event(before,checked,Ok(())) &&
        #[trigger] truncate_effect(checked,after,size,r)
}

impl rewrite::FixedSizeError for Error {
    closed spec fn length_error() -> Self { Self::WrongLength }
    fn wrong_length() -> Self { Self::WrongLength }
}

impl<K: Kernel,A: read::Allocator> Positioned for Backing<K,A> {
    open spec fn ready(&self) -> bool { self.ready() }
    open spec fn descriptor(&self) -> Option<(u32,int,int,bool)> {
        Some((self.kernel.slot(),self.kernel.description(),self.kernel.offset(),self.kernel.close_on_exec()))
    }
    open spec fn image(&self) -> Seq<u8> { self.kernel.bytes() }
    closed spec fn buffered(&self) -> bool { self.kernel.buffered() }
    open spec fn retained(&self,end:&Self) -> bool {
        retains(&self.kernel,&end.kernel) && self.allocator.reservations().is_prefix_of(end.allocator.reservations())
    }
    open spec fn resize_observed(&self,end:&Self,size:u64,r:Result<(),Error>) -> bool {
        &&& self.retained(end) && self.allocator == end.allocator
        &&& same_descriptor(&self.kernel,&end.kernel) && self.kernel.buffered() == end.kernel.buffered()
        &&& end.kernel.bytes() == if r is Ok { rewrite::resized(self.kernel.bytes(),size) } else { self.kernel.bytes() }
        &&& resize_attempt(self.kernel,end.kernel,size,r)
    }
    proof fn retained_through(&self,middle:&Self,end:&Self) {}
    type Error = Error;

    type Allocator = Option<A>;

    fn resize(&mut self, size: u64) -> (r:Result<(),Error>) {
        positioned(&mut self.kernel)?;
        let ghost checked = self.kernel;
        let r = self.kernel.set_len(size);
        assert(flag_event(old(self).kernel,checked,Ok(())));
        assert(truncate_effect(checked,self.kernel,size,r));
        r
    }

    open spec fn exact_read(&self, end: &Self, at: u64, output: Seq<u8>,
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

    fn read_owned(&mut self, offset:u64, count:u64) -> (r:Result<Vec<u8>,Error>)
    {
        proof { self.kernel.live(); }
        let result = read::read_file(&mut self.kernel, &mut self.allocator, offset, count);
        proof { old(self).kernel.live(); self.kernel.live(); }
        let projected = result.map_err(transfer);
        proof {
            assert(projected == read_result(result));
            assert(projected != Err(Error::Outside));
            if count <= usize::MAX && readable(old(self).kernel,self.kernel) && reserved(old(self).allocator,self.allocator) {
                snapshot_progress((old(self).kernel,old(self).allocator),
                    (self.kernel,self.allocator),(offset,count),result);
            }
            assert(old(self).range_read(self,offset,count,projected));
        }
        projected
    }

    fn read_into(&mut self,offset:u64,into:&mut [u8]) -> (r:Result<(),Error>)
    {
        proof { self.kernel.live(); }
        let result = self.kernel.read_exact_at(into, offset);
        proof { old(self).kernel.live(); self.kernel.live(); }
        let r = result.map_err(transfer);
        proof {
            if readable(old(self).kernel,self.kernel) {
                read_progress(old(self).kernel,self.kernel,offset,into@,r);
            }
        }
        r
    }

    open spec fn outside_error() -> Error { Error::Outside }

    open spec fn memory_allocator_ready(allocator: &Option<A>) -> bool {
        *allocator matches Some(a) && a.permitted_reservations().contains(a.reservations())
    }

    open spec fn memory_allocated(before: &Option<A>, after: &Option<A>, count: u64,
        r: Result<Vec<u8>,Error>) -> bool {
        let a = before.unwrap();
        let b = after.unwrap();
        let log = b.reservations();
        let event = log.last();
        &&& *after is Some
        &&& b.permitted_reservations() == a.permitted_reservations()
        &&& b.permitted_reservations().contains(log)
        &&& log == a.reservations().push(event)
        &&& event.0 == count
        &&& if r is Ok { event.1 is Some } else { r == Err(Error::Allocation) && event.1 is None }
    }

    open spec fn range_read(&self, end: &Self, at: u64, count: u64,
        r: Result<Vec<u8>,Error>) -> bool {
        &&& end.ready()
        &&& self.kernel.bytes() == end.kernel.bytes() && self.kernel.buffered() == end.kernel.buffered()
        &&& retains(&self.kernel,&end.kernel) && same_descriptor(&self.kernel,&end.kernel)
        &&& r != Err(Error::Outside)
        &&& r matches Ok(bytes) ==> bytes@ == self.kernel.bytes().subrange(at as int,at+count)
        &&& count <= usize::MAX && readable(self.kernel,end.kernel) && reserved(self.allocator,end.allocator) ==> r is Ok
        &&& exists|raw:Result<Vec<u8>,read::Error>|
            #[trigger] read::exact_effect((self.kernel,self.allocator),
                (end.kernel,end.allocator),(at,count),raw) && r == read_result(raw)
    }

    fn reserve(allocator: &mut Option<A>, count: usize) -> Result<Vec<u8>,Error> {
        read::reserve_bytes(allocator.as_mut().unwrap(),count).map_err(transfer)
    }

    closed spec fn mode_checked(&self, end: &Self, r: Result<(), Error>) -> bool {
        flag_event(self.kernel, end.kernel, r) && retains(&self.kernel, &end.kernel) &&
            self.allocator == end.allocator
    }

    closed spec fn range_written(&self, end: &Self, offset: u64, bytes: Seq<u8>, r: Result<(), Error>) -> bool {
        self.allocator == end.allocator &&
            retains(&self.kernel, &end.kernel) && write_attempt(self.kernel,end.kernel,offset,bytes,r) &&
            (writable(self.kernel,end.kernel) ==> r is Ok)
    }

    fn outside() -> Error { outside() }

    fn check_mode(&mut self) -> Result<(), Error> {
        positioned(&mut self.kernel)
    }

    fn write_range(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error> {
        broadcast use write_progress;
        let r = self.write_positioned(offset,bytes);
        proof {
            if writable(old(self).kernel,self.kernel) {
                write_progress(old(self).kernel,self.kernel,offset,bytes@,r);
            }
        }
        r
    }
}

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
    let (a,b,initial) = (&before.file,&after.file,before.size);
    let (checked,gate) = choose|checked:Backing<K,A>,gate:Result<(),Error>|
        #[trigger] a.mode_checked(&checked,gate) && match gate {
            Err(e) => *b == checked,
            Ok(()) => exists|snap:Backing<K,A>,read:Result<Vec<u8>,Error>|
                #[trigger] checked.range_read(&snap,0,initial,read) && match read {
                    Err(_) => *b == snap,
                    Ok(_) => actual matches Some((_,reply)) && match reply {
                        Err(_) | Ok(None) => *b == snap,
                        Ok(Some(bytes)) => exists|sized:Backing<K,A>,resize:Result<(),Error>|
                            #[trigger] rewrite::replacement(before,after,&snap,&sized,resize,bytes@,r),
                    },
                },
        };
    if gate is Err { mode_progress(a.kernel,b.kernel,gate); }
    let (snap,read) = choose|snap:Backing<K,A>,read:Result<Vec<u8>,Error>|
        #[trigger] checked.range_read(&snap,0,initial,read) && match read {
            Err(_) => *b == snap,
            Ok(_) => actual matches Some((_,reply)) && match reply {
                Err(_) | Ok(None) => *b == snap,
                Ok(Some(bytes)) => exists|sized:Backing<K,A>,resize:Result<(),Error>|
                    #[trigger] rewrite::replacement(before,after,&snap,&sized,resize,bytes@,r),
            },
        };
    if let Err(_) = read {
        let raw = choose|raw:Result<Vec<u8>,read::Error>|
            #[trigger] read::exact_effect((checked.kernel,checked.allocator),(b.kernel,b.allocator),(0,initial),raw)
                && read == read_result(raw);
        snapshot_progress((checked.kernel,checked.allocator),(b.kernel,b.allocator),(0,initial),raw);
    }
    if let Some((_,Ok(Some(bytes)))) = actual {
        let (sized,resize) = choose|sized:Backing<K,A>,resize:Result<(),Error>|
            #[trigger] rewrite::replacement(before,after,&snap,&sized,resize,bytes@,r);
        if resize is Err {
            let size = bytes.len() as u64;
            if flag_event(snap.kernel,b.kernel,resize) {
                mode_progress(snap.kernel,b.kernel,resize);
            } else {
                let check = choose|k:K| flag_event(snap.kernel,k,Ok(())) &&
                    #[trigger] truncate_effect(k,b.kernel,size,resize);
                assert(b.kernel.control().last() == b.kernel.control()[b.kernel.control().len()-1]);
            }
        }
        write_progress(sized.kernel,b.kernel,0,bytes@,r);
        assert(b.kernel.bytes() =~= bytes@);
    }
}

impl<K: Kernel,A:read::Allocator> Artifact<'_,K,A> {
    pub(crate) open spec fn image(&self) -> Seq<u8> {
        match self { Self::Bytes(bytes) => bytes@, Self::File(open) => open.file.kernel.bytes() }
    }

    pub(crate) open spec fn ready(&self) -> bool {
        match self { Self::Bytes(_) => true,
            Self::File(open) => open.size == open.file.kernel.bytes().len() && open.file.ready(),
        }
    }

    pub(crate) fn admitted_size(&self) -> (len:u64)
        requires self.ready(),
        ensures len == self.image().len(),
    {
        self.size()
    }

    fn file(inspection: &mut K, file: &u32, allocator: &mut Option<A>)
        -> (r: Result<Self,Error>)
        requires *file == old(inspection).slot(),
            *old(allocator) matches Some(a) && a.permitted_reservations().contains(a.reservations()),
        ensures
            inspected(old(inspection),final(inspection)),
            *final(allocator) == if r is Err { *old(allocator) } else { None },
            exists|status: Result<u64,admission::Rejection<Error>>|
                #[trigger] admission::admitted(final(inspection).events().skip(old(inspection).events().len() as int),
                    *file,None,status) && match (r,status) {
                    (Ok(Self::File(open)),Ok(size)) => open.size == size,
                    (Err(error),Err(cause)) => error == rejected(cause),
                    _ => false,
                },
            r matches Ok(Self::File(open)) ==> open.size == final(inspection).bytes().len() &&
                open.file.kernel == *final(inspection) && open.file.kernel.flags() & APPEND == 0 && open.file.ready(),
            r matches Ok(Self::File(open)) ==> open.file.allocator == old(allocator).unwrap(),
    {
        let size = inspect(inspection,file,None).map_err(admission_error)?;
        let file = Backing {
            kernel: *inspection,
            allocator: allocator.take().unwrap(),
        };
        Ok(Self::File(FileArtifact { file, size }))
    }

    pub(crate) fn check_edit_mode(&mut self) -> (r: Result<(),Error>)
        ensures final(self).image() == old(self).image(), final(self).ready() == old(self).ready(),
            final(self).descriptor() == old(self).descriptor(),
            final(self).memory() == old(self).memory(), final(self).buffered() == old(self).buffered(),
            match (&*old(self),&*final(self)) {
                (Self::Bytes(a),Self::Bytes(b)) => *final(self) == *old(self) && a@ == b@ && r == Ok(()),
                (Self::File(a),Self::File(b)) => a.size == b.size && flag_event(a.file.kernel,b.file.kernel,r)
                    && retains(&a.file.kernel,&b.file.kernel)
                    && a.file.allocator == b.file.allocator,
                _ => false,
            },
    { self.check_storage_mode() }

    pub(crate) fn write(&mut self, offset:u64, bytes:&[u8]) -> (r:Result<(),Error>)
        requires old(self).ready(),
        ensures final(self).ready(), final(self).image().len() == old(self).image().len(),
            final(self).descriptor() == old(self).descriptor(),
            final(self).memory() == old(self).memory(), final(self).buffered() == old(self).buffered(),
            if offset + bytes.len() > old(self).image().len() {
                r == Err(Error::Outside) && final(self).image() == old(self).image() &&
                    (match (&*old(self),&*final(self)) {
                        (Self::File(before),Self::File(after)) => *before == *after,
                        _ => true,
                    })
            } else {
                &&& old(self).memory() ==> r is Ok
                &&& positioned_write(old(self).image(),offset,bytes@,final(self).image(),old(self).buffered(),r)
                &&& match (&*old(self),&*final(self)) {
                    (Self::File(before),Self::File(after)) => before.file.allocator == after.file.allocator &&
                        retains(&before.file.kernel,&after.file.kernel) &&
                        write_attempt(before.file.kernel,after.file.kernel,offset,bytes@,r) &&
                        (writable(before.file.kernel,after.file.kernel) ==> r is Ok),
                    _ => true,
                }
            },
    { self.write_storage(offset,bytes) }

    pub(crate) open spec fn descriptor(&self) -> Option<(u32,int,int,bool)> {
        match self {
            Self::Bytes(_) => None,
            Self::File(open) => Some((open.file.kernel.slot(),open.file.kernel.description(),
                open.file.kernel.offset(),open.file.kernel.close_on_exec())),
        }
    }

    pub(crate) open spec fn memory(&self) -> bool { self is Bytes }

    pub(crate) open spec fn buffered(&self) -> bool {
        match self { Self::Bytes(_) => true, Self::File(open) => open.file.kernel.buffered() }
    }
}

}
