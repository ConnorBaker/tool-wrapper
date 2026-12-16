//! Public descriptor admission and artifact mutation through the native operations.

use crate::artifact_admission::{self as admission, Inspection as _};
use crate::artifact_exact_write::{self as write, pwrite};
use crate::elf_exact_read::pread;
use crate::elf_exact_read::{self as read, Reader as _};
use crate::file_bytes::positioned_write;
use crate::rewrite;
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::libc::EINTR;
use crate::transfers::{History as _, advancing};
use vstd::prelude::*;

verus! {

pub(crate) const F_GETFL: u32 = 3;
pub(crate) const APPEND: u32 = 0o2000;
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
    StagingNamesExhausted { parent: Ghost<Seq<u8>> },
    Other(u64),
}

pub(crate) fn outside() -> (e: Error)
    ensures e == Error::Outside,
{ Error::Outside }

fn interrupted(error: &Error) -> (r:bool)
    ensures r == (*error == Error::Os(EINTR)),
{ match *error { Error::Os(errno) => errno == EINTR, _ => false } }

fn size_error<T>(_: T) -> (e: Error)
    ensures e == Error::InvalidSize,
{ Error::InvalidSize }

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
type WriteFrame = (u32,Seq<Control>,Seq<pread::Call>,nat);

pub(crate) open spec fn transfers_unchanged<K:pread::Kernel+pwrite::Kernel>(before:&K,after:&K) -> bool {
    &&& pread::Kernel::calls(before) == pread::Kernel::calls(after)
    &&& pwrite::Kernel::calls(before) == pwrite::Kernel::calls(after)
    &&& pread::Kernel::errno_reads(before) == pread::Kernel::errno_reads(after)
    &&& pwrite::Kernel::errno_reads(before) == pwrite::Kernel::errno_reads(after)
}

pub(crate) trait Kernel: pread::Kernel<ReadFrame=ReadFrame> + pwrite::Kernel<WriteFrame=WriteFrame> + Copy {
    spec fn control(&self) -> Seq<Control>;
    spec fn flags(&self) -> u32;
    spec fn resize_interruptions(&self, fd: u32, size: i64) -> nat;

    // A descriptor at any phase can provide its permitted-positioned-call state.
    proof fn live(&self)
        ensures pread::Scoped(*self).permitted_calls().contains(pread::Scoped(*self).calls()),
            self.read_frame() == (self.buffered(),self.flags(),self.control(),
                pwrite::Kernel::calls(self),pwrite::Kernel::errno_reads(self)),
            self.write_frame() == (self.flags(),self.control(),pread::Kernel::calls(self),pread::Kernel::errno_reads(self)),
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

    fn ftruncate64(&mut self, fd: u32, size: i64) -> (r: Result<(),Error>)
        requires fd == old(self).slot(), 0 <= size, old(self).flags() & APPEND == 0,
        ensures transfers_unchanged(old(self),final(self)), same_descriptor(old(self), final(self)),
            final(self).flags() == old(self).flags(), final(self).buffered() == old(self).buffered(),
            final(self).control() == old(self).control().push(Control::Resize(fd,size,r)),
            r == Err(Error::Os(EINTR)) ==> final(self).resize_interruptions(fd,size) < old(self).resize_interruptions(fd,size),
            final(self).bytes() == if r is Ok { rewrite::resized(old(self).bytes(), size as u64) } else { old(self).bytes() },
            r matches Err(e) ==> e is Os;
}

// Earlier control, pread and pwrite observations survive each returning operation.
pub(crate) open spec fn retains<K:Kernel>(before:&K, after:&K) -> bool {
    &&& before.flags() == after.flags()
    &&& before.control().is_prefix_of(after.control())
    &&& pread::Kernel::calls(before).is_prefix_of(pread::Kernel::calls(after))
    &&& pwrite::Kernel::calls(before).is_prefix_of(pwrite::Kernel::calls(after))
    &&& pread::Kernel::errno_reads(before) <= pread::Kernel::errno_reads(after)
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

struct FileInspection<K: Kernel> { native: K, origin: Ghost<K> }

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

impl<K: Kernel> FileInspection<K> {
    #[verifier::type_invariant]
    spec fn stable(self) -> bool { inspected(&self.origin@,&self.native) }
}

proof fn advance<K: Kernel>(before: FileInspection<K>, after: FileInspection<K>)
    requires before.stable(), before.origin == after.origin,
        same_descriptor(&before.native,&after.native), before.native.bytes() == after.native.bytes(),
        before.native.flags() == after.native.flags(), before.native.buffered() == after.native.buffered(),
        transfers_unchanged(&before.native,&after.native),
        after.native.control() == before.native.control().push(after.native.control().last()),
        observed(&before.origin@,after.native.control().last()),
    ensures after.stable(),
{
    assert forall|i:int| before.origin@.control().len() <= i < after.native.control().len()
        implies observed(&before.origin@,#[trigger] after.native.control()[i]) by {
        if i < before.native.control().len() { assert(after.native.control()[i] == before.native.control()[i]); }
        else { assert(after.native.control()[i] == after.native.control().last()); }
    }
}

impl<K: Kernel> admission::Inspection<u32,Error> for FileInspection<K> {
    type Frame = K;
    closed spec fn frame(&self) -> K { self.origin@ }
    closed spec fn events(&self) -> Seq<admission::Observation<u32,Error>> {
        self.native.control().map_values(|c:Control| observation(c))
    }

    fn metadata(&mut self, file: &u32) -> (r: Result<(bool,u64),Error>) {
        proof { use_type_invariant(&*self); }
        let ghost before = *self;
        let stat = self.native.fstat(*file);
        proof {
            advance(before,*self);
            assert(self.events() =~= before.events().push(observation(self.native.control().last())));
        }
        let metadata = stat?;
        Ok((metadata.st_mode & KIND == REGULAR, #[verifier::truncate] (metadata.st_size as u64)))
    }

    fn appends(&mut self, file: &u32) -> (r: Result<bool,Error>) {
        proof { use_type_invariant(&*self); }
        let ghost before = *self;
        let result = appends_at(&mut self.native, *file);
        proof {
            advance(before,*self);
            assert(self.events() =~= before.events().push(observation(self.native.control().last())));
        }
        result
    }
}

fn inspect<K:Kernel>(io:&mut FileInspection<K>, file:&u32, expected:Option<u64>)
    -> (r:Result<u64,admission::Rejection<Error>>)
    requires *file == old(io).origin@.slot(), old(io).native == old(io).origin@,
    ensures
        inspected(&old(io).native,&final(io).native),
        admission::admitted(final(io).events().skip(old(io).events().len() as int), *file,expected,r),
        r matches Ok(size) ==> size == final(io).native.bytes().len() && final(io).native.flags() & APPEND == 0,
{
    let status = admission::admit(io,file,expected);
    proof {
        use_type_invariant(&*io);
        if let Ok(size) = status {
            let at = old(io).events().len() as int;
            let events = io.events().skip(at);
            let history = io.native.control();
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
    pub(crate) operations: Ghost<Seq<rewrite::Operation<Error>>>,
}

pub(crate) type FileArtifact<K, A> = crate::artifact_storage::FileStorage<Backing<K, A>>;
pub(crate) type Artifact<'a, K, A> = crate::artifact_storage::Storage<&'a mut [u8], Backing<K, A>>;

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
    let prior = pread::Scoped(before).calls();
    let calls = pread::Scoped(after).calls();
    &&& pread::Scoped(after).follows(&pread::Scoped(before))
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
        #[trigger] pwrite::writing(&pwrite::Scoped(checked),&pwrite::Scoped(after),offset,bytes,raw) &&
            flag_event(before,checked,Ok(())) && pwrite::Scoped(after).follows(&pwrite::Scoped(checked))
            && checked.control() == after.control()
            && checked.flags() == after.flags() && pread::Kernel::calls(&checked) == pread::Kernel::calls(&after)
            && pread::Kernel::errno_reads(&checked) == pread::Kernel::errno_reads(&after) && result == write_result(raw)
}

// Conditions on individual replies, including when there were no calls.
// No result, logical operation or number of transfers is assumed.
pub(crate) open spec fn readable<K:Kernel>(a:K,b:K) -> bool {
    advancing(pread::Kernel::calls(&a).len(),pread::Kernel::calls(&b))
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
    pread::progress(&pread::Scoped(a),&pread::Scoped(b),at as int,at+bytes.len(),read_status(r));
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
            #[trigger] pwrite::writing(&pwrite::Scoped(checked),&pwrite::Scoped(b),at,bytes,raw) &&
            flag_event(a,checked,Ok(())) && r == write_result(raw);
        pwrite::progress(&pwrite::Scoped(checked),&pwrite::Scoped(b),at,bytes,raw);
    }
}

pub(crate) proof fn snapshot_progress<K:Kernel,A:read::Allocator>(
    a:(pread::Scoped<K>,A), b:(pread::Scoped<K>,A), request:(u64,u64), r:Result<Vec<u8>,read::Error>,
)
    requires read::exact_effect(a,b,request,r), readable(a.0.0,b.0.0), reserved(a.1,b.1),
    ensures r matches Err(e) ==> request.1 > usize::MAX && e == read::Error::AddressRange,
{
    if let Err(e) = r {
        if request.1 <= usize::MAX {
            assert(b.1.reservations().last() == b.1.reservations()[a.1.reservations().len() as int]);
            pread::progress(&a.0,&b.0,request.0 as int,request.0+request.1,Err(e));
        }
    }
}

spec fn retries(calls:Seq<Control>, from:int, fd:u32, size:i64) -> bool {
    forall|i:int| from <= i < calls.len() ==>
        #[trigger] calls[i] == Control::Resize(fd,size,Err(Error::Os(EINTR)))
}

spec fn truncate_effect<K:Kernel>(before:K, after:K, size:u64, r:Result<(),Error>) -> bool {
    &&& before.flags() == after.flags()
    &&& transfers_unchanged(&before,&after)
    &&& before.control().is_prefix_of(after.control())
    &&& if size > i64::MAX {
        r == Err(Error::InvalidSize) && before == after
    } else {
        &&& before.control().len() < after.control().len()
        &&& retries(after.control().drop_last(),before.control().len() as int,before.slot(),size as i64)
        &&& after.control().last() == Control::Resize(before.slot(),size as i64,r)
        &&& r != Err(Error::Os(EINTR))
    }
}

impl<K: Kernel,A: read::Allocator> Backing<K,A> {
    pub(crate) open spec fn ready(&self) -> bool {
        self.allocator.permitted_reservations().contains(self.allocator.reservations())
    }

    pub(crate) fn read_file(&mut self, offset: u64, count: u64) -> (r: Result<Vec<u8>,Error>)
        requires old(self).ready(), offset + count <= old(self).kernel.bytes().len(),
            offset + count <= u64::MAX,
        ensures final(self).ready(), final(self).operations == old(self).operations,
            final(self).kernel.bytes() == old(self).kernel.bytes(),
            retains(&old(self).kernel,&final(self).kernel),
            same_descriptor(&old(self).kernel,&final(self).kernel),
            final(self).kernel.buffered() == old(self).kernel.buffered(),
            exists|exact_result: Result<Vec<u8>,read::Error>|
                #[trigger] read::exact_effect((pread::Scoped(old(self).kernel),old(self).allocator),
                    (pread::Scoped(final(self).kernel),final(self).allocator),(offset,count),exact_result)
                && r == read_result(exact_result),
            count <= usize::MAX && readable(old(self).kernel,final(self).kernel) &&
                reserved(old(self).allocator,final(self).allocator) ==> r is Ok,
            r matches Ok(bytes) ==> bytes@ == old(self).kernel.bytes().subrange(offset as int,offset+count),
    {
        let mut reader = pread::Scoped(self.kernel);
        proof { reader.0.live(); }
        let result = read::read_file(&mut reader, &mut self.allocator, offset, count);
        self.kernel = reader.0;
        proof { old(self).kernel.live(); self.kernel.live(); }
        let projected = result.map_err(transfer);
        proof {
            assert(projected == read_result(result));
            if count <= usize::MAX && readable(old(self).kernel,self.kernel) && reserved(old(self).allocator,self.allocator) {
                snapshot_progress((pread::Scoped(old(self).kernel),old(self).allocator),
                    (pread::Scoped(self.kernel),self.allocator),(offset,count),result);
            }
        }
        projected
    }

    pub(crate) fn read_into(&mut self, into: &mut [u8], offset: u64) -> (r: Result<(),Error>)
        requires offset + old(into).len() <= old(self).kernel.bytes().len(),
            offset + old(into).len() <= u64::MAX,
        ensures final(self).ready() == old(self).ready(), final(self).operations == old(self).operations,
            final(self).kernel.bytes() == old(self).kernel.bytes(),
            retains(&old(self).kernel,&final(self).kernel),
            same_descriptor(&old(self).kernel,&final(self).kernel),
            final(self).kernel.buffered() == old(self).kernel.buffered(),
            final(into).len() == old(into).len(), final(self).allocator == old(self).allocator,
            old(self).kernel.read_frame() == final(self).kernel.read_frame(),
            read_attempt(old(self).kernel,final(self).kernel,offset,final(into)@,r),
            readable(old(self).kernel,final(self).kernel) ==> r is Ok,
            r is Ok ==> final(into)@ == old(self).kernel.bytes().subrange(offset as int,offset+old(into).len()),
            r matches Err(e) ==> e is Os || e == Error::UnexpectedEof,
    {
        let mut reader = pread::Scoped(self.kernel);
        proof { reader.0.live(); }
        let result = read::exact(&mut reader, into, offset);
        self.kernel = reader.0;
        proof { old(self).kernel.live(); self.kernel.live(); }
        let r = result.map_err(transfer);
        proof {
            if readable(old(self).kernel,self.kernel) {
                read_progress(old(self).kernel,self.kernel,offset,into@,r);
            }
        }
        r
    }

    fn write_positioned(&mut self, offset: u64, bytes: &[u8]) -> (r: Result<(),Error>)
        requires offset + bytes.len() <= old(self).kernel.bytes().len(), offset + bytes.len() <= u64::MAX,
        ensures final(self).ready() == old(self).ready(), final(self).operations == old(self).operations,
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
        let (result, writer) = pwrite::write_file(self.kernel, bytes, offset);
        self.kernel = writer.0;
        let out = written_result(result);
        proof {
            checked.live();
            self.kernel.live();
            assert(pwrite::writing(&pwrite::Scoped(checked),&pwrite::Scoped(self.kernel),offset,bytes@,result));
        }
        out
    }

    #[verifier::loop_isolation(false)]
    fn set_len(&mut self, size: u64) -> (r: Result<(),Error>)
        requires old(self).kernel.flags() & APPEND == 0,
        ensures final(self).ready() == old(self).ready(), final(self).operations == old(self).operations,
            final(self).allocator == old(self).allocator,
            same_descriptor(&old(self).kernel,&final(self).kernel),
            final(self).kernel.buffered() == old(self).kernel.buffered(),
            final(self).kernel.bytes() == if r is Ok {
                rewrite::resized(old(self).kernel.bytes(), size)
            } else { old(self).kernel.bytes() },
            truncate_effect(old(self).kernel,final(self).kernel,size,r),
    {
        let ghost wanted = size;
        let size: i64 = size.try_into().map_err(size_error)?;
        let kernel = &mut self.kernel;
        let fd = kernel.raw_slot();
        loop
            invariant fd == kernel.slot(), 0 <= size, kernel.flags() == old(self).kernel.flags(),
                transfers_unchanged(&old(self).kernel,kernel),
                same_descriptor(&old(self).kernel,kernel), kernel.bytes() == old(self).kernel.bytes(),
                kernel.buffered() == old(self).kernel.buffered(), size as int == wanted,
                old(self).kernel.control().is_prefix_of(kernel.control()),
                retries(kernel.control(),old(self).kernel.control().len() as int,fd,size),
            decreases kernel.resize_interruptions(fd,size),
        {
            let ghost prior = kernel.control();
            match kernel.ftruncate64(fd,size) {
                Err(ref error) if interrupted(error) => {},
                result => return result,
            }
            proof {
                assert forall|i:int| old(self).kernel.control().len() <= i < kernel.control().len()
                    implies #[trigger] kernel.control()[i] == Control::Resize(fd,size,Err(Error::Os(EINTR))) by {
                    if i < prior.len() { assert(kernel.control()[i] == prior[i]); }
                }
            }
        }
    }
}

spec fn resize_attempt<K:Kernel>(before:K, after:K, size:u64, r:Result<(),Error>) -> bool {
    ||| r is Err && flag_event(before,after,r)
    ||| exists|checked:K| flag_event(before,checked,Ok(())) &&
        #[trigger] truncate_effect(checked,after,size,r)
}

impl rewrite::FixedSizeError for Error {
    closed spec fn length_error() -> Self { Self::WrongLength }
    fn wrong_length() -> Self { Self::WrongLength }
}

impl<K: Kernel,A: read::Allocator> rewrite::Backing for Backing<K,A> {
    open spec fn ready(&self) -> bool { self.ready() }
    open spec fn descriptor(&self) -> Option<(u32,int,int,bool)> {
        Some((self.kernel.slot(),self.kernel.description(),self.kernel.offset(),self.kernel.close_on_exec()))
    }
    open spec fn image(&self) -> Seq<u8> { self.kernel.bytes() }
    closed spec fn buffered(&self) -> bool { self.kernel.buffered() }
    closed spec fn operations(&self) -> Seq<rewrite::Operation<Error>> { self.operations@ }
    closed spec fn witnessed(&self, end:&Self) -> bool { self.history(end) }
    type Error = Error;

    fn snapshot(&mut self, size: u64) -> (r: Result<Vec<u8>,Error>) {
        let result = self.read_file(0,size);
        let ghost observation = rewrite::Operation::Read(size,match result { Ok(_) => Ok(()), Err(e) => Err(e) });
        proof {
            if let Ok(bytes) = &result { assert(bytes@ =~= self.kernel.bytes().take(size as int)); }
        }
        self.operations = Ghost(self.operations@.push(observation));
        proof {
            let raw = choose|raw:Result<Vec<u8>,read::Error>|
                #[trigger] read::exact_effect((pread::Scoped(old(self).kernel),old(self).allocator),
                    (pread::Scoped(self.kernel),self.allocator),(0,size),raw) && result == read_result(raw);
            assert(observation == rewrite::Operation::Read(size,match read_result(raw) { Ok(_) => Ok(()), Err(e) => Err(e) }));
            old(self).extend(self,observation);
        }
        result
    }

    fn resize(&mut self, size: u64) -> (r: Result<(),Error>) {
        let result = self.resize_checked(size);
        self.operations = Ghost(self.operations@.push(rewrite::Operation::Resize(size,result)));
        proof { old(self).extend(self,rewrite::Operation::Resize(size,result)); }
        result
    }

    fn write(&mut self, offset: u64, bytes: &[u8]) -> (r: Result<(),Error>) {
        let result = self.write_positioned(offset,bytes);
        self.operations = Ghost(self.operations@.push(rewrite::Operation::Write(offset,bytes@,result)));
        proof { old(self).extend(self,rewrite::Operation::Write(offset,bytes@,result)); }
        result
    }
}

impl<K: Kernel,A: read::Allocator> crate::artifact_storage::PositionedRead for Backing<K,A> {
    type Error = Error;
    type State = Backing<K,A>;
    type Allocator = Option<A>;

    open spec fn state(&self) -> Self::State { *self }
    open spec fn extent(state: Self::State) -> nat { state.kernel.bytes().len() }
    open spec fn snapshot_ready(state: Self::State) -> bool { state.ready() }
    open spec fn outside_error() -> Error { Error::Outside }

    open spec fn exact_read(a: Self::State, b: Self::State, at: u64, output: Seq<u8>,
        r: Result<(),Error>) -> bool {
        &&& a.ready() == b.ready()
        &&& b.kernel.bytes() == a.kernel.bytes()
        &&& a.allocator == b.allocator && a.operations == b.operations
        &&& same_descriptor(&a.kernel,&b.kernel) && a.kernel.buffered() == b.kernel.buffered()
        &&& retains(&a.kernel,&b.kernel) && read_attempt(a.kernel,b.kernel,at,output,r)
        &&& readable(a.kernel,b.kernel) ==> r is Ok
        &&& r is Ok ==> output == a.kernel.bytes().subrange(at as int,at+output.len())
        &&& r matches Err(e) ==> e is Os || e == Error::UnexpectedEof
    }

    open spec fn memory_allocator_ready(allocator: &Option<A>) -> bool {
        *allocator matches Some(a) && a.permitted_reservations().contains(a.reservations())
    }

    open spec fn memory_allocated(before: &Option<A>, after: &Option<A>, count: usize,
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

    open spec fn range_read(a: Self::State, b: Self::State, at: u64, count: u64,
        r: Result<Vec<u8>,Error>) -> bool {
        &&& b.ready()
        &&& a.operations == b.operations
        &&& a.kernel.bytes() == b.kernel.bytes() && a.kernel.buffered() == b.kernel.buffered()
        &&& retains(&a.kernel,&b.kernel) && same_descriptor(&a.kernel,&b.kernel)
        &&& r != Err(Error::Outside)
        &&& r matches Ok(bytes) ==> bytes@ == a.kernel.bytes().subrange(at as int,at+count)
        &&& count <= usize::MAX && readable(a.kernel,b.kernel) && reserved(a.allocator,b.allocator) ==> r is Ok
        &&& exists|raw:Result<Vec<u8>,read::Error>|
            #[trigger] read::exact_effect((pread::Scoped(a.kernel),a.allocator),
                (pread::Scoped(b.kernel),b.allocator),(at,count),raw) && r == read_result(raw)
    }

    fn reserve(allocator: &mut Option<A>, count: usize) -> Result<Vec<u8>,Error> {
        read::reserve_bytes(allocator.as_mut().unwrap(),count).map_err(transfer)
    }

    fn read_owned(&mut self, offset: u64, count: u64) -> Result<Vec<u8>,Error> {
        self.read_file(offset,count)
    }

    fn outside() -> Error { outside() }

    fn read_into(&mut self, offset: u64, into: &mut [u8]) -> Result<(),Error> {
        Backing::read_into(self,into,offset)
    }
}

impl<K: Kernel,A: read::Allocator> crate::artifact_storage::Positioned for Backing<K,A> {
    closed spec fn outside_error() -> Error { Error::Outside }

    closed spec fn mode_checked(&self, end: &Self, r: Result<(), Error>) -> bool {
        flag_event(self.kernel, end.kernel, r) && retains(&self.kernel, &end.kernel) &&
            self.allocator == end.allocator && self.operations == end.operations
    }

    closed spec fn range_written(&self, end: &Self, offset: u64, bytes: Seq<u8>, r: Result<(), Error>) -> bool {
        self.operations == end.operations && self.allocator == end.allocator &&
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

impl<K: Kernel,A: read::Allocator> Backing<K,A> {
    spec fn observes(&self, after:&Self, op:rewrite::Operation<Error>) -> bool {
        match op {
            rewrite::Operation::Read(size,r) => exists|raw:Result<Vec<u8>,read::Error>|
                #[trigger] read::exact_effect((pread::Scoped(self.kernel),self.allocator),
                    (pread::Scoped(after.kernel),after.allocator),(0,size),raw) &&
                r == match read_result(raw) { Ok(_) => Ok(()), Err(e) => Err(e) },
            rewrite::Operation::Resize(size,r) => {
                &&& self.allocator == after.allocator
                &&& same_descriptor(&self.kernel,&after.kernel)
                &&& self.kernel.buffered() == after.kernel.buffered()
                &&& after.kernel.bytes() == if r is Ok {
                    rewrite::resized(self.kernel.bytes(),size)
                } else { self.kernel.bytes() }
                &&& resize_attempt(self.kernel,after.kernel,size,r)
            },
            rewrite::Operation::Write(offset,bytes,r) => self.allocator == after.allocator &&
                write_attempt(self.kernel,after.kernel,offset,bytes,r),
        }
    }

    // Each operation starts exactly where its predecessor stopped.
    spec fn history(&self, end:&Self) -> bool
        decreases end.operations@.len(),
    {
        &&& retains(&self.kernel,&end.kernel)
        &&& self.allocator.reservations().is_prefix_of(end.allocator.reservations())
        &&& exists|prev: Self| #[trigger] prev.observes(end,end.operations@.last()) &&
            end.operations@ == prev.operations@.push(end.operations@.last()) &&
            (prev == *self || self.history(&prev))
    }

    proof fn extend(&self, end:&Self, op:rewrite::Operation<Error>)
        requires self.observes(end,op), end.operations@ == self.operations@.push(op),
        ensures rewrite::Backing::witnessed(self,end),
            forall|start:&Self| rewrite::Backing::witnessed(start,self) ==> #[trigger] rewrite::Backing::witnessed(start,end),
    {
        self.kernel.live();
        end.kernel.live();
        assert(retains(&self.kernel,&end.kernel));
        assert forall|start:&Self| start == self || rewrite::Backing::witnessed(start,self)
            implies #[trigger] rewrite::Backing::witnessed(start,end) by {
            assert(self.observes(end,end.operations@.last()));
        }
    }

    // A refusal at any stage ends the rewrite. Its last operation must
    // therefore account for any failure independent of the editor.
    proof fn last_progress(&self,end:&Self)
        requires self.history(end), readable(self.kernel,end.kernel), writable(self.kernel,end.kernel),
            reserved(self.allocator,end.allocator),
        ensures match end.operations@.last() {
            rewrite::Operation::Read(n,r) => n <= usize::MAX ==> r is Ok,
            rewrite::Operation::Resize(n,r) => n <= i64::MAX ==> r is Ok,
            rewrite::Operation::Write(_,_,r) => r is Ok,
        },
    {
        let op = end.operations@.last();
        let prev = choose|prev:Self| #[trigger] prev.observes(end,op) &&
            (prev == *self || self.history(&prev));
        assert(writable(prev.kernel,end.kernel));
        match op {
            rewrite::Operation::Read(n,r) if n <= usize::MAX => {
                let raw = choose|raw:Result<Vec<u8>,read::Error>|
                    #[trigger] read::exact_effect((pread::Scoped(prev.kernel),prev.allocator),
                        (pread::Scoped(end.kernel),end.allocator),(0,n),raw) &&
                    r == match read_result(raw) { Ok(_) => Ok(()), Err(e) => Err(e) };
                snapshot_progress((pread::Scoped(prev.kernel),prev.allocator),
                    (pread::Scoped(end.kernel),end.allocator),(0,n),raw);
            },
            rewrite::Operation::Resize(n,r) if n <= i64::MAX => {
                if r is Err && flag_event(prev.kernel,end.kernel,r) {
                    mode_progress(prev.kernel,end.kernel,r);
                } else {
                    let checked = choose|k:K| flag_event(prev.kernel,k,Ok(())) &&
                        #[trigger] truncate_effect(k,end.kernel,n,r);
                    assert(end.kernel.control().last() == end.kernel.control()[end.kernel.control().len()-1]);
                }
            },
            rewrite::Operation::Write(at,bytes,r) => write_progress(prev.kernel,end.kernel,at,bytes,r),
            _ => (),
        }
    }

    fn resize_checked(&mut self, size:u64) -> (r:Result<(),Error>)
        ensures final(self).operations == old(self).operations,
            old(self).observes(final(self),rewrite::Operation::Resize(size,r)),
    {
        positioned(&mut self.kernel)?;
        self.set_len(size)
    }
}

// The mode gate and the snapshot are consecutive operations on one descriptor.
// Interpret just this invocation's suffix, retaining any previous rewrite.
#[verifier::prophetic]
pub(crate) closed spec fn rewritten<K:Kernel,A:read::Allocator,C:FnOnce(&[u8])->rewrite::Decision<Error>>(
    before:&Backing<K,A>, after:&Backing<K,A>, initial:u64, size:u64, edit:C,
    actual:rewrite::Actual<Error>, r:Result<(),Error>,
) -> bool {
    &&& retains(&before.kernel,&after.kernel)
    &&& exists|checked:Backing<K,A>,gate:Result<(),Error>|
        #[trigger] flag_event(before.kernel,checked.kernel,gate) &&
        checked.operations == before.operations && checked.allocator == before.allocator &&
        match gate {
            Err(e) => r == Err(e) && *after == checked && size == initial && actual is None,
            Ok(()) => rewrite::Backing::witnessed(&checked,after) &&
                before.operations@.is_prefix_of(after.operations@) &&
                rewrite::finished(edit,actual,initial,size,before.kernel.bytes(),after.kernel.bytes(),
                    before.kernel.buffered(),after.operations@.skip(before.operations@.len() as int),r),
        }
}

pub(crate) proof fn rewrite_progress<K:Kernel,A:read::Allocator,C:FnOnce(&[u8])->rewrite::Decision<Error>>(
    a:&Backing<K,A>, b:&Backing<K,A>, initial:u64, size:u64, edit:C,
    actual:rewrite::Actual<Error>, r:Result<(),Error>,
)
    requires rewritten(a,b,initial,size,edit,actual,r), initial == a.kernel.bytes().len(), initial <= usize::MAX,
        readable(a.kernel,b.kernel), writable(a.kernel,b.kernel), reserved(a.allocator,b.allocator),
        actual matches Some((_,Ok(Some(bytes)))) ==> bytes@.len() <= i64::MAX,
    ensures actual matches Some((input,reply)) && input == a.kernel.bytes() && rewrite::returned(edit,input,reply)
        && match reply {
            Ok(Some(bytes)) => r is Ok && b.kernel.bytes() == bytes@ && size == bytes.len(),
            Ok(None) => r is Ok && b.kernel.bytes() == input && size == initial,
            Err(e) => r == Err(e) && b.kernel.bytes() == input && size == initial,
        },
{
    let ops = b.operations@.skip(a.operations@.len() as int);
    let (checked,gate) = choose|checked:Backing<K,A>,gate:Result<(),Error>|
        #[trigger] flag_event(a.kernel,checked.kernel,gate) &&
        checked.operations == a.operations && checked.allocator == a.allocator &&
        match gate {
            Err(e) => *b == checked,
            Ok(()) => rewrite::Backing::witnessed(&checked,b) &&
                rewrite::finished(edit,actual,initial,size,a.kernel.bytes(),b.kernel.bytes(),a.kernel.buffered(),ops,r),
        };
    if gate is Err { mode_progress(a.kernel,b.kernel,gate); }
    checked.last_progress(b);
    assert(a.kernel.bytes().take(initial as int) =~= a.kernel.bytes());
    assert(b.operations@.last() == ops[ops.len()-1]);
    if let Some((_,Ok(Some(bytes)))) = actual {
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
        proof {
            if let Self::File(open) = self { open.stored_size_field(); }
        }
        self.size()
    }

    fn file(inspection: &mut FileInspection<K>, file: &u32, allocator: &mut Option<A>)
        -> (r: Result<Self,Error>)
        requires *file == old(inspection).origin@.slot(),
            old(inspection).native == old(inspection).origin@,
            *old(allocator) matches Some(a) && a.permitted_reservations().contains(a.reservations()),
        ensures
            inspected(&old(inspection).native,&final(inspection).native),
            *final(allocator) == if r is Err { *old(allocator) } else { None },
            exists|status: Result<u64,admission::Rejection<Error>>|
                #[trigger] admission::admitted(final(inspection).events().skip(old(inspection).events().len() as int),
                    *file,None,status) && match (r,status) {
                    (Ok(Self::File(open)),Ok(size)) => open.size == size,
                    (Err(error),Err(cause)) => error == rejected(cause),
                    _ => false,
                },
            r matches Ok(Self::File(open)) ==> open.size == final(inspection).native.bytes().len() &&
                open.file.kernel == final(inspection).native && open.file.kernel.flags() & APPEND == 0 && open.file.ready(),
            r matches Ok(Self::File(open)) ==> open.file.allocator == old(allocator).unwrap(),
            r matches Ok(Self::File(open)) ==> open.file.operations@.len() == 0,
    {
        let size = inspect(inspection,file,None).map_err(admission_error)?;
        let file = Backing {
            kernel: inspection.native,
            allocator: allocator.take().unwrap(),
            operations: Ghost(Seq::empty()),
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
                    && a.file.allocator == b.file.allocator && a.file.operations == b.file.operations,
                _ => false,
            },
    { self.check_storage_mode() }

    pub(crate) fn read_exact_at(&mut self, offset:u64, into:&mut [u8]) -> (r:Result<(),Error>)
        requires old(self).ready(),
        ensures final(self).image() == old(self).image(), final(self).ready(),
            final(self).descriptor() == old(self).descriptor(),
            final(self).memory() == old(self).memory(), final(self).buffered() == old(self).buffered(),
            final(into).len() == old(into).len(),
            if offset + old(into).len() <= old(self).image().len() {
                (old(self).memory() ==> r is Ok) &&
                (r is Ok ==> final(into)@ == old(self).image().subrange(offset as int,offset+old(into).len())) &&
                (r matches Err(e) ==> e is Os || e == Error::UnexpectedEof) &&
                match (&*old(self),&*final(self)) {
                    (Self::File(before),Self::File(after)) => before.file.allocator == after.file.allocator &&
                        before.file.operations == after.file.operations &&
                        retains(&before.file.kernel,&after.file.kernel) &&
                        read_attempt(before.file.kernel,after.file.kernel,offset,final(into)@,r) &&
                        (readable(before.file.kernel,after.file.kernel) ==> r is Ok),
                    _ => true,
                }
            } else { r == Err(Error::Outside) && final(into)@ == old(into)@ && *final(self) == *old(self) },
    {
        let mut reader = match self {
            Self::Bytes(bytes) => crate::artifact_storage::Storage::Bytes(&**bytes),
            Self::File(open) => crate::artifact_storage::Storage::File(crate::artifact_storage::FileStorage {
                file: &mut open.file,
                size: open.size,
            }),
        };
        reader.read_exact(offset,into)
    }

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
                        before.file.operations == after.file.operations &&
                        retains(&before.file.kernel,&after.file.kernel) &&
                        write_attempt(before.file.kernel,after.file.kernel,offset,bytes@,r) &&
                        (writable(before.file.kernel,after.file.kernel) ==> r is Ok),
                    _ => true,
                }
            },
    { self.write_storage(offset,bytes) }

    pub(crate) fn rewrite<C: FnOnce(&[u8]) -> rewrite::Decision<Error>>(
        &mut self, edit:C, actual:&mut Ghost<rewrite::Actual<Error>>,
    ) -> (r:Result<(),Error>)
        requires old(self).ready(), old(actual)@ is None, rewrite::callable(edit,old(self).image()),
        ensures final(self).ready(), final(self).descriptor() == old(self).descriptor(),
            final(self).buffered() == old(self).buffered(),
            match (&*old(self),&*final(self)) {
                (Self::Bytes(before),Self::Bytes(after)) => rewrite::fixed(edit,final(actual)@,before@,after@,r),
                (Self::File(before),Self::File(after)) => rewritten(&before.file,&after.file,
                    before.size,after.size,edit,final(actual)@,r),
                _ => false,
            },
    {
        let r = self.rewrite_storage(edit,actual);
        proof {
            if let (Self::File(before),Self::File(after)) = (&*old(self),&*self) {
                let (checked,gate) = choose|checked:Backing<K,A>,gate:Result<(),Error>|
                    #[trigger] crate::artifact_storage::Positioned::mode_checked(&before.file,&checked,gate) &&
                    match gate {
                        Err(e) => r == Err(e) && after.file == checked && after.size == before.size && actual@ is None,
                        Ok(()) => rewrite::Backing::witnessed(&checked,&after.file) &&
                            before.file.operations@.is_prefix_of(after.file.operations@) &&
                            rewrite::finished(edit,actual@,before.size,after.size,before.file.kernel.bytes(),
                                after.file.kernel.bytes(),before.file.kernel.buffered(),
                                after.file.operations@.skip(before.file.operations@.len() as int),r),
                    };
                assert(retains(&before.file.kernel,&after.file.kernel));
            }
        }
        r
    }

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
