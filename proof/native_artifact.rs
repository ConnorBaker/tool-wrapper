//! Public descriptor admission and artifact mutation through the native operations.

use crate::artifact_admission as admission;
use crate::artifact_exact_write::{self as write, pwrite};
use crate::elf_exact_read as read;
use crate::file_bytes::positioned_write;
use crate::native_commit::{self, Abi, File, Reply, current_slots};
use crate::native_direct_output::PathIo;
use crate::native_directory::has_slot;
use crate::native_publication_io;
use crate::rewrite;
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::advancing;
use crate::transfers::libc::EINTR;
use vstd::prelude::*;

verus! {

pub(crate) const F_GETFL: u32 = 3;
#[verus::trusted]
pub const APPEND: u32 = 0o2000;
#[derive(Clone, Copy)]
#[verus::trusted]
pub(crate) enum Error {
    Os(i32),
    NotRegular,
    Append,
    Outside,
    ChangedLength,
    AddressRange,
    Allocation,
    ArchiveReservation(Ghost<std::collections::TryReserveError>),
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

pub(crate) enum Control {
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

pub(crate) type Artifact<K, A> = crate::artifact_storage::Storage<Backing<K, A>>;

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

#[verifier::opaque]
pub(crate) open spec fn write_attempt<K:Kernel>(before:K, after:K, offset:u64, bytes:Seq<u8>,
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
    reveal(write_attempt);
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

#[verifier::opaque]
pub(crate) open spec fn truncate_effect<K:Kernel>(before:K, after:K, size:u64, r:Result<(),Error>) -> bool {
    same_descriptor(&before,&after) && before.buffered() == after.buffered()
        && after.bytes() == if r is Ok { rewrite::resized(before.bytes(),size) } else { before.bytes() }
        && retains(&before,&after) && transfers_unchanged(&before,&after)
        && (size > i64::MAX ==> before == after)
        && truncate_receipt(before.slot(),before.control(),after.control(),size,r)
}

impl<K: Kernel,A: read::Allocator> Backing<K,A> {
    pub(crate) open spec fn ready(&self) -> bool {
        self.allocator.permitted_reservations().contains(self.allocator.reservations())
    }
}

#[verifier::opaque]
pub(crate) open spec fn resize_attempt<K:Kernel>(before:K, after:K, size:u64, r:Result<(),Error>) -> bool {
    ||| r is Err && flag_event(before,after,r)
    ||| exists|checked:K| flag_event(before,checked,Ok(())) &&
        #[trigger] truncate_effect(checked,after,size,r)
}

impl<K: Kernel,A: read::Allocator> Backing<K,A> {
    pub(crate) open spec fn descriptor(&self) -> (u32,int,int,bool) {
        (self.kernel.slot(),self.kernel.description(),self.kernel.offset(),self.kernel.close_on_exec())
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
        (r matches Err(e) ==> e is Os || e is Append) &&
            flag_event(self.kernel, end.kernel, r) && retains(&self.kernel, &end.kernel) &&
            self.allocator == end.allocator
    }

    pub(crate) open spec fn range_written(&self, end: &Self, offset: u64, bytes: Seq<u8>, r: Result<(), Error>) -> bool {
        self.allocator == end.allocator &&
            (r matches Err(e) ==> e is Os || e is Append || e is WriteZero) &&
            retains(&self.kernel, &end.kernel) && write_attempt(self.kernel,end.kernel,offset,bytes,r) &&
            (writable(self.kernel,end.kernel) ==> r is Ok)
    }
}

impl<K:Kernel,A:read::Allocator> Backing<K,A> {
    pub(crate) fn set_len(&mut self, size:u64) -> (r:Result<(),Error>)
        ensures old(self).allocator == final(self).allocator,
            truncate_effect(old(self).kernel,final(self).kernel,size,r),
    { reveal(truncate_effect); self.kernel.set_len(size) }

    pub(crate) fn write_all_at(&mut self, bytes:&[u8], offset:u64) -> (r:Result<(),Error>)
        requires offset+bytes.len() <= old(self).image().len(), offset+bytes.len() <= u64::MAX,
        ensures old(self).allocator == final(self).allocator,
            write::completed(&old(self).kernel,&final(self).kernel,offset,bytes@,r),
            r matches Err(e) ==> e is Os || e is WriteZero,
            positioned_write(old(self).image(),offset,bytes@,final(self).image(),old(self).buffered(),r),
    { write::all(&mut self.kernel,bytes,offset) }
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
    let r = read::read_exact_at(&mut file.kernel,into, offset);
    proof { old(file).kernel.live(); file.kernel.live(); }
    proof {
        if readable(old(file).kernel,file.kernel) {
            read_progress(old(file).kernel,file.kernel,offset,into@,r);
        }
    }
    r
}

pub(crate) fn check_mode<K:Kernel,A:read::Allocator>(file:&mut Backing<K,A>) -> (r:Result<(),Error>)
    ensures old(file).mode_checked(final(file),r), final(file).image() == old(file).image(),
        final(file).ready() == old(file).ready(), final(file).descriptor() == old(file).descriptor(),
        final(file).buffered() == old(file).buffered(),
{
    admission::require_positioned(appends(&mut file.kernel))
}

// Only Linux's stable-file view crosses from descriptor to byte operations.
// Positioned calls record physical effects. Neither borrowing the
// file nor returning it consumes or replaces a descriptor.
pub(crate) trait EditIo:PathIo {
    type Kernel:self::Kernel;
    type Allocator:crate::elf_exact_read::Allocator;
    spec fn image(&self,fd:i32) -> Seq<u8>;
    fn borrow(&self,file:&File,size:u64,verified:Ghost<(Abi,Self)>) -> (b:Buffer<Self>)
        requires native_publication_io::admitted(&verified@.1,self,verified@.0,*file,size,Ok(size)),
        ensures stable_view(self,*file,size,self.image(file.descriptor),&b);
    // Rejoin after a returning byte callback, whose other descriptor effects
    // remain external. The active open description must still be borrowed.
    fn resume(&mut self,file:&File,output:&Buffer<Self>)
        requires binding(old(self),*file,output.descriptor()),
        ensures native_commit::retains(old(self),final(self)), native_publication_io::retains(old(self),final(self),file.descriptor),
            final(self).image(file.descriptor) == output.image();

    spec fn retired<F>(&self,capture:F,after:&Self,borrowed:Option<File>) -> bool;

    fn after_edit(&mut self,file:&File,reply:&Result<(),Error>)
        ensures native_commit::retains(old(self),final(self)),
            native_publication_io::retains(old(self),final(self),file.descriptor);

    // Rust destroys this capture. Its returning effects extend the history and
    // let the wrapper keep borrowing its own file description.
    fn drop_capture<F>(&mut self,capture:F,borrowed:Option<&File>)
        ensures native_commit::retains(old(self),final(self)),
            old(self).retired(capture,final(self),match borrowed { Some(file) => Some(*file), None => None }),
            borrowed matches Some(file) ==> native_publication_io::retains(old(self),final(self),file.descriptor);
}

pub(crate) type Buffer<K> = Backing<<K as EditIo>::Kernel,<K as EditIo>::Allocator>;

pub(crate) open spec fn binding<K:PathIo>(io:&K,file:File,descriptor:(u32,int,int,bool)) -> bool {
    let slots = current_slots(io);
    let (fd,description,_,close) = descriptor;
    has_slot(slots,file.descriptor) ==> (fd == file.descriptor && description == slots[fd].description
        && close == slots[fd].close_on_exec)
}

pub(crate) open spec fn stable_view<I:PathIo,K:Kernel,A:crate::elf_exact_read::Allocator>(
    io:&I,file:File,size:u64,image:Seq<u8>,b:&Backing<K,A>,
) -> bool {
    &&& b.ready() && b.image().len() == size && b.image() == image
    &&& b.descriptor().0 == file.descriptor
    &&& binding(io,file,b.descriptor())
    &&& io.history().last().1 matches Reply::Flags(bits) ==> b.kernel.flags()==bits
}

// Return the borrowed image before retiring any unused capture.
pub(crate) open spec fn completed<K:EditIo,C>(start:&K, end:&K, loan:&File, file:&Buffer<K>, unused:Option<C>) -> bool {
    &&& native_commit::retains(start,end)
    &&& native_publication_io::retains(start,end,loan.descriptor)
    &&& exists|joined:K| #[trigger] native_commit::retains(start,&joined) &&
        native_publication_io::retains(start,&joined,loan.descriptor) &&
        joined.image(loan.descriptor) == file.image() &&
        match unused {
            Some(edit) => joined.retired(edit,end,Some(*loan)) && native_commit::retains(&joined,end) &&
                native_publication_io::retains(&joined,end,loan.descriptor),
            None => joined == *end,
        }
}

pub(crate) fn finish<K:EditIo,C>(io:&mut K, loan:&File, file:&Buffer<K>, unused:Option<C>)
    requires binding(old(io),*loan,file.descriptor()),
    ensures completed(old(io),final(io),loan,file,unused),
{
    io.resume(loan,file);
    let ghost joined = *io;
    if let Some(edit) = unused {
        io.drop_capture(edit,Some(loan));
        proof {
            native_commit::retain(old(io),&joined,io);
            native_publication_io::retain_loan(old(io),&joined,io,loan.descriptor);
        }
    }
    assert(native_commit::retains(old(io),&joined));
}

// Each primitive has already proved progress under conditions on its
// own replies. A failure would be the terminal operation of this rewrite.
pub(crate) proof fn rewrite_progress<K:Kernel,A:read::Allocator,C:FnOnce(&[u8])->rewrite::Decision<Error>>(
    before:&Artifact<K,A>, after:&Artifact<K,A>, edit:C,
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
    reveal(write_attempt);
    reveal(resize_attempt);
    reveal(truncate_effect);
    if let Some((_,Ok(Some(bytes)))) = actual {
        assert(after.file.kernel.bytes() =~= bytes@);
    }
}
}
