//! Project the pinned Unix pread64 and errno conventions into logical positioned reads.

use crate::elf_exact_read::{self as exact, Reader};
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::{self, History, READ_LIMIT, Raw, narrow, unsigned};
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

// supplied is observed before Rust caps the length for libc.
pub(crate) type Call = Raw<usize>;

pub(crate) trait Kernel: OpenFile {
    spec fn fd(&self) -> i32;
    type ReadFrame;
    spec fn read_frame(&self) -> Self::ReadFrame;
    spec fn allowed(&self) -> ISet<Seq<Call>>;
    spec fn calls(&self) -> Seq<Call>;
    spec fn errno_reads(&self) -> nat;
    // A returning non-interruption may start a new finite retry sequence.
    spec fn remaining_read_interruptions(&self) -> nat;

    fn descriptor(&self) -> (fd: i32) ensures fd == self.fd();
    fn pread64(&mut self, fd: i32, out: &mut [u8], count: usize, offset: i64) -> (raw: i64)
        requires fd == old(self).fd(), count <= old(out).len(),
        ensures final(self).fd() == old(self).fd(), same_descriptor(old(self), final(self)),
            final(self).bytes() == old(self).bytes(), final(self).read_frame() == old(self).read_frame(),
            final(self).allowed() == old(self).allowed(), final(self).allowed().contains(final(self).calls()),
            raw > 0 ==> offset + raw <= old(self).bytes().len() &&
                final(out)@.take(raw as int) == old(self).bytes().subrange(offset as int, offset + raw),
            final(out).len() == old(out).len(),
            final(self).calls() == old(self).calls().push(Call {buf: old(out).len(), fd,
                count, offset, raw, errno: final(self).calls().last().errno}),
            final(self).calls().last().interrupted() ==> final(self).remaining_read_interruptions() < old(self).remaining_read_interruptions(),
            raw == -1 || (0 <= raw <= count && (raw > 0 ==> offset >= 0)),
            final(self).errno_reads() == old(self).errno_reads();

    fn last_os_error(&mut self) -> (errno: i32)
        requires old(self).calls().len() > 0, old(self).calls().last().raw == -1,
        ensures final(self).fd() == old(self).fd(), same_descriptor(old(self), final(self)),
            final(self).bytes() == old(self).bytes(), final(self).read_frame() == old(self).read_frame(),
            final(self).allowed() == old(self).allowed(), final(self).calls() == old(self).calls(),
            final(self).remaining_read_interruptions() == old(self).remaining_read_interruptions(),
            errno == old(self).calls().last().errno,
            final(self).errno_reads() == old(self).errno_reads() + 1;
}

pub(crate) open spec fn lift(c: Call) -> exact::Call {
    c.receipt(c.buf, |errno| exact::Error::Os(errno))
}
pub(crate) open spec fn project(fd: i32, trace: Seq<Call>) -> Seq<exact::Call> {
    trace.filter(|c: Call| c.fd == fd).map_values(|c: Call| lift(c))
}
pub(crate) struct Scoped<K: Kernel>(pub(crate) K);

pub(crate) proof fn progress<K:Kernel>(before:&Scoped<K>,after:&Scoped<K>,start:int,end:int,r:Result<(),exact::Error>)
    requires after.follows(before), exact::ended(start,end,before.calls().len(),after.calls(),r),
        transfers::advancing(before.0.calls().len(),after.0.calls()),
    ensures r is Ok,
{
    if r is Err {
        reveal_with_fuel(transfers::cursor,2);
        let trace = after.0.calls();
        let last = trace.last();
        let prefix = trace.drop_last();
        assert(trace.len() > before.0.calls().len());
        assert(transfers::admitted(last,after.0.fd() as int,|n:usize| n as nat));
        assert(trace =~= prefix.push(last));
        prefix.lemma_filter_push(last,|c:Call| c.fd == after.0.fd());
        assert(after.calls().last() == lift(last));
    }
}

impl<K:Kernel> History for Scoped<K> {
    open spec fn follows(&self, earlier:&Self) -> bool {
        &&& earlier.0.fd() == self.0.fd()
        &&& project(self.0.fd(),self.0.calls()).len() - project(earlier.0.fd(),earlier.0.calls()).len()
            == self.0.calls().len() - earlier.0.calls().len()
        &&& transfers::recorded((earlier.0.calls(),earlier.0.errno_reads()),(self.0.calls(),self.0.errno_reads()),
            self.0.fd() as int,|n:usize| n as nat)
    }
    proof fn initial(&self) {
        transfers::unchanged((self.0.calls(),self.0.errno_reads()),self.0.fd() as int,|n:usize| n as nat);
    }
}

impl<K: Kernel> exact::Reader for Scoped<K> {
    open spec fn image(&self) -> Seq<u8> { self.0.bytes() }
    closed spec fn descriptor(&self) -> i32 { self.0.fd() }
    type Frame = (u32,int,int,bool,K::ReadFrame);
    open spec fn descriptor_frame(&self) -> Self::Frame {
        (self.0.slot(),self.0.description(),self.0.offset(),self.0.close_on_exec(),self.0.read_frame())
    }
    closed spec fn calls(&self) -> Seq<exact::Call> { project(self.0.fd(),self.0.calls()) }
    closed spec fn read_interruptions(&self) -> nat { self.0.remaining_read_interruptions() }
    closed spec fn permitted_calls(&self) -> ISet<Seq<exact::Call>> {
        ISet::new(|s| exists|p: Seq<Call>| #[trigger] self.0.allowed().contains(p) &&
            s == project(self.0.fd(), p))
    }

    fn read_at(&mut self, buf: &mut [u8], off: u64) -> Result<usize, exact::Error> {
        let fd = self.0.descriptor();
        let ghost old_events = self.0.calls();
        let count = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_count.rs"));
        assert(READ_LIMIT == i64::MAX as usize);
        let signed = #[verifier::truncate] (off as i64);
        assert(off <= 0x7fff_ffff_ffff_ffffu64 <==> (off as i64) >= 0) by (bit_vector);
        let kernel = &mut self.0;
        let result = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/pread.rs"))
            .map_err(|e: i32| -> (r: exact::Error) ensures r == exact::Error::Os(e), { exact::Error::Os(e) });
        proof {
            let events = self.0.calls();
            let c = events.last();
            let logical = exact::Call { at: off, buf: buf.len(), reply: result };
            assert(((off as i64) as u64) == off) by (bit_vector);
            assert(unsigned(signed) == off);
            assert(lift(c) == logical);
            assert(events =~= old_events.push(c));
            old_events.lemma_filter_push(c, |x: Call| x.fd == fd);
            assert(project(fd, events) =~= project(fd, old_events).push(logical));
            assert(self.0.allowed().contains(events));
            assert forall|start:&Self| old(self).follows(start) implies #[trigger] self.follows(start) by {
                transfers::append((start.0.calls(),start.0.errno_reads()),(old(self).0.calls(),old(self).0.errno_reads()),
                    (events,self.0.errno_reads()),fd as int,|n:usize| n as nat);
            }
        }
        result
    }
}

/// The existing exact loop runs against the permitted syscall outcomes, including any retry count.
pub(crate) fn read_file<K: Kernel, A: exact::Allocator>(kernel: K, allocator: &mut A, at: u64, n: u64)
    -> (out: (Result<Vec<u8>, exact::Error>, Scoped<K>))
    requires kernel.allowed().contains(kernel.calls()),
        old(allocator).permitted_reservations().contains(old(allocator).reservations()),
        at + n <= u64::MAX, at + n <= kernel.bytes().len(),
    ensures
        exact::exact_effect((Scoped(kernel),*old(allocator)),(out.1,*final(allocator)),(at,n),out.0),
        exists|p: Seq<Call>| #[trigger] kernel.allowed().contains(p) &&
            project(kernel.fd(), p) == project(out.1.0.fd(), out.1.0.calls()),
{
    let mut reader = Scoped(kernel);
    assert(reader.0.allowed().contains(reader.0.calls()));
    assert(reader.permitted_calls().contains(reader.calls()));
    let r = exact::read_file(&mut reader, allocator, at, n);
    (r, reader)
}

}
