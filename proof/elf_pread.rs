//! Project the pinned Unix pread64 and errno conventions into logical positioned reads.

use crate::elf_exact_read::{self as exact, Reader};
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

const READ_LIMIT: usize = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_limit.rs"));
// supplied is observed before Rust caps the length for libc.
pub(crate) struct Call {
    pub(crate) supplied: usize, pub(crate) fd: i32, pub(crate) count: usize,
    pub(crate) offset: i64, pub(crate) raw: i64, pub(crate) error: i32,
}

pub(crate) trait Kernel {
    spec fn fd(&self) -> i32;
    spec fn image(&self) -> Seq<u8>;
    spec fn allowed(&self) -> ISet<Seq<Call>>;
    spec fn calls(&self) -> Seq<Call>;
    spec fn errno_reads(&self) -> nat;

    fn descriptor(&self) -> (fd: i32) ensures fd == self.fd();
    fn pread64(&mut self, fd: i32, out: &mut [u8], count: usize, offset: i64) -> (raw: i64)
        requires fd == old(self).fd(), count <= old(out).len(),
        ensures final(self).fd() == old(self).fd(), final(self).image() == old(self).image(),
            final(self).allowed() == old(self).allowed(), final(self).allowed().contains(final(self).calls()),
            raw > 0 ==> offset + raw <= old(self).image().len() &&
                final(out)@.take(raw as int) == old(self).image().subrange(offset as int, offset + raw),
            final(out).len() == old(out).len(),
            final(self).calls() == old(self).calls().push(Call {supplied: old(out).len(), fd,
                count, offset, raw, error: final(self).calls().last().error}),
            raw == -1 || (0 <= raw <= count && (raw > 0 ==> offset >= 0)),
            final(self).errno_reads() == old(self).errno_reads();

    fn last_os_error(&mut self) -> (errno: i32)
        requires old(self).calls().len() > 0, old(self).calls().last().raw == -1,
        ensures final(self).fd() == old(self).fd(), final(self).image() == old(self).image(),
            final(self).allowed() == old(self).allowed(), final(self).calls() == old(self).calls(),
            errno == old(self).calls().last().error,
            final(self).errno_reads() == old(self).errno_reads() + 1;
}

pub(crate) open spec fn lift(c: Call) -> exact::Call {
    exact::Call {
        at: (#[verifier::truncate] (c.offset as u64)),
        len: c.supplied,
        reply: if c.raw == -1 { Err(exact::Error::Os(c.error)) } else { Ok(c.raw as usize) },
    }
}
pub(crate) open spec fn project(fd: i32, trace: Seq<Call>) -> Seq<exact::Call> {
    trace.filter(|c: Call| c.fd == fd).map_values(|c: Call| lift(c))
}
pub(crate) struct Scoped<K: Kernel>(pub(crate) K);
impl<K: Kernel> exact::Reader for Scoped<K> {
    closed spec fn image(&self) -> Seq<u8> { self.0.image() }
    closed spec fn calls(&self) -> Seq<exact::Call> { project(self.0.fd(),self.0.calls()) }
    closed spec fn permitted_calls(&self) -> ISet<Seq<exact::Call>> {
        ISet::new(|s| exists|p: Seq<Call>| #[trigger] self.0.allowed().contains(p) &&
            s == project(self.0.fd(), p))
    }

    fn read_at(&mut self, buf: &mut [u8], off: u64) -> Result<usize, exact::Error> {
        let fd = self.0.descriptor();
        let ghost old_events = self.0.calls();
        let ghost old_errno = self.0.errno_reads();
        let count = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_count.rs"));
        assert(READ_LIMIT == i64::MAX as usize);
        let signed = #[verifier::truncate] (off as i64);
        assert(off <= 0x7fff_ffff_ffff_ffffu64 <==> (off as i64) >= 0) by (bit_vector);
        let narrow = |n: i64| -> (out: usize)
            requires 0 <= n <= usize::MAX, ensures out == n, { n as usize };
        let kernel = &mut self.0;
        let result = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/pread.rs"))
            .map_err(|e: i32| -> (r: exact::Error) ensures r == exact::Error::Os(e), { exact::Error::Os(e) });
        proof {
            let events = self.0.calls();
            let c = events.last();
            assert(c.fd == fd && c.count == if buf.len() < READ_LIMIT { buf.len() } else { READ_LIMIT });
            assert(self.0.errno_reads() == old_errno + if c.raw == -1 { 1int } else { 0int });
            let logical = exact::Call { at: off, len: buf.len(), reply: result };
            assert(((off as i64) as u64) == off) by (bit_vector);
            assert(lift(c) == logical);
            assert(events =~= old_events.push(c));
            old_events.lemma_filter_push(c, |x: Call| x.fd == fd);
            assert(project(fd, events) =~= project(fd, old_events).push(logical));
            assert(self.0.allowed().contains(events));
        }
        result
    }
}

/// The existing exact loop runs against the permitted syscall outcomes, including any retry count.
pub(crate) fn read_file<K: Kernel, A: exact::Allocator>(kernel: K, allocator: &mut A, at: u64, n: u64)
    -> (out: (Result<Vec<u8>, exact::Error>, Scoped<K>))
    requires kernel.allowed().contains(kernel.calls()),
        old(allocator).permitted_reservations().contains(old(allocator).reservations()),
        at + n <= u64::MAX, at + n <= kernel.image().len(),
    ensures
        exact::exact_effect(Scoped(kernel), *old(allocator), out.1, *final(allocator), at, n, out.0),
        out.0 matches Ok(v) ==> v@ == kernel.image().subrange(at as int,at + n),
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
