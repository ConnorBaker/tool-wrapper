//! Relate a returning FileExt exact read to its positioned Linux trace.

use crate::elf_exact_read::{self as exact, Reader};
use crate::staged::{OpenFile, same_descriptor};
use crate::transfers::{self, History, Raw};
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

    // The standard library reads consecutive suffixes at absolute offsets.
    // Errno is sampled for each raw failure, including an interrupt.
    fn read_exact_at(&mut self,out:&mut [u8],start:u64) -> (r:Result<(),exact::Error>)
        requires start + old(out).len() <= u64::MAX, start + old(out).len() <= old(self).bytes().len(),
        ensures final(self).fd()==old(self).fd(), same_descriptor(old(self),final(self)),
            final(self).bytes()==old(self).bytes(), final(self).read_frame()==old(self).read_frame(),
            final(self).allowed()==old(self).allowed(), final(self).allowed().contains(final(self).calls()),
            final(out).len()==old(out).len(),
            transfers::recorded((old(self).calls(),old(self).errno_reads()),(final(self).calls(),final(self).errno_reads()),
                old(self).fd() as int,|n:usize| n as nat),
            exact::read_receipt(start as int,project(old(self).fd(),old(self).calls()).len(),
                project(final(self).fd(),final(self).calls()),old(self).bytes(),final(out)@,r);
}

pub(crate) open spec fn lift(c: Call) -> exact::Call {
    c.receipt(c.buf, |errno| exact::Error::Os(errno))
}
pub(crate) open spec fn project(fd: i32, trace: Seq<Call>) -> Seq<exact::Call> {
    trace.filter(|c: Call| c.fd == fd).map_values(|c: Call| lift(c))
}
proof fn project_extension(fd:i32,before:Seq<Call>,after:Seq<Call>)
    requires before.is_prefix_of(after), forall|i:int| before.len()<=i<after.len() ==> (#[trigger] after[i]).fd==fd,
    ensures project(fd,before).is_prefix_of(project(fd,after)),
        project(fd,after).len() - project(fd,before).len() == after.len() - before.len(),
    decreases after.len(),
{
    if before.len() < after.len() {
        let last=after.last();
        let earlier=after.drop_last();
        assert(after =~= earlier.push(last));
        assert(before.is_prefix_of(earlier));
        assert(last==after[after.len()-1]);
        assert forall|i:int| before.len()<=i<earlier.len() implies (#[trigger] earlier[i]).fd==fd by {
            assert(earlier[i]==after[i]);
        }
        project_extension(fd,before,earlier);
        earlier.lemma_filter_push(last,|c:Call| c.fd==fd);
        assert(project(fd,after) =~= project(fd,earlier).push(lift(last)));
    } else {
        assert(before =~= after);
    }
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
    closed spec fn permitted_calls(&self) -> ISet<Seq<exact::Call>> {
        ISet::new(|s| exists|p: Seq<Call>| #[trigger] self.0.allowed().contains(p) &&
            s == project(self.0.fd(), p))
    }

    fn read_exact_at(&mut self,out:&mut [u8],start:u64) -> Result<(),exact::Error> {
        let r=self.0.read_exact_at(out,start);
        proof {
            let before=old(self).0.calls();
            let after=self.0.calls();
            assert forall|i:int| before.len()<=i<after.len() implies (#[trigger] after[i]).fd==self.0.fd() by {
                assert(transfers::admitted(after[i],self.0.fd() as int,|n:usize| n as nat));
            }
            project_extension(self.0.fd(),before,after);
            assert(self.0.allowed().contains(after));
        }
        r
    }
}

/// Read the specified range under the positioned transfer and reservation contracts.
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
