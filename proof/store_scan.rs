//! Each scan extends the admitted artifact's actual positioned-read history.

use crate::elf_exact_read::Allocator;
use crate::native_artifact::{self as artifact, Backing, Error, Kernel};
use crate::positioned::{self, Read, Reader as _};
use crate::scan::has_candidate;
use crate::staged::{OpenFile, same_descriptor};
use vstd::prelude::*;

verus! {

// Successful blocks deliver the current image. A failed block still has
// an exact native read attempt, including earlier short transfers.
spec fn block_refines<K:Kernel>(before:K, after:K, read:Read<Error>) -> bool {
    let status = match read.reply { Ok(_) => Ok(()), Err(e) => Err(e) };
    &&& read.reply is Ok ==> positioned::from_image(before.bytes(),read)
    &&& read.reply matches Err(e) ==> e is Os || e == Error::UnexpectedEof
    &&& exists|bytes:Seq<u8>| #[trigger] bytes.len() == read.length &&
        (read.reply is Ok ==> read.reply == Ok(bytes)) &&
        artifact::read_attempt(before,after,read.offset,bytes,status)
}

// The schedule is local to this invocation. Its first block starts at
// the state left by the preceding artifact operation.
spec fn history<K:Kernel>(start:K, end:K, reads:Seq<Read<Error>>) -> bool
    decreases reads.len(),
{
    &&& same_descriptor(&start,&end) && start.bytes() == end.bytes()
    &&& start.buffered() == end.buffered() && artifact::retains(&start,&end)
    &&& start.read_frame() == end.read_frame()
    &&& if reads.len() == 0 { start == end } else {
        exists|prior:K| #[trigger] block_refines(prior,end,reads.last()) && history(start,prior,reads.drop_last())
    }
}

impl<K:Kernel,A:Allocator> positioned::Reader for Backing<K,A> {
    closed spec fn image(&self) -> Seq<u8> { self.kernel.bytes() }
    closed spec fn carries(&self, end:&Self, reads:Seq<Read<Error>>) -> bool {
        &&& self.operations == end.operations && self.allocator == end.allocator
        &&& history(self.kernel,end.kernel,reads)
    }
    type Error = Error;

    fn read(&mut self, offset:u64, block:&mut [u8]) -> (r:Result<(),Error>) {
        let result = self.read_into(block, offset);
        let ghost q = positioned::receipt(offset,block@,result);
        proof {
            if let Ok(unit) = result { assert(unit == ()); }
            assert(block_refines(old(self).kernel,self.kernel,q));
            assert forall|start:&Self,reads:Seq<Read<Error>>| #[trigger] start.carries(old(self),reads)
                implies start.carries(self,reads.push(q)) by {
                assert(reads.push(q).drop_last() =~= reads);
                assert(block_refines(old(self).kernel,self.kernel,reads.push(q).last()));
            }
        }
        result
    }
}

proof fn successful_blocks<K:Kernel>(start:K, end:K, reads:Seq<Read<Error>>, size:u64)
    requires history(start,end,reads), positioned::scheduled(reads,size),
        reads.len() == 0 || reads.last().reply is Ok,
    ensures reads.all(|read:Read<Error>| positioned::from_image(start.bytes(),read)),
    decreases reads.len(),
{
    if reads.len() > 0 {
        let prior = choose|prior:K| #[trigger] block_refines(prior,end,reads.last()) && history(start,prior,reads.drop_last());
        successful_blocks(start,prior,reads.drop_last(),size);
        broadcast use Seq::lemma_all_push;
        assert(reads =~= reads.drop_last().push(reads.last()));
    }
}

spec fn scanned<K:Kernel,A:Allocator>(before:&Backing<K,A>, after:&Backing<K,A>, size:u64, r:Result<bool,Error>) -> bool {
    exists|reads:Seq<Read<Error>>| #[trigger] before.carries(after,reads) && positioned::finished(reads,size,r)
}

// Compose the actual block driver with the positioned-read model. The public
// entry's file selection and descriptor argument are covered by the native tests.
fn scan_admitted_file<K:Kernel,A:Allocator>(file:&mut Backing<K,A>, size:u64) -> (r:Result<bool,Error>)
    requires size == old(file).image().len(),
    ensures final(file).image() == old(file).image(),
        same_descriptor(&old(file).kernel,&final(file).kernel),
        final(file).kernel.buffered() == old(file).kernel.buffered(),
        r is Ok ==> r == Ok(has_candidate(old(file).image())),
        r matches Err(e) ==> e is Os || e == Error::UnexpectedEof,
        size < crate::scan::HASH_LEN ==> r == Ok(false) && *final(file) == *old(file),
        scanned(old(file),final(file),size,r),
        artifact::readable(old(file).kernel,final(file).kernel) ==> r is Ok,
{
    proof { assert(old(file).carries(old(file),Seq::empty())); }
    let result = positioned::scan_file(file,size);
    proof {
        let reads = choose|reads:Seq<Read<Error>>| #[trigger] old(file).carries(file,reads)
            && positioned::finished(reads,size,result);
        if size < crate::scan::HASH_LEN {
            assert(reads =~= Seq::empty());
            assert(*file == *old(file));
            assert forall|i:int| !#[trigger] crate::scan::candidate_at(old(file).image(),i) by {};
        } else if result is Ok {
            successful_blocks(old(file).kernel,file.kernel,reads,size);
            positioned::successful_image(old(file).image(),reads,size,result);
        } else if artifact::readable(old(file).kernel,file.kernel) {
            broadcast use artifact::read_progress;
            let prev = choose|prev:K| #[trigger] block_refines(prev,file.kernel,reads.last()) &&
                history(old(file).kernel,prev,reads.drop_last());
            assert(artifact::readable(prev,file.kernel));
            assert(reads.last().reply is Ok);
        }
    }
    result
}

}
