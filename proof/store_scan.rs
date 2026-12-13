//! Each scan extends the admitted artifact's actual positioned-read history.

use crate::elf_exact_read::Allocator;
use crate::native_artifact::{self as artifact, Artifact, Backing, Error, FileArtifact, Kernel};
use crate::positioned::{self, Read, Reader as _};
use crate::scan::{has_candidate, scan_candidates};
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
        let result = include!(concat!(env!("NATIVE_STORE_SCAN"), "/read.rs"));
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

impl<K:Kernel,A:Allocator> FileArtifact<K,A> {
    fn handle(&mut self) -> (file:&mut Backing<K,A>)
        ensures *file == old(self).file, final(self).file == *final(file),
            final(self).size == old(self).size,
    { include!(concat!(env!("NATIVE_STORE_SCAN"), "/handle.rs")) }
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

fn contains_store_hash_candidate<K:Kernel,A:Allocator>(output:&mut Artifact<'_,K,A>) -> (r:Result<bool,Error>)
    requires old(output).ready(),
    ensures final(output).ready(), final(output).image() == old(output).image(),
        final(output).descriptor() == old(output).descriptor(), final(output).buffered() == old(output).buffered(),
        r is Ok ==> r == Ok(has_candidate(old(output).image())),
        r matches Err(e) ==> e is Os || e == Error::UnexpectedEof,
        old(output).image().len() < crate::scan::HASH_LEN ==> r == Ok(false) && *final(output) == *old(output),
        match (*old(output), *final(output)) {
            (Artifact::Bytes(before), Artifact::Bytes(after)) => before == after && r is Ok,
            (Artifact::File(before), Artifact::File(after)) =>
                before.size == after.size && scanned(&before.file,&after.file,before.size,r) &&
                    (artifact::readable(before.file.kernel,after.file.kernel) ==> r is Ok),
            _ => false,
        },
{
    let result = include!(concat!(env!("NATIVE_STORE_SCAN"), "/dispatch.rs"));
    proof {
        if let (Artifact::File(before),Artifact::File(after)) = (&*old(output),&*output) {
            let reads = choose|reads:Seq<Read<Error>>| #[trigger] before.file.carries(&after.file,reads)
                && positioned::finished(reads,before.size,result);
            if result is Ok {
                successful_blocks(before.file.kernel,after.file.kernel,reads,before.size);
                positioned::successful_image(before.file.image(),reads,before.size,result);
            } else if artifact::readable(before.file.kernel,after.file.kernel) {
                broadcast use artifact::read_progress;
                let prev = choose|prev:K| #[trigger] block_refines(prev,after.file.kernel,reads.last()) &&
                    history(before.file.kernel,prev,reads.drop_last());
                assert(artifact::readable(prev,after.file.kernel));
                assert(reads.last().reply is Ok);
            }
        }
    }
    result
}

}
