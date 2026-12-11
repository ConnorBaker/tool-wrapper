//! Interpret the public scanner on its borrowed bytes or the pinned Unix exact-read loop.

use crate::elf_exact_read::pread::{Kernel, Scoped};
use crate::elf_exact_read::{self as exact, Error, Reader as _};
use crate::positioned::{self, Read, Reader as _};
use crate::scan::{has_candidate, scan_candidates};
use vstd::prelude::*;

verus! {

spec fn block_refines(
    image: Seq<u8>, calls: Seq<exact::Call>, start: nat, end: nat, block: Read<Error>,
) -> bool {
    &&& start < end <= calls.len()
    &&& exact::ended(block.offset as int, block.offset + block.length, start, calls.take(end as int),
        match block.reply { Ok(_) => Ok(()), Err(e) => Err(e) })
    &&& block.reply is Ok ==> positioned::from_image(image,block)
}

// Every completed block consumes a contiguous segment of the positioned calls.
spec fn block_history(
    image: Seq<u8>, calls: Seq<exact::Call>, cuts: Seq<nat>, blocks: Seq<Read<Error>>,
) -> bool {
    &&& cuts.len() == blocks.len() + 1
    &&& cuts[0] == 0
    &&& cuts.last() == calls.len()
    &&& forall|i:int| 0 <= i < blocks.len() ==> block_refines(
        image,calls,cuts[i],cuts[i+1],#[trigger] blocks[i])
}

struct PositionedFile<K: Kernel>(Scoped<K>, Ghost<Seq<Read<Error>>>, Ghost<Seq<nat>>);

impl<K: Kernel> positioned::Reader for PositionedFile<K> {
    closed spec fn reads(&self) -> Seq<Read<Error>> { self.1@ }
    closed spec fn source(&self) -> (i32, Seq<u8>) { (self.0.descriptor(),self.0.image()) }
    closed spec fn admissible(&self) -> bool {
        &&& self.0.permitted_calls().contains(self.0.calls())
        &&& block_history(self.0.image(), self.0.calls(), self.2@, self.1@)
    }
    type Error = Error;

    fn read(&mut self, offset: u64, block: &mut [u8]) -> Result<(), Error> {
        let ghost prior = self.0.calls();
        let ghost cuts = self.2@;
        let ghost blocks = self.1@;
        let ghost length = block.len();
        let result = include!(concat!(env!("NATIVE_STORE_SCAN"), "/read.rs"));
        let ghost receipt = Read { offset, length, reply: match result {
            Ok(()) => Ok(block@), Err(error) => Err(error),
        }};
        let ghost next = self.0.calls();
        proof {
            assert(prior.is_prefix_of(next));
            assert(next.len() > prior.len()) by {
                if next.len() <= prior.len() {
                    if result is Ok { assert(exact::read_cursor(offset as int,offset+length,prior.len(),next,result) == Some(offset as int)); }
                    else { assert(exact::read_cursor(offset as int,offset+length,prior.len(),next,result) is None); }
                }
            }
            let extended = blocks.push(receipt);
            let bounds = cuts.push(next.len());
            let image = self.0.image();
            assert forall|i:int| 0 <= i < extended.len() implies block_refines(
                image,next,bounds[i],bounds[i+1],#[trigger] extended[i]) by {
                if i < blocks.len() {
                    assert(block_refines(image,prior,cuts[i],cuts[i+1],blocks[i]));
                    assert(next.take(cuts[i+1] as int) =~= prior.take(cuts[i+1] as int));
                } else {
                    assert(next.take(next.len() as int) =~= next);
                }
            }
        }
        self.1 = Ghost(blocks.push(receipt));
        self.2 = Ghost(cuts.push(next.len()));
        result
    }
}

struct FileArtifact<K: Kernel> { file: PositionedFile<K>, size: u64 }

impl<K: Kernel> FileArtifact<K> {
    fn handle(&mut self) -> (file: &mut PositionedFile<K>)
        ensures *file == old(self).file, final(self).file == *final(file),
            final(self).size == old(self).size,
    { include!(concat!(env!("NATIVE_STORE_SCAN"), "/handle.rs")) }
}

enum Artifact<'a, K: Kernel> { Bytes(&'a [u8]), File(FileArtifact<K>) }

impl<K: Kernel> Artifact<'_, K> {
    fn size(&self) -> (size: u64)
        ensures size == match self { Artifact::Bytes(bytes) => bytes.len() as u64, Artifact::File(open) => open.size },
    { include!(concat!(env!("NATIVE_STORE_SCAN"), "/size.rs")) }
}

proof fn successful_blocks(reads: Seq<Read<Error>>, size: u64)
    requires positioned::scheduled(reads,size), reads.len() == 0 || reads.last().reply is Ok,
    ensures reads.all(|read: Read<Error>| read.reply is Ok),
    decreases reads.len(),
{
    if reads.len() > 0 {
        let prior = reads.drop_last();
        successful_blocks(prior,size);
        broadcast use Seq::lemma_all_push;
        assert(reads =~= prior.push(reads.last()));
    }
}

fn contains_store_hash_candidate<K: Kernel>(output: &mut Artifact<'_, K>) -> (r: Result<bool, Error>)
    requires *old(output) matches Artifact::File(open) ==> open.file.1@.len() == 0
        && open.size <= open.file.0.image().len() && open.file.admissible(),
    ensures
        match (*old(output), *final(output)) {
            (Artifact::Bytes(before), Artifact::Bytes(after)) => before == after && r == Ok(has_candidate(before@)),
            (Artifact::File(before), Artifact::File(after)) => {
                &&& before.size == after.size
                &&& before.file.0.descriptor() == after.file.0.descriptor()
                &&& before.file.0.image() == after.file.0.image()
                &&& positioned::finished(after.file.1@, before.size, r)
                &&& block_history(after.file.0.image(), after.file.0.calls(), after.file.2@, after.file.1@)
                &&& r is Ok && before.size == before.file.0.image().len() ==>
                    r == Ok(has_candidate(before.file.0.image()))
            },
            _ => false,
        },

{
    let result = include!(concat!(env!("NATIVE_STORE_SCAN"), "/dispatch.rs"));
    proof {
        if let Artifact::File(open) = &*output {
            let image = open.file.0.image();
            if result is Ok && open.size == image.len() {
                let reads = open.file.1@;
                successful_blocks(reads,open.size);
                assert forall|i:int| 0 <= i < reads.len() implies
                    positioned::from_image(image,#[trigger] reads[i]) by {}
                positioned::successful_image(image,reads,open.size,result);
            }
        }
    }
    result
}

}
