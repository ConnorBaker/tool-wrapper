//! Read consecutive blocks until the first complete candidate, read error, or logical end.

use super::scan::{HASH_LEN, scan_candidates};
#[cfg(verus_keep_ghost)]
use super::scan::{has_candidate, scan, scan_from_zero, scan_join};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const BLOCK_SIZE: u64 = 64 * 1024;

verus! {
    pub(super) struct Read<E> {
        pub offset: u64,
        pub length: usize,
        pub reply: Result<Seq<u8>, E>,
    }

    pub(super) open spec fn receipt<E>(offset:u64, bytes:Seq<u8>, r:Result<(),E>) -> Read<E> {
        Read { offset, length:bytes.len() as usize, reply:match r { Ok(()) => Ok(bytes), Err(e) => Err(e) } }
    }

    pub(super) open spec fn observed<E>(reads: Seq<Read<E>>) -> Seq<u8> {
        reads.fold_left(Seq::empty(), |bytes: Seq<u8>, call: Read<E>| match call.reply {
            Ok(block) => bytes + block, Err(_) => bytes,
        })
    }

    pub(super) open spec fn scheduled<E>(reads: Seq<Read<E>>, size: u64) -> bool
        decreases reads.len(),
    {
        if reads.len() == 0 { true }
        else {
            let prev = reads.drop_last();
            let before = observed(prev);
            let call = reads.last();
            &&& scheduled(prev,size)
            &&& size >= HASH_LEN
            &&& prev.len() == 0 || prev.last().reply is Ok
            &&& !has_candidate(before)
            &&& call.offset == before.len() < size
            &&& call.length == if size - before.len() < BLOCK_SIZE { size - before.len() } else { BLOCK_SIZE as int }
            &&& call.reply matches Ok(block) ==> block.len() == call.length
        }
    }

    pub(super) open spec fn finished<E>(reads: Seq<Read<E>>, size: u64, result: Result<bool,E>) -> bool {
        &&& scheduled(reads,size)
        &&& if size < HASH_LEN {
            reads.len() == 0 && result == Ok(false)
        } else {
            &&& reads.len() > 0
            &&& match reads.last().reply {
                Err(error) => result == Err(error),
                Ok(_) => {
                    let bytes = observed(reads);
                    &&& bytes.len() <= size
                    &&& !has_candidate(bytes) ==> bytes.len() == size
                    &&& result == Ok(has_candidate(bytes))
                }
            }
        }
    }
    // This extra premise describes successful positioned reads of a stable image.
    // The driver itself accepts short files, arbitrary read errors and changing bytes.
    pub(super) open spec fn from_image<E>(image: Seq<u8>, call: Read<E>) -> bool {
        call.offset + call.length <= image.len()
            && call.reply == Ok(image.subrange(call.offset as int,call.offset + call.length))
    }

    proof fn observed_prefix<E>(image: Seq<u8>,reads: Seq<Read<E>>,size: u64)
        requires image.len() == size, scheduled(reads,size),
            reads.all(|call| from_image(image,call)),
        ensures observed(reads).is_prefix_of(image),
        decreases reads.len(),
    {
        if reads.len() > 0 {
            let prev = reads.drop_last();
            broadcast use Seq::lemma_all_push;
            assert(reads =~= prev.push(reads.last()));
            observed_prefix(image,prev,size);
            let call = reads.last();
            assert(from_image(image,reads[reads.len()-1]));
            let end = call.offset + call.length;
            assert(observed(prev) + image.subrange(call.offset as int,end) =~= image.take(end));
        } else {
            assert(observed(reads) =~= image.take(0));
        }
    }

    pub(super) proof fn successful_image<E>(image: Seq<u8>, reads: Seq<Read<E>>,size: u64,result: Result<bool,E>)
        requires image.len() == size, finished(reads,size,result),
            reads.all(|call| from_image(image,call)),
        ensures result == Ok(has_candidate(image)),
    {
        if size < HASH_LEN {
            assert forall|i:int| !#[trigger] super::scan::candidate_at(image,i) by {};
            return;
        }
        observed_prefix(image,reads,size);
        assert(from_image(image,reads[reads.len()-1]));
        let bytes = observed(reads);
        if has_candidate(bytes) {
            let at = choose|i:int| #[trigger] super::scan::candidate_at(bytes,i);
            broadcast use vstd::seq::lemma_seq_subrange_composition;
            assert(super::scan::candidate_at(image,at));
        } else {
            assert(bytes =~= image);
        }
    }

}

proof_trait! {
    trait Reader {
        spec {
            spec fn image(&self) -> Seq<u8>;
            spec fn carries(&self, end:&Self, reads:Seq<Read<Self::Error>>) -> bool;
        }
        type Error;
        fn read(&mut self, offset:u64, block:&mut [u8]) -> (r:Result<(),Self::Error>) {
            requires old(block).len() > 0, offset + old(block).len() <= old(self).image().len(),
                offset + old(block).len() <= u64::MAX,
            ensures final(self).image() == old(self).image(), final(block)@.len() == old(block)@.len(),
                forall|start:&Self,reads:Seq<Read<Self::Error>>| #[trigger] start.carries(old(self),reads) ==>
                    start.carries(final(self),reads.push(receipt(offset,final(block)@,r))),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(file).carries(old(file),Seq::empty()), size <= old(file).image().len(),
    ensures exists|reads:Seq<Read<F::Error>>| #[trigger] old(file).carries(final(file),reads) && finished(reads,size,r),
))]
pub(super) fn scan_file<F: Reader>(file: &mut F, size: u64) -> Result<bool, F::Error> {
    if size < HASH_LEN as u64 {
        return Ok(false);
    }
    let capacity = size.min(BLOCK_SIZE) as usize;
    let mut buffer = vec![0; capacity];
    let mut run = 0;
    let mut offset = 0u64;
    proof_decl! { let ghost mut reads = Seq::<Read<F::Error>>::empty(); }
    proof! { scan_from_zero(observed(reads)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant size >= HASH_LEN, offset <= size <= file.image().len(),
            old(file).carries(file,reads), file.image() == old(file).image(),
            buffer.len() == capacity,
            capacity == if size < BLOCK_SIZE { size as int } else { BLOCK_SIZE as int },
            scheduled(reads,size),
            reads.len() == 0 || reads.last().reply is Ok,
            observed(reads).len() == offset,
            run < HASH_LEN, !has_candidate(observed(reads)),
            run == scan(0,observed(reads)),
            offset > 0 ==> reads.len() > 0,
        decreases size - offset,
    ))]
    while offset < size {
        let length = (size - offset).min(BLOCK_SIZE) as usize;
        let block = &mut buffer.as_mut_slice()[..length];
        proof_decl! { let ghost prior = reads; }
        let read = file.read(offset, block);
        proof! {
            reads = prior.push(receipt(offset,block@,read));
            assert(reads.drop_last() =~= prior);
            assert(old(file).carries(file,reads));
        }
        read?;
        let found = scan_candidates(block, &mut run);
        proof! {
            scan_join(0,observed(prior),block@);
            scan_from_zero(observed(reads));
        }
        if found {
            return Ok(true);
        }
        offset += length as u64;
    }
    Ok(false)
}
