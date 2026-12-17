//! Read consecutive blocks until the first complete candidate, read error, or logical end.

use super::scan::{HASH_LEN, scan_candidates};
#[cfg(verus_keep_ghost)]
use super::scan::{candidate_at, has_candidate, scan, scan_from_zero, scan_join};
#[cfg(not(verus_keep_ghost))]
use crate::artifact::storage::{ReadAt, Storage};
#[cfg(verus_keep_ghost)]
use crate::artifact_storage::{ReadAt, Storage};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const BLOCK_SIZE: u64 = 64 * 1024;

verus! {
    pub(super) struct Read<F: ReadAt> {
        pub after: F,
        pub offset: u64,
        pub block: Seq<u8>,
        pub reply: Result<(), F::Error>,
    }

    pub(super) open spec fn cut<F: ReadAt>(start: &F, reads: Seq<Read<F>>, i: int) -> F {
        if i == 0 { *start } else { reads[i-1].after }
    }

    pub(super) open spec fn records<F: ReadAt>(start: &F, end: &F, reads: Seq<Read<F>>) -> bool {
        &&& *end == cut(start,reads,reads.len() as int)
        &&& start.frames(end)
        &&& forall|i:int| 0 <= i < reads.len() ==> {
            let read = #[trigger] reads[i];
            let before = cut(start,reads,i);
            start.frames(&before) && before.exact_read(&read.after,read.offset,read.block,read.reply)
        }
    }

    proof fn append<F: ReadAt>(start:&F, before:&F, reads:Seq<Read<F>>, read:Read<F>)
        requires records(start,before,reads), before.frames(&read.after), before.exact_read(&read.after,read.offset,read.block,read.reply),
        ensures records(start,&read.after,reads.push(read)),
    {
        start.keep(before,&read.after);
        let next=reads.push(read);
        assert forall|i:int| 0 <= i < next.len() implies {
            let q=#[trigger] next[i];
            let p=cut(start,next,i);
            start.frames(&p) && p.exact_read(&q.after,q.offset,q.block,q.reply)
        } by {
            assert(cut(start,next,i) == cut(start,reads,i));
        }
    }

    pub(super) open spec fn observed<F: ReadAt>(reads: Seq<Read<F>>) -> Seq<u8> {
        reads.fold_left(Seq::empty(), |bytes: Seq<u8>, call: Read<F>|
            if call.reply is Ok { bytes + call.block } else { bytes })
    }

    pub(super) open spec fn scheduled<F: ReadAt>(reads: Seq<Read<F>>, size: u64) -> bool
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
            &&& call.block.len() == if size - before.len() < BLOCK_SIZE { size - before.len() } else { BLOCK_SIZE as int }
        }
    }

    pub(super) open spec fn finished<F: ReadAt>(reads: Seq<Read<F>>, size: u64, result: Result<bool,F::Error>) -> bool {
        &&& scheduled(reads,size)
        &&& if size < HASH_LEN {
            reads.len() == 0 && result == Ok(false)
        } else {
            &&& reads.len() > 0
            &&& match reads.last().reply {
                Err(error) => result == Err(error),
                Ok(()) => {
                    let bytes = observed(reads);
                    &&& bytes.len() <= size
                    &&& !has_candidate(bytes) ==> bytes.len() == size
                    &&& result == Ok(has_candidate(bytes))
                }
            }
        }
    }

    pub(super) open spec fn scanned<F: ReadAt>(start:&F,end:&F,size:u64,r:Result<bool,F::Error>) -> bool {
        exists|reads:Seq<Read<F>>| #[trigger] records(start,end,reads) && finished(reads,size,r)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(file).frames(old(file)), size <= old(file).image().len(),
    ensures scanned(old(file),final(file),size,r), final(file).image() == old(file).image(),
        r is Ok ==> r == Ok(has_candidate(old(file).image().take(size as int))),
        size < HASH_LEN ==> *final(file) == *old(file),
))]
fn scan_file<F: ReadAt>(file: &mut F, size: u64) -> Result<bool, F::Error> {
    if size < HASH_LEN as u64 {
        proof! {
            assert forall|i:int| !#[trigger] candidate_at(old(file).image().take(size as int),i) by {};
            assert(records(old(file),file,Seq::empty()));
        }
        return Ok(false);
    }
    let capacity = size.min(BLOCK_SIZE) as usize;
    let mut buffer = vec![0; capacity];
    let mut run = 0;
    let mut offset = 0u64;
    proof_decl! { let ghost mut reads = Seq::<Read<F>>::empty(); }
    proof! {
        scan_from_zero(observed(reads));
        assert(observed(reads) =~= file.image().take(0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant size >= HASH_LEN, offset <= size <= file.image().len(),
            records(old(file),file,reads), file.image() == old(file).image(),
            buffer.len() == capacity,
            capacity == if size < BLOCK_SIZE { size as int } else { BLOCK_SIZE as int },
            scheduled(reads,size), reads.len() == 0 || reads.last().reply is Ok,
            observed(reads) == file.image().take(offset as int), observed(reads).len() == offset,
            run < HASH_LEN, !has_candidate(observed(reads)),
            run == scan(0,observed(reads)),
            offset > 0 ==> reads.len() > 0,
        decreases size - offset,
    ))]
    while offset < size {
        let length = (size - offset).min(BLOCK_SIZE) as usize;
        let block = &mut buffer.as_mut_slice()[..length];
        proof_decl! { let ghost prior = reads; let ghost before = *file; }
        let read = file.read_into(offset, block);
        proof! {
            let event = Read{after:*file,offset,block:block@,reply:read};
            append(old(file),&before,prior,event);
            reads = prior.push(event);
            assert(reads.drop_last() =~= prior);
        }
        read?;
        let found = scan_candidates(block, &mut run);
        proof! {
            scan_join(0,observed(prior),block@);
            scan_from_zero(observed(reads));
            assert(observed(reads) =~= file.image().take(offset + length));
        }
        if found {
            proof! {
                let at = choose|i:int| #[trigger] candidate_at(observed(reads),i);
                broadcast use vstd::seq::lemma_seq_subrange_composition;
                assert(candidate_at(file.image().take(size as int),at));
            }
            return Ok(true);
        }
        offset += length as u64;
    }
    Ok(false)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires match &*old(source) {
        Storage::Bytes(_) => true,
        Storage::File(open) => open.file.frames(open.file) && open.size <= open.file.image().len(),
    },
    ensures match (&*old(source), &*final(source)) {
        (Storage::Bytes(before),Storage::Bytes(after)) => before == after && r == Ok(has_candidate(before@)),
        (Storage::File(before),Storage::File(after)) => before.size == after.size && *final(before.file) == *final(after.file) &&
            scanned(before.file,after.file,before.size,r) &&
            after.file.image() == before.file.image() &&
            (r is Ok ==> r == Ok(has_candidate(before.file.image().take(before.size as int)))) &&
            (before.size < HASH_LEN ==> *after.file == *before.file),
        _ => false,
    },
))]
// The descriptor and sampled length are selected together from the same storage value.
pub(super) fn scan_storage<F: ReadAt>(
    source: &mut Storage<&[u8], &mut F>,
) -> Result<bool, F::Error> {
    match source {
        Storage::Bytes(bytes) => {
            let mut run = 0;
            proof! { scan_from_zero(bytes@); }
            Ok(scan_candidates(bytes, &mut run))
        }
        Storage::File(open) => scan_file(open.file, open.size),
    }
}
