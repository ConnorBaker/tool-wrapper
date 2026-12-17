//! Scan full positioned blocks through the first candidate, error, or logical end.

use super::scan::{HASH_LEN, scan_candidates};
#[cfg(verus_keep_ghost)]
use super::scan::{candidate_at, has_candidate, scan, scan_from_zero, scan_join};
#[cfg(not(verus_keep_ghost))]
use crate::artifact::positioned_file::read_at;
#[cfg(verus_keep_ghost)]
use crate::{
    artifact_positioned_file::{Reads, outcome, read_at, stable_image},
    elf_exact_read::{progress, read_receipt},
    installed_open::slot,
    transfers::{advancing, recorded},
};
use std::{fs::File, io};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const BLOCK_SIZE: u64 = 64 * 1024;

verus! {
    type Cut = (nat,nat);
    type Failure = Option<(Seq<u8>,io::Error)>;

    spec fn boundary(i:int,size:u64) -> int {
        if i * BLOCK_SIZE <= size { i * BLOCK_SIZE } else { size as int }
    }

    spec fn prefix(trace:Reads, cut:Cut) -> Reads {
        (trace.0.take(cut.0 as int),cut.1)
    }

    spec fn block(
        fd:i32,image:Seq<u8>,size:u64,trace:Reads,i:int,start:Cut,end:Cut,failed:Failure,
    ) -> bool {
        let from = boundary(i,size);
        let to = boundary(i+1,size);
        let before = prefix(trace,start);
        let after = prefix(trace,end);
        &&& size >= HASH_LEN && from < size
        &&& !has_candidate(image.take(from))
        &&& start.0 <= end.0 <= trace.0.len()
        &&& recorded(before,after,fd as int,|n:usize| n as nat)
        &&& match failed {
            None => read_receipt(from,start.0,after.0,image,image.subrange(from,to),Ok(())),
            Some((bytes,e)) => bytes.len() == to-from &&
                read_receipt(from,start.0,after.0,image,bytes,outcome(Err(e))),
        }
    }

    #[verifier::opaque]
    spec fn records(fd:i32,image:Seq<u8>,size:u64,origin:Reads,trace:Reads,cuts:Seq<Cut>,failed:Failure) -> bool {
        &&& origin.0.is_prefix_of(trace.0)
        &&& (trace.0.len(),trace.1) == if cuts.len() == 0 { (origin.0.len(),origin.1) } else { cuts.last() }
        &&& forall|i:int| 0 <= i < cuts.len() ==> block(fd,image,size,trace,i,
            if i == 0 { (origin.0.len(),origin.1) } else { cuts[i-1] },#[trigger] cuts[i],
            if i+1 == cuts.len() { failed } else { None })
    }

    proof fn append(
        fd:i32,image:Seq<u8>,size:u64,origin:Reads,trace:Reads,end:Reads,cuts:Seq<Cut>,failed:Failure,
    )
        requires records(fd,image,size,origin,trace,cuts,None), trace.0.is_prefix_of(end.0),
            block(fd,image,size,end,cuts.len() as int,(trace.0.len(),trace.1),(end.0.len(),end.1),failed),
        ensures records(fd,image,size,origin,end,cuts.push((end.0.len(),end.1)),failed),
    {
        reveal(records);
        broadcast use vstd::seq::lemma_seq_subrange_composition;
        let next = cuts.push((end.0.len(),end.1));
        assert forall|i:int| 0 <= i < next.len() implies block(fd,image,size,end,i,
            if i == 0 { (origin.0.len(),origin.1) } else { next[i-1] },#[trigger] next[i],
            if i+1 == next.len() { failed } else { None })
        by {
            if i < cuts.len() {
                let start = if i == 0 { (origin.0.len(),origin.1) } else { cuts[i-1] };
                assert(block(fd,image,size,trace,i,start,cuts[i],None));
                assert(prefix(trace,start) =~= prefix(end,start));
                assert(prefix(trace,cuts[i]) =~= prefix(end,cuts[i]));
            }
        }
    }

    proof fn begin(fd:i32,image:Seq<u8>,size:u64,trace:Reads)
        ensures records(fd,image,size,trace,trace,Seq::empty(),None),
    { reveal(records); }

    spec fn failure(bytes:Seq<u8>,reply:io::Result<()>) -> Failure {
        match reply { Err(e) => Some((bytes,e)), Ok(()) => None }
    }

    proof fn observe(
        fd:i32,image:Seq<u8>,size:u64,origin:Reads,prior:Reads,end:Reads,cuts:Seq<Cut>,
        offset:u64,bytes:Seq<u8>,reply:io::Result<()>,
    )
        requires records(fd,image,size,origin,prior,cuts,None),
            size >= HASH_LEN, offset < size, !has_candidate(image.take(offset as int)),
            offset == boundary(cuts.len() as int,size),
            offset+bytes.len() == boundary(cuts.len() as int+1,size),
            recorded(prior,end,fd as int,|n:usize| n as nat),
            read_receipt(offset as int,prior.0.len(),end.0,image,bytes,outcome(reply)),
        ensures records(fd,image,size,origin,end,cuts.push((end.0.len(),end.1)),failure(bytes,reply)),
            reply matches Err(e) ==> scanned(fd,image,size,origin,end,Err(e)) && !advancing(origin.0.len(),end.0),
            reply is Ok ==> bytes == image.subrange(offset as int,offset+bytes.len()),
    {
        let failed = failure(bytes,reply);
        assert(prefix(end,(prior.0.len(),prior.1)) =~= prior);
        assert(prefix(end,(end.0.len(),end.1)) =~= end);
        append(fd,image,size,origin,prior,end,cuts,failed);
        if let Err(e) = reply {
            if advancing(origin.0.len(),end.0) {
                reveal(records);
                progress(prior.0.len(),end.0,offset as int,offset+bytes.len(),outcome(Err(e)));
            }
            finish(fd,image,size,origin,end,cuts.push((end.0.len(),end.1)),failed,Err(e));
        }
    }

    proof fn finish(
        fd:i32,image:Seq<u8>,size:u64,origin:Reads,trace:Reads,cuts:Seq<Cut>,failed:Failure,result:io::Result<bool>,
    )
        requires records(fd,image,size,origin,trace,cuts,failed), size >= HASH_LEN, cuts.len() > 0,
            match failed {
                Some((_,e)) => result == Err(e),
                None => {
                    let end = boundary(cuts.len() as int,size);
                    let matched = has_candidate(image.take(end));
                    &&& !matched ==> end == size
                    &&& result == Ok(matched)
                },
            },
        ensures scanned(fd,image,size,origin,trace,result),
    {}
    pub(crate) closed spec fn scanned(
        fd:i32,image:Seq<u8>,size:u64,origin:Reads,trace:Reads,result:io::Result<bool>,
    ) -> bool {
        if size < HASH_LEN { trace == origin && result == Ok(false) }
        else {
            exists|cuts:Seq<Cut>, failed:Failure|
                #[trigger] records(fd,image,size,origin,trace,cuts,failed) && cuts.len() > 0 &&
                match failed {
                    Some((_,e)) => result == Err(e),
                    None => {
                        let end = boundary(cuts.len() as int,size);
                        let matched = has_candidate(image.take(end));
                        &&& !matched ==> end == size
                        &&& result == Ok(matched)
                    },
                }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stable_image(file,image@), size <= image@.len(),
    ensures scanned(slot(file),image@,size,old(log)@,final(log)@,r),
        r is Ok ==> r == Ok(has_candidate(image@.take(size as int))),
        size < HASH_LEN ==> final(log)@ == old(log)@,
        advancing(old(log)@.0.len(),final(log)@.0) ==> r is Ok,
))]
pub(super) fn scan_file(
    file: &File,
    size: u64,
    #[cfg(verus_keep_ghost)] image: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] log: &mut Ghost<Reads>,
) -> io::Result<bool> {
    if size < HASH_LEN as u64 {
        proof! { assert forall|i:int| !#[trigger] candidate_at(image@.take(size as int),i) by {}; }
        return Ok(false);
    }
    let capacity = size.min(BLOCK_SIZE) as usize;
    let mut buffer = vec![0; capacity];
    let mut run = 0;
    let mut offset = 0u64;
    proof_decl! { let ghost mut cuts = Seq::<Cut>::empty(); }
    proof! {
        assert(image@.take(0) =~= Seq::empty());
        scan_from_zero(image@.take(0));
        begin(slot(file),image@,size,log@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant size >= HASH_LEN, offset <= size <= image@.len(), stable_image(file,image@),
            records(slot(file),image@,size,old(log)@,log@,cuts,None),
            buffer.len() == capacity, capacity == if size < BLOCK_SIZE { size as int } else { BLOCK_SIZE as int },
            offset == boundary(cuts.len() as int,size),
            run < HASH_LEN, !has_candidate(image@.take(offset as int)),
            run == scan(0,image@.take(offset as int)),
            offset > 0 ==> cuts.len() > 0,
        decreases size - offset,
    ))]
    while offset < size {
        let length = (size - offset).min(BLOCK_SIZE) as usize;
        let buffer = &mut buffer.as_mut_slice()[..length];
        proof_decl! { let ghost prior = log@; }
        let read = read_at(
            file,
            offset,
            buffer,
            #[cfg(verus_keep_ghost)]
            image,
            #[cfg(verus_keep_ghost)]
            log,
        );
        proof! {
            assert(offset+length == boundary(cuts.len() as int+1,size));
            observe(slot(file),image@,size,old(log)@,prior,log@,cuts,offset,buffer@,read);
            cuts = cuts.push((log@.0.len(),log@.1));
        }
        read?;
        let found = scan_candidates(buffer, &mut run);
        proof! {
            let prefix = image@.take(offset as int);
            let through_block = image@.take(offset+length);
            assert(prefix + buffer@ =~= through_block);
            scan_join(0,prefix,buffer@);
            scan_from_zero(through_block);
        }
        if found {
            proof! {
                let at = choose|i:int| #[trigger] candidate_at(image@.take(offset+length),i);
                broadcast use vstd::seq::lemma_seq_subrange_composition;
                assert(candidate_at(image@.take(size as int),at));
                finish(slot(file),image@,size,old(log)@,log@,cuts,None,Ok(true));
            }
            return Ok(true);
        }
        offset += length as u64;
    }
    proof! { finish(slot(file),image@,size,old(log)@,log@,cuts,None,Ok(false)); }
    Ok(false)
}
