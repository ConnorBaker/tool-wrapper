//! The public store scan uses the admitted storage's positioned reads.

use crate::artifact_storage::{FileStorage, ReadAt, Storage};
use crate::elf_exact_read::Allocator;
use crate::native_artifact::{self as artifact, Artifact, Backing, Error, Kernel};
use crate::positioned::{self, Read};
use crate::scan::{HASH_LEN, has_candidate};
use vstd::prelude::*;

verus! {

fn scan_admitted<K:Kernel,A:Allocator>(output:&mut Artifact<'_,K,A>) -> (r:Result<bool,Error>)
    requires old(output).ready(),
    ensures final(output).ready(), final(output).image() == old(output).image(),
        final(output).descriptor() == old(output).descriptor(),
        final(output).buffered() == old(output).buffered(),
        r is Ok ==> r == Ok(has_candidate(old(output).image())),
        r matches Err(e) ==> e is Os || e == Error::UnexpectedEof,
        old(output).image().len() < HASH_LEN ==> r == Ok(false) && *final(output) == *old(output),
        match (&*old(output),&*final(output)) {
            (Artifact::Bytes(before),Artifact::Bytes(after)) => before == after && r is Ok,
            (Artifact::File(before),Artifact::File(after)) => {
                &&& positioned::scanned(&before.file,&after.file,before.size,r)
                &&& artifact::readable(before.file.kernel,after.file.kernel) ==> r is Ok
            },
            _ => false,
        },
{
    let mut reader = match output {
        Artifact::Bytes(bytes) => Storage::Bytes(&**bytes),
        Artifact::File(open) => Storage::File(FileStorage { file: &mut open.file, size: open.size }),
    };
    let result = positioned::scan_storage(&mut reader);
    proof {
        if let (Artifact::File(before),Storage::File(after)) = (&*old(output),&reader) {
            let reads = choose|reads:Seq<Read<Backing<K,A>>>|
                #[trigger] positioned::records(&before.file,after.file,reads) && positioned::finished(reads,before.size,result);
            assert(before.file.image().take(before.size as int) =~= before.file.image());
            if let Err(e) = result {
                let cut = positioned::cut(&before.file,reads,reads.len()-1);
                assert(cut.exact_read(&reads.last().after, reads.last().offset, reads.last().block, reads.last().reply));
                assert(reads.last().after == *after.file);
                if artifact::readable(before.file.kernel,after.file.kernel) {
                    artifact::read_progress(cut.kernel,after.file.kernel,reads.last().offset,reads.last().block,Err(e));
                }
            }
        }
    }
    result
}

}
