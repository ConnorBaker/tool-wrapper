//! Public reads, writes and rewrites share the admitted artifact's live state.

use crate::artifact_storage::Positioned;
use crate::elf_exact_read::Allocator;
use crate::native_artifact::{self as artifact, Artifact, Error, Kernel};
use vstd::prelude::*;

verus! {

spec fn magic() -> Seq<u8> { seq![0x7fu8, b'E', b'L', b'F'] }

fn is_elf<K:Kernel,A:Allocator>(output:&mut Artifact<'_,K,A>) -> (r:Result<bool,Error>)
    requires old(output).ready(),
    ensures
        final(output).ready(), final(output).image() == old(output).image(),
        final(output).descriptor() == old(output).descriptor(), final(output).buffered() == old(output).buffered(),
        if old(output).image().len() < 4 {
            r == Ok(false) && *final(output) == *old(output)
        } else {
            &&& r matches Ok(answer) ==> answer == (old(output).image().take(4) == magic())
            &&& r matches Err(e) ==> *old(output) is File && (e == Error::UnexpectedEof || e is Os)
            &&& match (*old(output),*final(output)) {
                (Artifact::File(before),Artifact::File(after)) => {
                    &&& before.file.allocator == after.file.allocator
                    &&& artifact::retains(&before.file.kernel,&after.file.kernel)
                    &&& artifact::readable(before.file.kernel,after.file.kernel) ==> r is Ok
                    &&& exists|prefix:Seq<u8>,status:Result<(),Error>| prefix.len() == 4 &&
                        #[trigger] artifact::read_attempt(before.file.kernel,after.file.kernel,0,prefix,status) &&
                        match status {
                            Ok(()) => r == Ok(prefix == magic()) && prefix == old(output).image().take(4),
                            Err(e) => r == Err(e),
                        }
                },
                _ => true,
            }
        },
{
    let magic = [0x7f, b'E', b'L', b'F'];
    assert(magic@ =~= crate::artifact_read::magic());
    output.starts_with(&magic)
}

}
