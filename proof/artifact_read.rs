//! Public reads, writes and rewrites share the admitted artifact's live state.

use crate::artifact_storage::{FileStorage, PositionedRead, Storage};
use crate::elf_exact_read::{self as exact, Allocator, pread::Scoped};
use crate::native_artifact::{self as artifact, Artifact, Error, Kernel};
use vstd::prelude::*;

verus! {

impl<K:Kernel,A:Allocator> Artifact<'_,K,A> {
    // Borrowed storage needs a buffer allocator. A file already has one.
    pub(crate) fn read(&mut self, allocator:&mut Option<A>, offset:u64, count:u64)
        -> (r:Result<Vec<u8>,Error>)
        requires old(self).ready(), old(self).memory() ==>
            (*old(allocator) matches Some(a) && a.permitted_reservations().contains(a.reservations())),
        ensures
            final(self).ready(), final(self).image() == old(self).image(),
            final(self).descriptor() == old(self).descriptor(), final(self).buffered() == old(self).buffered(),
            if offset + count > old(self).image().len() {
                r == Err(Error::Outside) && *final(self) == *old(self) && *final(allocator) == *old(allocator)
            } else {
                &&& r != Err(Error::Outside)
                &&& r matches Ok(bytes) ==> bytes@ == old(self).image().subrange(offset as int,offset+count)
                &&& match (*old(self), *final(self)) {
                    (Self::Bytes(before), Self::Bytes(after)) => {
                        let initial = old(allocator).unwrap();
                        let current = final(allocator).unwrap();
                        let reservations = current.reservations();
                        let event = reservations.last();
                        &&& before == after && *final(allocator) is Some
                        &&& current.permitted_reservations() == initial.permitted_reservations()
                        &&& current.permitted_reservations().contains(reservations)
                        &&& reservations == initial.reservations().push(event)
                        &&& event.0 == count
                        &&& if r is Ok { event.1 is Some } else { r == Err(Error::Allocation) && event.1 is None }
                    },
                    (Self::File(before), Self::File(after)) => {
                        &&& *final(allocator) == *old(allocator)
                        &&& before.size == after.size && before.file.operations == after.file.operations
                        &&& artifact::retains(&before.file.kernel,&after.file.kernel)
                        &&& count <= usize::MAX && artifact::readable(before.file.kernel,after.file.kernel) &&
                            artifact::reserved(before.file.allocator,after.file.allocator) ==> r is Ok
                        &&& exists|raw:Result<Vec<u8>,exact::Error>|
                            #[trigger] exact::exact_effect((Scoped(before.file.kernel),before.file.allocator),
                                (Scoped(after.file.kernel),after.file.allocator),(offset,count),raw)
                            && r == artifact::read_result(raw)
                    },
                    _ => false,
                }
            },
    {
        let mut reader = match self {
            Self::Bytes(bytes) => Storage::Bytes(&**bytes),
            Self::File(open) => Storage::File(FileStorage { file: &mut open.file, size: open.size }),
        };
        reader.read_range(allocator,offset,count)
    }
}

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
                    &&& before.file.allocator == after.file.allocator && before.file.operations == after.file.operations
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
    let mut reader = match output {
        Artifact::Bytes(bytes) => Storage::Bytes(&**bytes),
        Artifact::File(open) => Storage::File(FileStorage { file: &mut open.file, size: open.size }),
    };
    let result = reader.starts_with(&magic);
    proof {
        let bytes = old(output).image();
        if bytes.len() >= 4 {
            assert(bytes.take(4) =~= bytes.subrange(0,4));
        }
        if let (Artifact::File(before),Storage::File(after)) = (&*old(output),&reader) {
            if before.size >= 4 {
                let (prefix,status) = choose|prefix:Seq<u8>,status:Result<(),Error>|
                    prefix.len() == 4 &&
                    #[trigger] <artifact::Backing<K,A> as PositionedRead>::exact_read(before.file,*after.file,0,prefix,status) &&
                    match status {
                        Ok(()) => result == Ok(prefix == magic@),
                        Err(e) => result == Err(e),
                    };
                assert(artifact::read_attempt(before.file.kernel,after.file.kernel,0,prefix,status));
                assert(status is Ok ==> prefix == bytes.take(4));
            }
        }
    }
    result
}

}
