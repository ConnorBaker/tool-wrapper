//! Apply a whole-artifact callback to a fixed buffer or a positioned file snapshot.

#[cfg(verus_keep_ghost)]
use crate::file_bytes::positioned_write;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

proof_trait! {
    trait Editor: Sized {
        spec {
            spec fn decision(&self, snapshot: Seq<u8>) -> Result<Option<Vec<u8>>, Self::Error>;
            spec fn length_error() -> Self::Error;
        }
        type Error;
        fn edit(self, snapshot: &[u8]) -> (r: Result<Option<Vec<u8>>, Self::Error>) {
            ensures r == self.decision(snapshot@),
        }
        fn wrong_length() -> (r: Self::Error) { ensures r == Self::length_error(), }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match edit.decision(old(output)@) {
        Err(e) => r == Err(e) && final(output)@ == old(output)@,
        Ok(None) => r == Ok(()) && final(output)@ == old(output)@,
        Ok(Some(bytes)) => if bytes.len() == old(output).len() {
            r == Ok(()) && final(output)@ == bytes@
        } else { r == Err(E::length_error()) && final(output)@ == old(output)@ },
    },
))]
pub(super) fn borrowed<E: Editor>(output: &mut [u8], edit: E) -> Result<(), E::Error> {
    if let Some(bytes) = edit.edit(output)? {
        if bytes.len() != output.len() {
            return Err(E::wrong_length());
        }
        output.copy_from_slice(&bytes);
    }
    Ok(())
}

verus! {
    pub(super) enum Operation<E> {
        Read(u64, Result<(), E>),
        Resize(u64, Result<(), E>),
        Write(u64, Seq<u8>, Result<(), E>),
    }

    pub(super) open spec fn resized(image: Seq<u8>, size: u64) -> Seq<u8> {
        Seq::new(size as nat, |i: int| if i < image.len() { image[i] } else { 0u8 })
    }
}

proof_trait! {
    trait Backing {
        spec {
            open spec fn ready(&self) -> bool { true }
            open spec fn descriptor(&self) -> Option<(u32,int,int,bool)> { None }
            spec fn image(&self) -> Seq<u8>;
            spec fn buffered(&self) -> bool;
            // Native evidence for exactly the operations since this state.
            spec fn witnessed(&self, end: &Self) -> bool;
            spec fn operations(&self) -> Seq<Operation<Self::Error>>;
        }
        type Error;
        fn snapshot(&mut self, size: u64) -> (r: Result<Vec<u8>, Self::Error>) {
            requires old(self).ready(), size <= old(self).image().len(),
            ensures old(self).witnessed(final(self)),
                final(self).ready(), final(self).descriptor() == old(self).descriptor(), final(self).image() == old(self).image(), final(self).buffered() == old(self).buffered(),
                final(self).operations() == old(self).operations().push(Operation::Read(size, match r {
                    Err(e) => Err(e), Ok(_) => Ok(()),
                })), r matches Ok(bytes) ==> size <= old(self).image().len() && bytes@ == old(self).image().take(size as int),
        }
        fn resize(&mut self, size: u64) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(),
            ensures forall|start: &Self| start.witnessed(old(self)) ==> #[trigger] start.witnessed(final(self)),
                final(self).ready(), final(self).descriptor() == old(self).descriptor(), final(self).operations() == old(self).operations().push(Operation::Resize(size, r)),
                final(self).buffered() == old(self).buffered(),
                final(self).image() == if r is Ok { resized(old(self).image(), size) } else { old(self).image() },
        }
        fn write(&mut self, offset: u64, bytes: &[u8]) -> (r: Result<(), Self::Error>) {
            requires offset == 0, bytes.len() <= old(self).image().len(), old(self).ready(),
            ensures forall|start: &Self| start.witnessed(old(self)) ==> #[trigger] start.witnessed(final(self)),
                final(self).ready(), final(self).descriptor() == old(self).descriptor(), final(self).operations() == old(self).operations().push(Operation::Write(offset, bytes@, r)),
                final(self).buffered() == old(self).buffered(),
                positioned_write(old(self).image(), offset, bytes@, final(self).image(), old(self).buffered(), r),
        }
    }
}

verus! {
    pub(super) open spec fn finished<E: Editor>(edit: E, original: u64, size: u64, before: Seq<u8>,
        after: Seq<u8>, buffered: bool, operations: Seq<Operation<E::Error>>, result: Result<(), E::Error>) -> bool {
        let unchanged = before == after && original == size;
        &&& operations.len() >= 1
        &&& match operations[0] {
            Operation::Read(n, Err(e)) => n == original && operations.len() == 1 && result == Err(e) && unchanged,
            Operation::Read(n, Ok(())) => n == original && n <= before.len() &&
                match edit.decision(before.take(n as int)) {
                    Err(e) => operations.len() == 1 && unchanged && result == Err(e),
                    Ok(None) => operations.len() == 1 && unchanged && result == Ok(()),
                    Ok(Some(bytes)) => {
                        let wanted = bytes.len() as u64;
                        let write = Operation::Write(0, bytes@, result);
                        if wanted == original {
                            operations.len() == 2 && operations[1] == write && size == original &&
                                positioned_write(before, 0, bytes@, after, buffered, result)
                        } else {
                            operations.len() >= 2 && match operations[1] {
                                Operation::Resize(s, Err(e)) => s == wanted && operations.len() == 2 &&
                                    result == Err(e) && unchanged,
                                Operation::Resize(s, Ok(())) => s == wanted && operations.len() == 3 &&
                                    operations[2] == write && size == wanted &&
                                    positioned_write(resized(before, wanted), 0, bytes@, after, buffered, result),
                                _ => false,
                            }
                        }
                    },
                },
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).operations().len() == 0, old(io).ready(), *old(size) <= old(io).image().len(),
    ensures old(io).witnessed(final(io)), final(io).ready(), final(io).descriptor() == old(io).descriptor(),
        finished(edit, *old(size), *final(size), old(io).image(), final(io).image(),
            old(io).buffered(), final(io).operations(), r),
        *old(size) == old(io).image().len() ==> *final(size) == final(io).image().len(),
        *old(size) == old(io).image().len() && r is Ok ==> match edit.decision(old(io).image()) {
            Ok(Some(bytes)) => final(io).image() == bytes@ && *final(size) == bytes.len(),
            Ok(None) => final(io).image() == old(io).image() && *final(size) == *old(size),
            _ => false,
        },
))]
pub(super) fn file<F: Backing, E: Editor<Error = F::Error>>(
    io: &mut F,
    size: &mut u64,
    edit: E,
) -> Result<(), F::Error> {
    proof! {
        if *size == io.image().len() {
            assert(io.image().take(*size as int) =~= io.image());
        }
    }
    let Some(bytes) = edit.edit(&io.snapshot(*size)?)? else {
        return Ok(());
    };
    let new_size = bytes.len() as u64;
    if *size != new_size {
        io.resize(new_size)?;
        *size = new_size;
    }
    let result = io.write(0, &bytes);
    proof! {
        if *old(size) == old(io).image().len() && result is Ok {
            assert(io.image() =~= bytes@);
        }
    }
    result
}
