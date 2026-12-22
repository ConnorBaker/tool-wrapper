//! Share byte-range selection and effect sequencing across artifact backings.

use super::rewrite;
#[cfg(verus_keep_ghost)]
use crate::file_bytes::positioned_write;
use crate::file_bytes::range_end;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes in a fixed-size memory buffer or an open, seekable file.
pub enum Storage<'a, F> {
    /// A borrowed buffer whose length is fixed for the duration of an edit.
    Bytes(&'a mut [u8]),
    /// A file and the length observed on its descriptor.
    File(FileStorage<F>),
}

/// A file and the length observed on its descriptor.
pub struct FileStorage<F> {
    pub(crate) file: F,
    pub(crate) size: u64,
}

#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F> Storage<'_, F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires forall|arg:&mut Self| *arg == Self::File(FileStorage {file,size})
            ==> #[trigger] edit.requires((arg,)),
        ensures exists|arg:&mut Self| *arg == Self::File(FileStorage {file,size})
            && #[trigger] edit.ensures((arg,),r),
    ))]
    pub(super) fn edit_file<R, C: FnOnce(&mut Self) -> R>(file: F, size: u64, edit: C) -> R {
        crate::invoke::one(edit, &mut Self::File(FileStorage { file, size }))
    }
}

impl<F> Storage<'_, F> {
    /// Return the buffer length or the recorded file length in bytes. File
    /// construction records the descriptor's size and a successful resize updates it.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(len =>
        ensures len as nat == match self {
            Self::Bytes(bytes) => bytes.len() as nat, Self::File(open) => open.stored_size(),
        },
    ))]
    pub const fn size(&self) -> u64 {
        match self {
            Self::Bytes(bytes) => bytes.len() as u64,
            Self::File(open) => open.size,
        }
    }
}

verus! {
    impl<F> FileStorage<F> {
        pub open(crate) spec fn stored_size(&self) -> nat { self.size as nat }
    }

    impl<F> Storage<'_, F> {
        pub(crate) open spec fn file_case(self) -> FileStorage<F>
            recommends self is File,
        {
            match self {
                Self::File(open) => open,
                _ => arbitrary(),
            }
        }
    }
}

proof_trait! {
    trait Positioned: Sized {
        spec {
            open spec fn ready(&self) -> bool { true }
            open spec fn descriptor(&self) -> Option<(u32,int,int,bool)> { None }
            spec fn image(&self) -> Seq<u8>;
            spec fn buffered(&self) -> bool;
            spec fn retained(&self, end: &Self) -> bool;
            spec fn resize_observed(&self, end: &Self, size: u64, r: Result<(),Self::Error>) -> bool;
            proof fn retained_through(&self, middle: &Self, end: &Self)
                requires self.retained(middle), middle.retained(end),
                ensures self.retained(end);
            spec fn exact_read(&self, end: &Self, offset: u64,
                into: Seq<u8>, r: Result<(), Self::Error>) -> bool;
            spec fn memory_allocator_ready(allocator: &Self::Allocator) -> bool;
            spec fn memory_allocated(before: &Self::Allocator, after: &Self::Allocator, count: u64,
                r: Result<Vec<u8>, Self::Error>) -> bool;
            spec fn range_read(&self, end: &Self, offset: u64, count: u64,
                r: Result<Vec<u8>, Self::Error>) -> bool;
            spec fn outside_error() -> Self::Error;
            spec fn mode_checked(&self, end: &Self, r: Result<(), Self::Error>) -> bool;
            spec fn range_written(&self, end: &Self, at: u64, bytes: Seq<u8>,
                r: Result<(), Self::Error>) -> bool;
        }
        type Error;
        type Allocator;
        fn read_into(&mut self, offset: u64, into: &mut [u8]) -> (r: Result<(), Self::Error>) {
            requires offset + old(into).len() <= old(self).image().len(),
                offset + old(into).len() <= u64::MAX,
            ensures final(into).len() == old(into).len(),
                final(self).image() == old(self).image(),
                old(self).exact_read(final(self), offset, final(into)@, r),
                r is Ok ==> final(into)@ == old(self).image().subrange(offset as int, offset+old(into).len()),
        }
        fn read_owned(&mut self,offset:u64,count:u64) -> (r:Result<Vec<u8>,Self::Error>) {
            requires old(self).ready(),offset + count <= old(self).image().len(),offset + count <= u64::MAX,
            ensures old(self).range_read(final(self),offset,count,r),
                old(self).retained(final(self)), final(self).ready(),
                final(self).descriptor()==old(self).descriptor(), final(self).image()==old(self).image(),
                final(self).buffered()==old(self).buffered(),
                r matches Ok(bytes) ==> bytes@==old(self).image().subrange(offset as int,offset+count),
        }
        fn reserve(allocator: &mut Self::Allocator, count: usize) -> (r: Result<Vec<u8>, Self::Error>) {
            requires Self::memory_allocator_ready(old(allocator)),
            ensures Self::memory_allocated(old(allocator), final(allocator), count as u64, r),
                r matches Ok(bytes) ==> bytes.len() == 0,
        }
        fn resize(&mut self, size: u64) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(),
            ensures old(self).retained(final(self)), final(self).ready(),
                final(self).descriptor() == old(self).descriptor(), final(self).buffered() == old(self).buffered(),
                old(self).resize_observed(final(self),size,r),
                final(self).image() == if r is Ok { rewrite::resized(old(self).image(), size) } else { old(self).image() },
        }
        fn outside() -> (e: Self::Error) {
            ensures e == Self::outside_error(),
        }
        fn check_mode(&mut self) -> (r: Result<(), Self::Error>) {
            ensures old(self).mode_checked(final(self), r),
                final(self).image() == old(self).image(), final(self).ready() == old(self).ready(),
                final(self).descriptor() == old(self).descriptor(),
                final(self).buffered() == old(self).buffered(),
                old(self).retained(final(self)),
        }
        fn write_range(&mut self, offset: u64, bytes: &[u8]) -> (r: Result<(), Self::Error>) {
            requires offset + bytes.len() <= old(self).image().len(), offset + bytes.len() <= u64::MAX,
            ensures old(self).range_written(final(self), offset, bytes@, r), old(self).retained(final(self)),
                final(self).ready() == old(self).ready(),
                final(self).descriptor() == old(self).descriptor(),
                final(self).buffered() == old(self).buffered(),
                positioned_write(old(self).image(), offset, bytes@, final(self).image(),
                    old(self).buffered(), r),
        }
    }
}

verus! {
    impl<F: Positioned> Storage<'_, F> {
        pub(super) open spec fn storage_ready(&self) -> bool {
            match self {
                Self::Bytes(_) => true,
                Self::File(open) => open.file.ready() && open.size == open.file.image().len(),
            }
        }
    }
}

#[allow(private_bounds)]
impl<F: Positioned> Storage<'_, F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match (&*old(self), &*final(self)) {
            (Self::Bytes(a), Self::Bytes(b)) => *final(self) == *old(self) && a@ == b@ && r == Ok(()),
            (Self::File(a), Self::File(b)) => a.size == b.size &&
                a.file.mode_checked(&b.file, r) && a.file.image() == b.file.image() &&
                a.file.ready() == b.file.ready() && a.file.descriptor() == b.file.descriptor() &&
                a.file.buffered() == b.file.buffered() && a.file.retained(&b.file),
            _ => false,
        },
    ))]
    pub(super) fn check_storage_mode(&mut self) -> Result<(), F::Error> {
        match self {
            Self::Bytes(_) => Ok(()),
            Self::File(open) => open.file.check_mode(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).storage_ready(),
        ensures final(self).storage_ready(),
            match (&*old(self), &*final(self)) {
                (Self::Bytes(a), Self::Bytes(b)) => if offset + bytes.len() <= a.len() {
                    r is Ok && positioned_write(a@, offset, bytes@, b@, true, r)
                } else {
                    b@ == a@ && r == Err(F::outside_error())
                },
                (Self::File(a), Self::File(b)) => if offset + bytes.len() <= a.size {
                    a.size == b.size && a.file.descriptor() == b.file.descriptor() &&
                        a.file.buffered() == b.file.buffered() &&
                        positioned_write(a.file.image(), offset, bytes@, b.file.image(),
                            a.file.buffered(), r) && a.file.range_written(&b.file, offset, bytes@, r)
                } else {
                    *a == *b && r == Err(F::outside_error())
                },
                _ => false,
            },
    ))]
    pub(super) fn write_storage(&mut self, offset: u64, bytes: &[u8]) -> Result<(), F::Error> {
        let end = range_end(offset, bytes.len() as u64, self.size()).ok_or_else(F::outside)?;
        match self {
            Self::Bytes(output) => {
                proof_decl! { let ghost before = output@; }
                output[offset as usize..end as usize].copy_from_slice(bytes);
                proof! {
                    assert(output@ =~= crate::file_bytes::overwrite(before, offset as int, bytes@));
                }
                Ok(())
            }
            Self::File(open) => open.file.write_range(offset, bytes),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).storage_ready(), old(actual)@ is None, match &*old(self) {
            Self::Bytes(bytes) => rewrite::callable(edit, bytes@),
            Self::File(open) => rewrite::callable(edit, open.file.image()) && old(on).ready(loan,open.file.descriptor()),
        },
        ensures final(self).storage_ready(),
            match (&*old(self), &*final(self)) {
                (Self::Bytes(a), Self::Bytes(b)) => rewrite::fixed(edit, final(actual)@, a@, b@, r),
                (Self::File(a), Self::File(b)) => rewrite::file_finished(a,b,edit,final(actual)@,r) &&
                    old(on).completed(final(on),loan,&b.file,if final(actual)@ is None { Some(edit) } else { None }),
                _ => false,
            },
    ))]
    pub(super) fn rewrite_storage<
        C: FnOnce(&[u8]) -> rewrite::Decision<F::Error>,
        R: rewrite::RetireEditor<F, C>,
    >(
        &mut self,
        edit: C,
        on: &mut R,
        loan: &R::Loan,
        #[cfg(verus_keep_ghost)] actual: &mut Ghost<rewrite::Actual<F::Error>>,
    ) -> Result<(), F::Error>
    where
        F::Error: rewrite::FixedSizeError,
    {
        match self {
            Self::Bytes(output) => rewrite::borrowed(
                output,
                edit,
                #[cfg(verus_keep_ghost)]
                actual,
            ),
            Self::File(open) => rewrite::file(
                open,
                edit,
                on,
                loan,
                #[cfg(verus_keep_ghost)]
                actual,
            ),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match &*old(self) {
            Self::Bytes(bytes) => offset + old(into).len() <= bytes.len(),
            Self::File(open) => offset + old(into).len() <= open.size <= open.file.image().len(),
        },
        ensures final(into).len() == old(into).len(),
            match (&*old(self), &*final(self)) {
                (Self::Bytes(a), Self::Bytes(b)) => a == b && r == Ok(()) &&
                    final(into)@ == a@.subrange(offset as int, offset + old(into).len()),
                (Self::File(a), Self::File(b)) => a.size == b.size &&
                    a.file.exact_read(&b.file, offset, final(into)@, r),
                _ => false,
            },
    ))]
    pub(super) fn read_exact(&mut self, offset: u64, into: &mut [u8]) -> Result<(), F::Error> {
        match self {
            Self::Bytes(bytes) => {
                let first = offset as usize;
                into.copy_from_slice(&bytes[first..first + into.len()]);
                Ok(())
            }
            Self::File(open) => open.file.read_into(offset, into),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match &*old(self) {
            Self::Bytes(_) => F::memory_allocator_ready(old(allocator)),
            Self::File(open) => open.size <= open.file.image().len() && open.file.ready(),
        },
        ensures match (&*old(self), &*final(self)) {
            (Self::Bytes(a), Self::Bytes(b)) => a == b &&
                if offset + count <= a.len() {
                    exists|reservation: Result<Vec<u8>, F::Error>|
                        #[trigger] F::memory_allocated(old(allocator), final(allocator), count, reservation) &&
                        match reservation {
                            Ok(_) => r matches Ok(bytes) && bytes@ == a@.subrange(offset as int, offset + count),
                            Err(e) => r == Err(e),
                        }
                } else {
                    *final(allocator) == *old(allocator) && r == Err(F::outside_error())
                },
            (Self::File(a), Self::File(b)) => a.size == b.size &&
                *final(allocator) == *old(allocator) &&
                if offset + count <= a.size {
                    a.file.range_read(&b.file, offset, count, r)
                } else {
                    b.file == a.file && r == Err(F::outside_error())
                },
            _ => false,
        },
    ))]
    pub(super) fn read_range(
        &mut self,
        allocator: &mut F::Allocator,
        offset: u64,
        count: u64,
    ) -> Result<Vec<u8>, F::Error> {
        let end = range_end(offset, count, self.size()).ok_or_else(F::outside)?;
        match self {
            Self::Bytes(bytes) => {
                let selected = &bytes[offset as usize..end as usize];
                let reserved = F::reserve(allocator, selected.len());
                proof! {
                    assert(selected.len() == count);
                    assert(F::memory_allocated(old(allocator), &*allocator, count, reserved));
                }
                let mut owned = reserved?;
                owned.extend_from_slice(selected);
                proof! {
                    assert(owned@ == selected@);
                    assert(exists|reservation: Result<Vec<u8>, F::Error>|
                        #[trigger] F::memory_allocated(old(allocator), &*allocator, count, reservation) &&
                        reservation is Ok);
                }
                Ok(owned)
            }
            Self::File(open) => open.file.read_owned(offset, count),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match &*old(self) {
            Self::Bytes(_) => true,
            Self::File(open) => open.size <= open.file.image().len(),
        },
        ensures match (&*old(self), &*final(self)) {
            (Self::Bytes(a), Self::Bytes(b)) => a == b &&
                r == Ok(N <= a.len() && a@.take(N as int) == magic@),
            (Self::File(a), Self::File(b)) => a.size == b.size &&
                if N <= a.size {
                    exists|prefix: Seq<u8>, status: Result<(), F::Error>|
                        prefix.len() == N && #[trigger] a.file.exact_read(&b.file, 0, prefix, status) &&
                        match status { Ok(()) => r == Ok(prefix == magic@), Err(e) => r == Err(e) }
                } else {
                    a.file == b.file && r == Ok(false)
                },
            _ => false,
        },
    ))]
    pub(super) fn starts_with<const N: usize>(
        &mut self,
        magic: &[u8; N],
    ) -> Result<bool, F::Error> {
        if self.size() < N as u64 {
            return Ok(false);
        }
        let mut prefix = [0; N];
        self.read_exact(0, &mut prefix)?;
        proof! {
            if let Self::Bytes(bytes) = self {
                assert(bytes@.take(N as int) =~= bytes@.subrange(0, N as int));
            }
        }
        Ok(crate::bytes::equal(&prefix, magic))
    }
}
