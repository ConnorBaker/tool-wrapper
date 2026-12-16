//! Share byte-range selection and effect sequencing across artifact backings.

use super::rewrite::{self, Backing};
#[cfg(verus_keep_ghost)]
use crate::file_bytes::positioned_write;
use crate::file_bytes::{range_end, write_at};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes in a fixed-size memory buffer or an open, seekable file.
pub enum Storage<B, F> {
    /// A borrowed buffer whose length is fixed for the duration of an edit.
    Bytes(B),
    /// A file and the length observed on its descriptor.
    File(FileStorage<F>),
}

/// A file and the length observed on its descriptor.
pub struct FileStorage<F> {
    pub(crate) file: F,
    pub(crate) size: u64,
}

impl<F> Storage<&mut [u8], F> {
    /// Return the buffer length or the recorded file length in bytes. File
    /// construction records the descriptor's size and a successful resize updates it.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(len =>
        ensures len as nat == match self {
            Self::Bytes(bytes) => bytes@.len(), Self::File(open) => open.stored_size(),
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
        pub closed spec fn stored_size(&self) -> nat { self.size as nat }

        pub(crate) proof fn stored_size_field(&self)
            ensures self.stored_size() == self.size,
        {}
    }

    impl<B, F> Storage<B, F> {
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
    trait Positioned: Backing {
        spec {
            spec fn outside_error() -> Self::Error;
            spec fn mode_checked(&self, end: &Self, r: Result<(), Self::Error>) -> bool;
            spec fn range_written(&self, end: &Self, at: u64, bytes: Seq<u8>,
                r: Result<(), Self::Error>) -> bool;
        }
        fn outside() -> (e: Self::Error) {
            ensures e == Self::outside_error(),
        }
        fn check_mode(&mut self) -> (r: Result<(), Self::Error>) {
            ensures old(self).mode_checked(final(self), r),
                final(self).image() == old(self).image(), final(self).ready() == old(self).ready(),
                final(self).descriptor() == old(self).descriptor(),
                final(self).buffered() == old(self).buffered(),
                final(self).operations() == old(self).operations(),
        }
        fn write_range(&mut self, offset: u64, bytes: &[u8]) -> (r: Result<(), Self::Error>) {
            requires offset + bytes.len() <= old(self).image().len(), offset + bytes.len() <= u64::MAX,
            ensures old(self).range_written(final(self), offset, bytes@, r),
                final(self).ready() == old(self).ready(),
                final(self).descriptor() == old(self).descriptor(),
                final(self).buffered() == old(self).buffered(),
                positioned_write(old(self).image(), offset, bytes@, final(self).image(),
                    old(self).buffered(), r),
        }
    }
}

verus! {
    impl<F: Positioned> Storage<&mut [u8], F> {
        pub(super) open spec fn storage_ready(&self) -> bool {
            match self {
                Self::Bytes(_) => true,
                Self::File(open) => open.file.ready() && open.size == open.file.image().len(),
            }
        }
    }
}

#[allow(private_bounds)]
impl<F: Positioned> Storage<&mut [u8], F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match (&*old(self), &*final(self)) {
            (Self::Bytes(a), Self::Bytes(b)) => *final(self) == *old(self) && a@ == b@ && r == Ok(()),
            (Self::File(a), Self::File(b)) => a.size == b.size &&
                a.file.mode_checked(&b.file, r) && a.file.image() == b.file.image() &&
                a.file.ready() == b.file.ready() && a.file.descriptor() == b.file.descriptor() &&
                a.file.buffered() == b.file.buffered() && a.file.operations() == b.file.operations(),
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
        match self {
            Self::Bytes(output) => {
                if write_at(output, offset, bytes) {
                    Ok(())
                } else {
                    Err(F::outside())
                }
            }
            Self::File(open) => {
                range_end(offset, bytes.len() as u64, open.size).ok_or_else(F::outside)?;
                open.file.write_range(offset, bytes)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).storage_ready(), old(actual)@ is None, match &*old(self) {
            Self::Bytes(bytes) => rewrite::callable(edit, bytes@),
            Self::File(open) => rewrite::callable(edit, open.file.image()),
        },
        ensures final(self).storage_ready(),
            match (&*old(self), &*final(self)) {
                (Self::Bytes(a), Self::Bytes(b)) => rewrite::fixed(edit, final(actual)@, a@, b@, r),
                (Self::File(a), Self::File(b)) => {
                    &&& a.file.descriptor() == b.file.descriptor()
                    &&& a.file.buffered() == b.file.buffered()
                    &&& exists|checked: F, gate: Result<(), F::Error>|
                        #[trigger] a.file.mode_checked(&checked, gate) &&
                        match gate {
                            Err(e) => r == Err(e) && b.file == checked && b.size == a.size &&
                                final(actual)@ is None,
                            Ok(()) => checked.witnessed(&b.file) &&
                                a.file.operations().is_prefix_of(b.file.operations()) &&
                                rewrite::finished(edit, final(actual)@, a.size, b.size,
                                    a.file.image(), b.file.image(), a.file.buffered(),
                                    b.file.operations().skip(a.file.operations().len() as int), r),
                        }
                },
                _ => false,
            },
    ))]
    pub(super) fn rewrite_storage<C: FnOnce(&[u8]) -> rewrite::Decision<F::Error>>(
        &mut self,
        edit: C,
        #[cfg(verus_keep_ghost)] actual: &mut Ghost<rewrite::Actual<F::Error>>,
    ) -> Result<(), F::Error>
    where
        F::Error: rewrite::FixedSizeError,
    {
        let gate = self.check_storage_mode();
        proof! {
            match (&*old(self), &*self) {
                (Self::File(a), Self::File(b)) => {
                    assert(a.file.mode_checked(&b.file, gate));
                    if gate is Err {
                        assert(exists|checked: F, result: Result<(), F::Error>|
                            #[trigger] a.file.mode_checked(&checked, result) && result == gate &&
                            checked == b.file);
                    }
                },
                _ => (),
            }
        }
        gate?;
        match self {
            Self::Bytes(output) => rewrite::borrowed(
                output,
                edit,
                #[cfg(verus_keep_ghost)]
                actual,
            ),
            Self::File(open) => {
                proof_decl! { let ghost checked = open.file; }
                proof! { assert(checked.image().take(open.size as int) =~= checked.image()); }
                let r = rewrite::file(
                    &mut open.file,
                    &mut open.size,
                    edit,
                    #[cfg(verus_keep_ghost)]
                    actual,
                );
                proof! {
                    if let Self::File(before) = &*old(self) {
                        assert(before.file.mode_checked(&checked, gate));
                    }
                }
                r
            }
        }
    }
}

proof_trait! {
    trait PositionedRead {
        spec {
            type State;
            spec fn state(&self) -> Self::State;
            spec fn extent(state: Self::State) -> nat;
            spec fn snapshot_ready(state: Self::State) -> bool;
            spec fn exact_read(before: Self::State, after: Self::State, offset: u64,
                into: Seq<u8>, r: Result<(), Self::Error>) -> bool;
            spec fn outside_error() -> Self::Error;
            spec fn memory_allocator_ready(allocator: &Self::Allocator) -> bool;
            spec fn memory_allocated(before: &Self::Allocator, after: &Self::Allocator, count: usize,
                r: Result<Vec<u8>, Self::Error>) -> bool;
            spec fn range_read(before: Self::State, after: Self::State, offset: u64, count: u64,
                r: Result<Vec<u8>, Self::Error>) -> bool;
        }
        type Error;
        type Allocator;
        fn outside() -> (e: Self::Error) { ensures e == Self::outside_error(), }
        fn reserve(allocator: &mut Self::Allocator, count: usize) -> (r: Result<Vec<u8>, Self::Error>) {
            requires Self::memory_allocator_ready(old(allocator)),
            ensures Self::memory_allocated(old(allocator), final(allocator), count, r),
                r matches Ok(bytes) ==> bytes.len() == 0,
        }
        fn read_owned(&mut self, offset: u64, count: u64) -> (r: Result<Vec<u8>, Self::Error>) {
            requires offset + count <= Self::extent(old(self).state()), offset + count <= u64::MAX,
                Self::snapshot_ready(old(self).state()),
            ensures Self::range_read(old(self).state(), final(self).state(), offset, count, r),
        }
        fn read_into(&mut self, offset: u64, into: &mut [u8]) -> (r: Result<(), Self::Error>) {
            requires offset + old(into).len() <= Self::extent(old(self).state()),
                offset + old(into).len() <= u64::MAX,
            ensures final(into).len() == old(into).len(),
                Self::exact_read(old(self).state(), final(self).state(), offset, final(into)@, r),
        }
    }
}

#[allow(private_bounds)]
impl<F: PositionedRead> Storage<&[u8], &mut F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match &*old(self) {
            Self::Bytes(_) => true,
            Self::File(open) => open.size <= F::extent(open.file.state()),
        },
        ensures final(into).len() == old(into).len(),
            match (&*old(self), &*final(self)) {
                (Self::Bytes(a), Self::Bytes(b)) => a == b &&
                    if offset + old(into).len() <= a.len() {
                        r == Ok(()) && final(into)@ == a@.subrange(offset as int, offset + old(into).len())
                    } else {
                        final(into)@ == old(into)@ && r == Err(F::outside_error())
                    },
                (Self::File(a), Self::File(b)) => a.size == b.size && *final(a.file) == *final(b.file) &&
                    if offset + old(into).len() <= a.size {
                        F::exact_read(a.file.state(), b.file.state(), offset, final(into)@, r)
                    } else {
                        b.file.state() == a.file.state() && final(into)@ == old(into)@ && r == Err(F::outside_error())
                    },
                _ => false,
            },
    ))]
    pub(super) fn read_exact(&mut self, offset: u64, into: &mut [u8]) -> Result<(), F::Error> {
        let count = into.len() as u64;
        match self {
            Self::Bytes(bytes) => {
                let slice =
                    crate::file_bytes::within(bytes, 0, offset, count).ok_or_else(F::outside)?;
                into.copy_from_slice(slice);
                Ok(())
            }
            Self::File(open) => {
                range_end(offset, count, open.size).ok_or_else(F::outside)?;
                open.file.read_into(offset, into)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match &*old(self) {
            Self::Bytes(_) => F::memory_allocator_ready(old(allocator)),
            Self::File(open) => open.size <= F::extent(open.file.state()) && F::snapshot_ready(open.file.state()),
        },
        ensures match (&*old(self), &*final(self)) {
            (Self::Bytes(a), Self::Bytes(b)) => a == b &&
                if offset + count <= a.len() {
                    exists|reservation: Result<Vec<u8>, F::Error>|
                        #[trigger] F::memory_allocated(old(allocator), final(allocator), count as usize, reservation) &&
                        match reservation {
                            Ok(_) => r matches Ok(bytes) && bytes@ == a@.subrange(offset as int, offset + count),
                            Err(e) => r == Err(e),
                        }
                } else {
                    *final(allocator) == *old(allocator) && r == Err(F::outside_error())
                },
            (Self::File(a), Self::File(b)) => a.size == b.size && *final(a.file) == *final(b.file) &&
                *final(allocator) == *old(allocator) &&
                if offset + count <= a.size {
                    F::range_read(a.file.state(), b.file.state(), offset, count, r)
                } else {
                    b.file.state() == a.file.state() && r == Err(F::outside_error())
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
        match self {
            Self::Bytes(bytes) => {
                let selected =
                    crate::file_bytes::within(bytes, 0, offset, count).ok_or_else(F::outside)?;
                let reserved = F::reserve(allocator, selected.len());
                proof! {
                    assert(selected.len() == count);
                    assert(F::memory_allocated(old(allocator), &*allocator, count as usize, reserved));
                }
                let mut owned = reserved?;
                owned.extend_from_slice(selected);
                proof! {
                    assert(owned@ == selected@);
                    assert(exists|reservation: Result<Vec<u8>, F::Error>|
                        #[trigger] F::memory_allocated(old(allocator), &*allocator, count as usize, reservation) &&
                        reservation is Ok);
                }
                Ok(owned)
            }
            Self::File(open) => {
                range_end(offset, count, open.size).ok_or_else(F::outside)?;
                open.file.read_owned(offset, count)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match &*old(self) {
            Self::Bytes(_) => true,
            Self::File(open) => open.size <= F::extent(open.file.state()),
        },
        ensures match (&*old(self), &*final(self)) {
            (Self::Bytes(a), Self::Bytes(b)) => a == b &&
                r == Ok(N <= a.len() && a@.take(N as int) == magic@),
            (Self::File(a), Self::File(b)) => a.size == b.size && *final(a.file) == *final(b.file) &&
                if N <= a.size {
                    exists|prefix: Seq<u8>, status: Result<(), F::Error>|
                        prefix.len() == N && #[trigger] F::exact_read(a.file.state(), b.file.state(), 0, prefix, status) &&
                        match status { Ok(()) => r == Ok(prefix == magic@), Err(e) => r == Err(e) }
                } else {
                    a.file.state() == b.file.state() && r == Ok(false)
                },
            _ => false,
        },
    ))]
    pub(super) fn starts_with<const N: usize>(
        &mut self,
        magic: &[u8; N],
    ) -> Result<bool, F::Error> {
        let size = match self {
            Self::Bytes(bytes) => bytes.len() as u64,
            Self::File(open) => open.size,
        };
        if size < N as u64 {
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
