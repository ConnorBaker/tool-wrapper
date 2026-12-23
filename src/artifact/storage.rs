//! A recorded length and positioned operations on its descriptor.

use crate::file_bytes::range_end;
#[cfg(verus_keep_ghost)]
use crate::{
    elf_exact_read::Allocator,
    file_bytes::positioned_write,
    native_artifact::{Artifact, Error, Kernel, check_mode, outside, read_at, read_owned},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use {
    super::{Artifact, check_mode, outside, positioned_file::read_at, read_owned},
    std::{io::Error, os::unix::fs::FileExt},
};

/// A file and the length observed on its descriptor.
pub struct Storage<F> {
    pub(crate) file: F,
    pub(crate) size: u64,
}

#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F> Storage<F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires forall|arg:&mut Self| *arg == (Self {file,size})
            ==> #[trigger] edit.requires((arg,)),
        ensures exists|arg:&mut Self| *arg == (Self {file,size})
            && #[trigger] edit.ensures((arg,),r),
    ))]
    pub(super) fn edit_file<R, C: FnOnce(&mut Self) -> R>(file: F, size: u64, edit: C) -> R {
        crate::invoke::one(edit, &mut Self { file, size })
    }
}

impl<F> Storage<F> {
    /// Return the length recorded at admission or the most recent successful resize.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(len => ensures len == self.extent(),))]
    pub const fn size(&self) -> u64 {
        self.size
    }
}

verus! {
    impl<F> Storage<F> {
        pub open(crate) spec fn extent(&self) -> nat { self.size as nat }
    }

    impl<K:Kernel,A:Allocator> Artifact<K,A> {
        pub(crate) open spec fn image(&self) -> Seq<u8> { self.file.image() }
        pub(crate) open spec fn descriptor(&self) -> (u32,int,int,bool) { self.file.descriptor() }
        pub(crate) open spec fn buffered(&self) -> bool { self.file.buffered() }

        pub open(crate) spec fn ready(&self) -> bool {
            self.file.ready() && self.size == self.image().len()
        }

        pub open(crate) spec fn written(&self, end:&Self, offset:u64, bytes:Seq<u8>, r:Result<(),Error>) -> bool {
            &&& end.ready() && end.image().len() == self.image().len()
            &&& end.descriptor() == self.descriptor() && end.buffered() == self.buffered()
            &&& if offset + bytes.len() > self.image().len() {
                r == Err(Error::Outside) && *end == *self
            } else {
                &&& positioned_write(self.image(),offset,bytes,end.image(),self.buffered(),r)
                &&& self.file.range_written(&end.file,offset,bytes,r)
            }
        }

        pub open(crate) spec fn readable(&self) -> bool {
            self.size <= self.image().len() && self.file.ready()
        }

        pub open(crate) spec fn read_result(&self, end:&Self, offset:u64, count:u64, r:Result<Vec<u8>,Error>) -> bool {
            &&& self.ready() ==> end.ready()
            &&& end.image() == self.image() && end.descriptor() == self.descriptor()
            &&& end.buffered() == self.buffered()
            &&& if offset + count > self.extent() {
                r == Err(Error::Outside) && *end == *self
            } else {
                &&& r != Err(Error::Outside)
                &&& r matches Ok(bytes) ==> bytes@ == self.image().subrange(offset as int,offset+count)
                &&& self.size == end.size && self.file.range_read(&end.file,offset,count,r)
            }
        }
    }
}

impl<#[cfg(verus_keep_ghost)] K: Kernel, #[cfg(verus_keep_ghost)] A: Allocator> artifact!() {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures old(self).size == final(self).size,
            old(self).file.mode_checked(&final(self).file, r), old(self).image() == final(self).image(),
            old(self).ready() == final(self).ready(), old(self).descriptor() == final(self).descriptor(),
            old(self).buffered() == final(self).buffered(), old(self).file.retained(&final(self).file),
    ))]
    pub(crate) fn check_edit_mode(&mut self) -> Result<(), Error> {
        check_mode(artifact!(borrow self.file))
    }

    /// Write a byte range without moving an open file's seek position.
    ///
    /// # Errors
    ///
    /// An out-of-bounds range is rejected before writing. A file write error
    /// can leave some bytes applied.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
        ensures old(self).written(final(self),offset,bytes@,r),
    ))]
    pub fn write(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error> {
        range_end(offset, bytes.len() as u64, self.size()).ok_or_else(outside)?;
        let gate = self.check_edit_mode();
        proof_decl! { let ghost checked = self.file.kernel; }
        proof! {
            if gate is Err {
                use crate::file_bytes::overwrite;
                use crate::native_artifact::{mode_progress,write_attempt};
                reveal(write_attempt);
                broadcast use mode_progress;
                assert(bytes@.take(0) =~= Seq::<u8>::empty());
                assert(self.image() =~= overwrite(old(self).image(),offset as int,bytes@.take(0)));
                assert(old(self).written(self,offset,bytes@,gate));
            }
        }
        gate?;
        let result = self.file.write_all_at(bytes, offset);
        proof! {
            use crate::native_artifact::{write_progress,write_attempt};
            reveal(write_attempt);
            broadcast use write_progress;
            checked.live();
            self.file.kernel.live();
            assert(write_attempt(old(self).file.kernel,self.file.kernel,offset,bytes@,result));
            assert(old(self).written(self,offset,bytes@,result));
        }
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires offset + old(into).len() <= old(self).size <= old(self).image().len(),
        ensures final(into).len() == old(into).len(), old(self).size == final(self).size,
            old(self).file.exact_read(&final(self).file, offset, final(into)@, r),
    ))]
    pub(super) fn read_exact(&mut self, offset: u64, into: &mut [u8]) -> Result<(), Error> {
        read_at(artifact!(borrow self.file), offset, into)
    }

    /// Read a byte range without moving the file's seek position.
    ///
    /// # Errors
    /// Rejects an invalid range before allocation and propagates reservation and read errors.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).readable(),
        ensures old(self).read_result(final(self),offset,count,r),
    ))]
    pub fn read(&mut self, offset: u64, count: u64) -> Result<Vec<u8>, Error> {
        range_end(offset, count, self.size()).ok_or_else(outside)?;
        read_owned(artifact!(borrow self.file), offset, count)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).size <= old(self).image().len(),
        ensures old(self).size == final(self).size,
            if N <= old(self).size {
                exists|prefix: Seq<u8>, status: Result<(), Error>|
                    prefix.len() == N && #[trigger] old(self).file.exact_read(&final(self).file, 0, prefix, status) &&
                    match status { Ok(()) => r == Ok(prefix == magic@), Err(e) => r == Err(e) }
            } else { *old(self) == *final(self) && r == Ok(false) },
    ))]
    pub(super) fn starts_with<const N: usize>(&mut self, magic: &[u8; N]) -> Result<bool, Error> {
        if self.size() < N as u64 {
            return Ok(false);
        }
        let mut prefix = [0; N];
        self.read_exact(0, &mut prefix)?;
        Ok(crate::bytes::equal(&prefix, magic))
    }
}
