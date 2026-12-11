//! Lift the public bounded reads through the admitted descriptor and pinned pread.

use crate::elf_exact_read::pread::{Kernel, Scoped};
use crate::elf_exact_read::{self as exact, Allocator, Reader as _};
use crate::file_bytes::{range_end, within};
use vstd::prelude::*;

macro_rules! native {
    ($file:literal) => {
        include!(concat!(env!("NATIVE_ARTIFACT_READ"), "/", $file, ".rs"))
    };
}

verus! {

include!{concat!(env!("NATIVE_ARTIFACT_READ"), "/constant.rs")}

pub(crate) enum Error {
    Outside,
    Transfer(exact::Error),
}

fn outside() -> (error: Error)
    ensures error == Error::Outside,
{ Error::Outside }

fn transfer(error: exact::Error) -> (out: Error)
    ensures out == Error::Transfer(error),
{ Error::Transfer(error) }

pub(crate) struct FileArtifact<K: Kernel> { pub(crate) file: Scoped<K>, pub(crate) size: u64 }

pub(crate) enum Artifact<'a, K: Kernel> { Bytes(&'a [u8]), File(FileArtifact<K>) }

impl<K: Kernel> Artifact<'_, K> {
    pub(crate) open spec fn image(&self) -> Seq<u8> {
        match self {
            Self::Bytes(bytes) => bytes@,
            Self::File(open) => open.file.image().take(open.size as int),
        }
    }

    pub(crate) open spec fn admissible(&self) -> bool {
        match self {
            Self::Bytes(_) => true,
            Self::File(open) => open.size <= open.file.image().len() &&
                open.file.permitted_calls().contains(open.file.calls()),
        }
    }

    spec fn exact_progress(&self, after: &Self, at: u64, n: u64, r: Result<(), Error>) -> bool {
        match (*self, *after) {
            (Self::Bytes(before), Self::Bytes(after)) => before == after,
            (Self::File(before), Self::File(after)) => {
                &&& before.size == after.size
                &&& before.file.descriptor() == after.file.descriptor()
                &&& before.file.image() == after.file.image()
                &&& before.file.permitted_calls() == after.file.permitted_calls()
                &&& before.file.calls().is_prefix_of(after.file.calls())
                &&& exact::ended(at as int, at+n, before.file.calls().len(), after.file.calls(),
                    match r { Err(Error::Transfer(error)) => Err(error), _ => Ok(()) })
            },
            _ => false,
        }
    }

    fn size(&self) -> (size: u64)
        requires self.admissible(),
        ensures size == self.image().len(),
    { native!("size") }

    pub(crate) fn read<A: Allocator>(&mut self, allocator: &mut A, offset: u64, count: u64)
        -> (r: Result<Vec<u8>, Error>)
        requires old(self).admissible(),
            old(allocator).permitted_reservations().contains(old(allocator).reservations()),
        ensures
            final(self).admissible(), final(self).image() == old(self).image(),
            final(allocator).permitted_reservations() == old(allocator).permitted_reservations(),
            final(allocator).permitted_reservations().contains(final(allocator).reservations()),
            if offset + count > old(self).image().len() {
                r == Err(Error::Outside) && *final(self) == *old(self) &&
                    final(allocator).reservations() == old(allocator).reservations()
            } else {
                let exact_result = match r {
                    Ok(bytes) => Ok(bytes),
                    Err(Error::Transfer(error)) => Err(error),
                    Err(Error::Outside) => arbitrary(),
                };
                &&& r != Err(Error::Outside)
                &&& r matches Ok(bytes) ==> bytes@ == old(self).image().subrange(offset as int, offset+count)
                &&& match (*old(self), *final(self)) {
                    (Self::Bytes(before), Self::Bytes(after)) => {
                        let reservations = final(allocator).reservations();
                        let event = reservations.last();
                        &&& before == after
                        &&& reservations == old(allocator).reservations().push(event)
                        &&& event.0 == count
                        &&& if r is Ok { event.1 is Some }
                            else { r == Err(Error::Transfer(exact::Error::Allocation)) && event.1 is None }
                    },
                    (Self::File(before), Self::File(after)) => {
                        &&& before.size == after.size
                        &&& exact::exact_effect((before.file,*old(allocator)),(after.file,*final(allocator)),
                                (offset,count),exact_result)
                    },
                    _ => false,
                }
            },
    { native!("read") }

    fn read_exact_at(&mut self, offset: u64, into: &mut [u8]) -> (r: Result<(), Error>)
        requires old(self).admissible(),
        ensures
            final(self).admissible(), final(self).image() == old(self).image(),
            final(into).len() == old(into).len(),
            if offset + old(into).len() > old(self).image().len() {
                r == Err(Error::Outside) && *final(self) == *old(self) && final(into)@ == old(into)@
            } else {
                &&& old(self).exact_progress(final(self),offset,old(into).len() as u64,r)
                &&& r is Ok ==> final(into)@ == old(self).image().subrange(offset as int, offset+old(into).len())
                &&& r matches Err(e) ==> *old(self) is File &&
                    (e == Error::Transfer(exact::Error::UnexpectedEof) ||
                        e matches Error::Transfer(exact::Error::Os(_)))
            },
    { native!("exact") }
}

spec fn magic() -> Seq<u8> { seq![0x7fu8, b'E', b'L', b'F'] }

fn is_elf<K: Kernel>(output: &mut Artifact<'_, K>) -> (r: Result<bool, Error>)
    requires old(output).admissible(),
    ensures
        final(output).admissible(), final(output).image() == old(output).image(),
        if old(output).image().len() < 4 {
            r == Ok(false) && *final(output) == *old(output)
        } else {
            &&& old(output).exact_progress(final(output),0,4,match r { Ok(_) => Ok(()), Err(e) => Err(e) })
            &&& r matches Ok(answer) ==> answer == (old(output).image().take(4) == magic())
            &&& r matches Err(e) ==> *old(output) is File &&
                (e == Error::Transfer(exact::Error::UnexpectedEof) ||
                    e matches Error::Transfer(exact::Error::Os(_)))
        },
{
    assert(ELFMAG@ =~= magic());
    native!("magic")
}

}
