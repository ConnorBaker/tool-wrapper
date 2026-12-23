//! Establish the file and byte length available to a positioned artifact edit.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::native_artifact::Error;
#[cfg(not(verus_keep_ghost))]
use {
    super::positioned_file::appends,
    std::{
        fs::File as H,
        io::{Error, ErrorKind},
    },
};

#[cfg(not(verus_keep_ghost))]
fn metadata(file: &H) -> Result<(bool, u64), Error> {
    let entry = crate::file_identity::status(crate::file_identity::StatusSource::Descriptor(file))?;
    Ok((entry.regular, entry.version.len()))
}

#[cfg(not(verus_keep_ghost))]
fn not_regular() -> Error {
    Error::new(ErrorKind::InvalidInput, "artifact requires a regular file")
}
#[cfg(not(verus_keep_ghost))]
fn append() -> Error {
    Error::new(
        ErrorKind::InvalidInput,
        "positioned artifact edits require append mode to be disabled",
    )
}
#[cfg(not(verus_keep_ghost))]
fn changed_length() -> Error {
    Error::other("the artifact length changed before editing")
}

verus! {
    fn not_regular() -> (e:Error) ensures e == Error::NotRegular { Error::NotRegular }
    fn append() -> (e:Error) ensures e == Error::Append { Error::Append }
    fn changed_length() -> (e:Error) ensures e == Error::ChangedLength { Error::ChangedLength }

    pub(super) trait Inspection<H> {
        type Key;
        spec fn key(file:&H) -> Self::Key;
        spec fn preserved(before:&Self,after:&Self) -> bool;
        proof fn preserve(before:&Self,middle:&Self,after:&Self)
            requires Self::preserved(before,middle), Self::preserved(middle,after),
            ensures Self::preserved(before,after);
        spec fn events(&self) -> Seq<Observation<Self::Key>>;
        fn metadata(&mut self, file:&H) -> (r:Result<(bool,u64),Error>)
            ensures Self::preserved(old(self),final(self)),
                final(self).events() == old(self).events().push(Observation::Metadata(Self::key(file),r));
        fn appends(&mut self, file:&H) -> (r:Result<bool,Error>)
            ensures Self::preserved(old(self),final(self)),
                final(self).events() == old(self).events().push(Observation::Appends(Self::key(file),r));
    }

    pub(super) enum Observation<H> {
        Metadata(H,Result<(bool,u64),Error>),
        Appends(H,Result<bool,Error>),
        Unrelated,
    }

    pub(super) open spec fn admitted<H>(
        log: Seq<Observation<H>>, file: H, expected: Option<u64>, result: Result<u64,Error>,
    ) -> bool {
        &&& log.len() > 0
        &&& match log[0] {
            Observation::Metadata(handle, stat) if handle == file => match stat {
                Err(e) => log.len() == 1 && result == Err(e),
                Ok((false,_)) => log.len() == 1 && result == Err(Error::NotRegular),
                Ok((true,size)) => log.len() == 2 && match log[1] {
                    Observation::Appends(handle, flags) if handle == file => match flags {
                        Err(e) => result == Err(e),
                        Ok(true) => result == Err(Error::Append),
                        Ok(false) => if expected.is_none() || expected == Some(size) {
                            result == Ok(size)
                        } else {
                            result == Err(Error::ChangedLength)
                        },
                    },
                    _ => false,
                },
            },
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match observed {
        Err(error) => Err(error),
        Ok(true) => Err(Error::Append),
        Ok(false) => Ok(()),
    },
))]
pub(super) fn require_positioned(observed: Result<bool, Error>) -> Result<(), Error> {
    if observed? { Err(append()) } else { Ok(()) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures I::preserved(old(io),final(io)), final(io).events().len() > old(io).events().len(),
        admitted(final(io).events().skip(old(io).events().len() as int), I::key(file), expected, r),
))]
pub(super) fn admit<#[cfg(verus_keep_ghost)] H, #[cfg(verus_keep_ghost)] I: Inspection<H>>(
    #[cfg(verus_keep_ghost)] io: &mut I,
    file: &H,
    expected: Option<u64>,
) -> Result<u64, Error> {
    proof_decl! { let ghost start = *io; }
    #[cfg(verus_keep_ghost)]
    let (regular, size) = io.metadata(file)?;
    #[cfg(not(verus_keep_ghost))]
    let (regular, size) = metadata(file)?;
    if !regular {
        return Err(not_regular());
    }
    proof_decl! { let ghost middle = *io; }
    #[cfg(verus_keep_ghost)]
    let flags = io.appends(file);
    #[cfg(not(verus_keep_ghost))]
    let flags = appends(file);
    proof! { I::preserve(&start,&middle,io); }
    require_positioned(flags)?;
    if matches!(expected, Some(expected) if expected != size) {
        return Err(changed_length());
    }
    Ok(size)
}
