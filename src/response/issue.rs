//! The operation that failed is independent of the error code returned by a hook.

use super::load::{FileError, LoadError};
use super::replay::Failure;
use crate::read_budget::ReadError;
#[cfg(verus_keep_ghost)]
use crate::response_diagnostic::{Details, carries};
use crate::staged::{StageError, StoreError};
use std::io;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What stopped argument grouping, traversal or validation.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub enum GrammarError {
    /// The syntax rejected the group.
    Group(io::Error),
    /// The syntax rejected an include field.
    Field(io::Error),
    /// The syntax rejected the complete replacement word.
    Replacement(io::Error),
    /// The proposed group was empty or extended past the input.
    InvalidGroup,
    /// The replacement contained an embedded NUL.
    Nul,
    /// Reading another file would exceed the nesting limit.
    Depth,
    /// The field did not advance within its input.
    InvalidSpan,
    /// The newly staged file's path could not be encoded.
    InvalidPath,
    /// A changed frame needed an earlier include that could not be relocated.
    InvalidRebase,
}

// Each fallible operation determines the public variant by its error type.
macro_rules! report {
    ($issue:ty, $variant:ident) => {
        verus! {
            impl vstd::std_specs::convert::FromSpecImpl<$issue> for Failure {
                open spec fn obeys_from_spec() -> bool { true }
                open spec fn from_spec(e:$issue) -> Self { Self::Error(Cause::$variant(e)) }
            }
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl From<$issue> for Failure {
            fn from(e: $issue) -> Self {
                Self::Error(Cause::$variant(e))
            }
        }
    };
}
report!(FileError<LoadError>, Load);
report!(FileError<StageError>, Stage);
report!(Contextual, Grammar);

/// An optional source filename in Unix bytes and the grammar issue.
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub type Contextual = (Option<Vec<u8>>, GrammarError);

/// The operation and cause of a failed walk.
///
/// The same path and OS error can originate from different operations.
/// Match this value before projecting it to a consumer's diagnostic.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub enum Cause {
    /// The editor returned an error.
    Callback(io::Error),
    /// An included file could not be loaded.
    Load(FileError<LoadError>),
    /// A changed file could not be encoded or stored.
    Stage(FileError<StageError>),
    /// The syntax or a structural check rejected the input.
    Grammar(Contextual),
}

pub(super) enum Reason<'a> {
    Read(&'a ReadError),
    Io(&'a io::Error),
    Message(&'static str),
    Limit(&'static str),
    Index(usize),
}

pub(super) const INDEX_PREFIX: &str = "cannot represent the rewritten argument at index ";
pub(super) const PATH_PREFIX: &str = "response file ";
pub(super) const PATH_SUFFIX: &str = ": ";

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.1 == error, match source {
        Some(path) => r.0 matches Some(bytes) && bytes@ == path@,
        None => r.0 is None,
    },
))]
pub(super) fn contextual(source: Option<&[u8]>, error: GrammarError) -> Contextual {
    let path = source.map(super::load::path_bytes);
    (path, error)
}

verus! {
impl Cause {
    pub open spec fn original(&self) -> Option<&io::Error> {
        match self {
            Self::Callback(e)
            | Self::Load(FileError { source: LoadError::Resolve(e)
                | LoadError::Decode(e) | LoadError::Prepare(e), .. })
            | Self::Stage(FileError { source: StageError::Store(StoreError { source:e, .. }), .. })
            | Self::Grammar((_, GrammarError::Group(e) | GrammarError::Field(e)
                | GrammarError::Replacement(e))) => Some(e),
            Self::Load(FileError {source: LoadError::Read(read),..}) => read.original(),
            _ => None,
        }
    }

    pub(super) open spec fn filename(&self) -> Option<Seq<u8>> {
        match *self {
            Self::Load(file) => Some(file.path@),
            Self::Stage(file) => Some(file.path@),
            Self::Grammar((Some(path),_)) => Some(path@),
            _ => None,
        }
    }
}
}

impl Cause {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(reported_reason), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.reported_reason(),))]
    pub(super) fn reason(&self) -> Reason<'_> {
        match self {
            Self::Load(FileError {
                source: LoadError::Read(read),
                ..
            }) => Reason::Read(read),
            Self::Stage(FileError {
                source: StageError::Word(i),
                ..
            }) => Reason::Index(*i),
            Self::Grammar((_, GrammarError::Nul)) => {
                Reason::Message("replacement argument contains a NUL byte")
            }
            Self::Grammar((_, GrammarError::Depth)) => {
                Reason::Limit("options files are nested too deeply")
            }
            Self::Grammar((_, GrammarError::InvalidGroup)) => {
                Reason::Limit("invalid response-file argument group")
            }
            Self::Grammar((_, GrammarError::InvalidSpan)) => {
                Reason::Message("invalid response-file field span")
            }
            Self::Grammar((_, GrammarError::InvalidPath | GrammarError::InvalidRebase)) => {
                Reason::Message("cannot preserve the path of a response file")
            }
            Self::Callback(e)
            | Self::Load(FileError {
                source: LoadError::Resolve(e) | LoadError::Decode(e) | LoadError::Prepare(e),
                ..
            })
            | Self::Stage(FileError {
                source: StageError::Store(StoreError { source: e, .. }),
                ..
            })
            | Self::Grammar((
                _,
                GrammarError::Group(e) | GrammarError::Field(e) | GrammarError::Replacement(e),
            )) => Reason::Io(e),
        }
    }

    /// The original error, if the failing operation supplied one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.original(),))]
    pub fn io_error(&self) -> Option<&io::Error> {
        match self.reason() {
            Reason::Read(read) => read.io_error(),
            Reason::Io(error) => Some(error),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures self.filename() == match r { Some(path) => Some(path@), None => None },
    ))]
    pub(super) fn path_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Load(file) => Some(file.path.as_slice()),
            Self::Stage(file) => Some(file.path.as_slice()),
            Self::Grammar((Some(path), _)) => Some(path.as_slice()),
            _ => None,
        }
    }

    /// Error category for consumers reporting an I/O diagnostic.
    #[cfg_attr(verus_keep_ghost, verus_spec(k => ensures k == self.classification(),))]
    pub fn kind(&self) -> io::ErrorKind {
        match self.reason() {
            Reason::Read(read) => read.kind(),
            Reason::Io(error) => error.kind(),
            Reason::Limit(_) => io::ErrorKind::Other,
            _ => io::ErrorKind::InvalidData,
        }
    }

    /// Carry the typed failure as the payload at an I/O reporting boundary.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures carries(r,self.classification(),Details::Response(self)),
    ))]
    pub fn into_io_error(self) -> io::Error {
        wrap_response(self.kind(), self)
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures carries(r,kind,Details::Response(cause)),
))]
fn wrap_response(kind: io::ErrorKind, cause: Cause) -> io::Error {
    io::Error::new(kind, cause)
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
mod diagnostic {
    use super::Cause;
    use super::{INDEX_PREFIX, PATH_PREFIX, PATH_SUFFIX, Reason};
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    use std::{fmt, path::Path};

    impl Cause {
        /// The original or resolved response filename, when this failure names one.
        pub fn path(&self) -> Option<&Path> {
            self.path_bytes()
                .map(|bytes| Path::new(OsStr::from_bytes(bytes)))
        }
    }

    impl std::error::Error for Cause {
        fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
            self.io_error().map(|e| e as _)
        }
    }

    impl fmt::Display for Cause {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            if let Some(path) = self.path() {
                write!(f, "{PATH_PREFIX}{path:?}{PATH_SUFFIX}")?;
            }
            match self.reason() {
                Reason::Message(text) | Reason::Limit(text) => f.write_str(text),
                Reason::Index(i) => write!(f, "{INDEX_PREFIX}{i}"),
                Reason::Read(read) => read.fmt(f),
                Reason::Io(e) => e.fmt(f),
            }
        }
    }
}
