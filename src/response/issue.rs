//! The operation that failed is independent of the error code returned by a hook.

use super::load::{FileError, LoadError};
use super::replay::Failure;
use crate::read_budget::ReadError;
use crate::staged::{StageError, StoreError};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What stopped argument grouping, traversal or validation.
#[derive(Debug)]
pub enum GrammarError<E> {
    /// The syntax rejected the group.
    Group(E),
    /// The syntax rejected an include field.
    Field(E),
    /// The syntax rejected the complete replacement word.
    Replacement(E),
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
            impl<C,L,I,W> vstd::std_specs::convert::FromSpecImpl<$issue> for Failure<Cause<C,L,I,W>> {
                open spec fn obeys_from_spec() -> bool { true }
                open spec fn from_spec(e:$issue) -> Self { Self::Error(Cause::$variant(e)) }
            }
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl<C,L,I,W> From<$issue> for Failure<Cause<C,L,I,W>> {
            fn from(e:$issue) -> Self { Self::Error(Cause::$variant(e)) }
        }
    };
}
report!(FileError<LoadError<L>>, Load);
report!(FileError<StageError<W>>, Stage);
report!(Contextual<I>, Grammar);

/// An optional source filename in Unix bytes and the grammar issue.
pub type Contextual<I> = (Option<Vec<u8>>, GrammarError<I>);

/// A failure from a response-file visit or rewrite.
#[derive(Debug)]
pub enum Cause<C, L, I, W> {
    /// The editor returned an error.
    Callback(C),
    /// An included file could not be loaded.
    Load(FileError<LoadError<L>>),
    /// A changed file could not be encoded or stored.
    Stage(FileError<StageError<W>>),
    /// The syntax or a structural check rejected the input.
    Grammar(Contextual<I>),
}

pub(super) enum Reason<'a, E> {
    Read(&'a ReadError<E>),
    Io(&'a E),
    Message(&'static str),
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
pub(super) fn contextual<E>(source: Option<&[u8]>, error: GrammarError<E>) -> Contextual<E> {
    let path = source.map(super::load::path_bytes);
    (path, error)
}

verus! {
impl<E> Cause<E,E,E,E> {
    pub open spec fn original(&self) -> Option<&E> {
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

impl<E> Cause<E, E, E, E> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (self matches Self::Grammar((_, GrammarError::Depth | GrammarError::InvalidGroup))),
    ))]
    pub(super) fn is_structural_limit(&self) -> bool {
        matches!(
            self,
            Self::Grammar((_, GrammarError::Depth | GrammarError::InvalidGroup))
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(reported_reason), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.reported_reason(),))]
    pub(super) fn reason(&self) -> Reason<'_, E> {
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
                Reason::Message("options files are nested too deeply")
            }
            Self::Grammar((_, GrammarError::InvalidGroup)) => {
                Reason::Message("invalid response-file argument group")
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
    pub fn io_error(&self) -> Option<&E> {
        match self {
            Self::Callback(e) => Some(e),
            Self::Load(file) => match &file.source {
                LoadError::Resolve(e) | LoadError::Decode(e) | LoadError::Prepare(e) => Some(e),
                LoadError::Read(read) => read.io_error(),
            },
            Self::Stage(file) => match &file.source {
                StageError::Store(StoreError { source: e, .. }) => Some(e),
                StageError::Word(_) => None,
            },
            Self::Grammar((
                _,
                GrammarError::Group(e) | GrammarError::Field(e) | GrammarError::Replacement(e),
            )) => Some(e),
            Self::Grammar(_) => None,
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
}

#[cfg(not(verus_keep_ghost))]
mod diagnostic {
    use super::{INDEX_PREFIX, PATH_PREFIX, PATH_SUFFIX, Reason};
    use crate::files::quoted_path;
    use crate::response::Error;
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    use std::{fmt, io, path::Path};

    impl Error {
        /// The original or resolved response filename, when this failure names one.
        pub fn path(&self) -> Option<&Path> {
            self.path_bytes()
                .map(|bytes| Path::new(OsStr::from_bytes(bytes)))
        }

        /// Carry the typed failure as the payload at an I/O reporting boundary.
        pub fn into_io_error(self) -> io::Error {
            io::Error::new(self.kind(), self)
        }

        /// Error category for consumers reporting an I/O diagnostic.
        pub fn kind(&self) -> io::ErrorKind {
            match self.reason() {
                Reason::Read(read) => read.kind(),
                Reason::Io(error) => error.kind(),
                Reason::Message(_) if self.is_structural_limit() => io::ErrorKind::Other,
                _ => io::ErrorKind::InvalidData,
            }
        }
    }

    impl std::error::Error for Error {
        fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
            self.io_error().map(|e| e as _)
        }
    }

    impl fmt::Display for Error {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            if let Some(path) = self.path() {
                write!(f, "{PATH_PREFIX}{}{PATH_SUFFIX}", quoted_path(path))?;
            }
            match self.reason() {
                Reason::Message(text) => f.write_str(text),
                Reason::Index(i) => write!(f, "{INDEX_PREFIX}{i}"),
                Reason::Read(read) => read.fmt(f),
                Reason::Io(e) => e.fmt(f),
            }
        }
    }
}
