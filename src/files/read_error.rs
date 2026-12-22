#[cfg(verus_keep_ghost)]
use crate::response_diagnostic::{Details, carries};

impl ReadError {
    /// The original error when an operation failed.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(original), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.original(),))]
    pub fn io_error(&self) -> Option<&io::Error> {
        match self {
            Self::Io(_, e) => Some(e),
            _ => None,
        }
    }

    /// Error category for an I/O reporting boundary.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.classification(),))]
    pub fn kind(&self) -> io::ErrorKind {
        match self {
            Self::Io(_, e) => e.kind(),
            Self::PathNotRegular | Self::OpenedNotRegular => io::ErrorKind::Other,
            Self::TooLarge { .. } => io::ErrorKind::FileTooLarge,
            Self::LengthMismatch { .. } => io::ErrorKind::InvalidData,
        }
    }

    /// Return the original I/O error, or carry the structural failure as the payload.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match self {
            Self::Io(_,e) => r==e,
            _ => carries(r,self.classification(),Details::Read(self)),
        },
    ))]
    pub fn into_io_error(self) -> io::Error {
        match self {
            Self::Io(_, e) => e,
            reason => wrap_read(reason.kind(), reason),
        }
    }
}

// The standard constructor accepts a boxed trait object. Its typed
// operands are checked in the compiled library.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures carries(r,kind,Details::Read(reason)),
))]
fn wrap_read(kind: io::ErrorKind, reason: ReadError) -> io::Error {
    io::Error::new(kind, reason)
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl std::fmt::Display for ReadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(_, e) => e.fmt(f),
            Self::PathNotRegular => f.write_str("input path is not a regular file"),
            Self::OpenedNotRegular => f.write_str("opened input is not a regular file"),
            Self::TooLarge { .. } => f.write_str("input exceeds the inspection size limit"),
            Self::LengthMismatch { .. } => f.write_str("input length differs from its contents"),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl std::error::Error for ReadError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.io_error().map(|e| e as _)
    }
}
