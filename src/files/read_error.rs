impl<E> ReadError<E> {
    /// The original error when an operation failed.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(original), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.original(),))]
    pub fn io_error(&self) -> Option<&E> {
        match self {
            Self::Io(_, e) => Some(e),
            _ => None,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl ReadError {
    /// Error category for an I/O reporting boundary.
    pub fn kind(&self) -> std::io::ErrorKind {
        match self {
            Self::Io(_, e) => e.kind(),
            Self::PathNotRegular | Self::OpenedNotRegular => std::io::ErrorKind::Other,
            Self::TooLarge { .. } => std::io::ErrorKind::FileTooLarge,
            Self::LengthMismatch { .. } => std::io::ErrorKind::InvalidData,
        }
    }

    /// Return the original I/O error, or carry the structural failure as the payload.
    pub fn into_io_error(self) -> std::io::Error {
        match self {
            Self::Io(_, e) => e,
            reason => std::io::Error::new(reason.kind(), reason),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<E: std::fmt::Display> std::fmt::Display for ReadError<E> {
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

#[cfg(not(verus_keep_ghost))]
impl<E: std::error::Error + 'static> std::error::Error for ReadError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.io_error().map(|e| e as _)
    }
}
