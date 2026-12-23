//! Verify direct edits and cleanup against the path and open-file observations.

use crate::file_identity::{Entry, Version};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Why an existing entry is unsuitable for direct editing.
#[derive(Debug)]
pub enum RejectedEntry {
    /// The entry is not a regular file.
    Nonregular,
    /// The link count differs from one.
    MultipleLinks,
}

/// What cleanup observed at the output path after an editor error.
#[derive(Debug)]
pub enum DirectCleanup<E = std::io::Error> {
    /// No entry was present at the follow-up lookup.
    Absent,
    /// An unsuitable or different entry was observed and left alone.
    Skipped,
    /// Inspection failed before an unlink could be attempted.
    LookupFailed(E),
    /// Unlink of the checked pathname returned success.
    Unlinked,
    /// Unlink reported this error. Its effect on the name is uncertain.
    UnlinkFailed(E),
}

/// Why the direct edit failed, including any subsequent cleanup observation.
#[derive(Debug)]
pub enum DirectEditCause<E = std::io::Error> {
    /// Inspecting or preparing the output failed before the editor ran.
    BeforeEdit(E),
    /// An output lookup observed an unsuitable entry.
    Rejected(RejectedEntry),
    /// The producer's output was absent or matched the preflight version.
    MissingOrUnchanged,
    /// The opened entry did not match the accepted version.
    ChangedBeforeOpen,
    /// The editor failed and may have modified the opened inode.
    EditFailed {
        /// The original editor error.
        error: E,
        /// The subsequent observations about the pathname.
        cleanup: DirectCleanup<E>,
    },
    /// The editor succeeded and closing the descriptor returned this error.
    /// The output pathname was left in place.
    CloseFailed(E),
}

/// How the producing command and its direct edit completed.
#[derive(Debug)]
pub enum DirectEditOutcome<R> {
    /// The editor completed and its descriptor was released.
    Edited,
    /// The command or signal restoration prevented the edit. Retains both observations.
    ProducerReturned(R),
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(checked), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == checked(entry),
        entry is None ==> r == Ok(None),
        entry matches Some(e) ==> if !e.regular { r == Err(RejectedEntry::Nonregular) }
            else if e.links != 1 { r == Err(RejectedEntry::MultipleLinks) } else { r == Ok(Some(e.version)) },
))]
pub(super) fn check(entry: Option<Entry>) -> Result<Option<Version>, RejectedEntry> {
    match entry {
        Some(e) if !e.regular => Err(RejectedEntry::Nonregular),
        Some(e) if e.links != 1 => Err(RejectedEntry::MultipleLinks),
        Some(e) => Ok(Some(e.version)),
        None => Ok(None),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(initial), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == initial(seen), match seen {
        Err(e) => r == Err(DirectEditCause::BeforeEdit(e)),
        Ok(entry) => match checked(entry) { Ok(v) => r == Ok(v), Err(f) => r == Err(DirectEditCause::Rejected(f)) },
    },
))]
pub(super) fn observe<E>(
    seen: Result<Option<Entry>, E>,
) -> Result<Option<Version>, DirectEditCause<E>> {
    match seen {
        Err(error) => Err(DirectEditCause::BeforeEdit(error)),
        Ok(entry) => match check(entry) {
            Ok(version) => Ok(version),
            Err(fault) => Err(DirectEditCause::Rejected(fault)),
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == same_version(a,b), r == (a == b),))]
pub(super) fn same_version(a: Version, b: Version) -> bool {
    (a.identity, a.size, a.modified, a.changed) == (b.identity, b.size, b.modified, b.changed)
}

#[cfg(test)]
mod generated_file_tests {
    use crate::files::{DirectCleanup, DirectEditCause, DirectEditError, GeneratedFile};
    use std::{error::Error, fs, io, ptr};

    #[test]
    fn generated_rewrite_accepts_arbitrary_bytes() -> Result<(), Box<dyn Error>> {
        let directory = tempfile::tempdir()?;
        let path = directory.path().join("out");
        let tracked = GeneratedFile::new(path.clone())?;
        fs::write(&path, [0xff, 0, 0xc0])?;
        tracked.rewrite_text(|bytes| {
            assert_eq!(bytes, [0xff, 0, 0xc0]);
            Ok(Some(vec![0x80, 0]))
        })?;
        assert_eq!(fs::read(path)?, [0x80, 0]);
        Ok(())
    }

    #[test]
    fn edit_source_borrows_the_primary_error_when_cleanup_fails() {
        let error = DirectEditError {
            path: "out".into(),
            cause: DirectEditCause::EditFailed {
                error: io::Error::other("primary"),
                cleanup: DirectCleanup::UnlinkFailed(io::Error::other("secondary")),
            },
        };
        let DirectEditCause::EditFailed { error: primary, .. } = &error.cause else {
            unreachable!()
        };
        assert!(ptr::eq(
            error.source().unwrap().downcast_ref::<io::Error>().unwrap(),
            primary,
        ));
        assert_eq!(
            error.to_string(),
            "\"out\": output edit failed (primary), cleanup unlink failed: secondary"
        );
    }
}
