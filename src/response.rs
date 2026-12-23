//! Inspect or replay nested response files without flattening them into argv.
//!
//! On a normal return, including an error or early stop, the walker drops the
//! syntax and then the callback before releasing its retained inputs. Borrowed
//! values still belong to the caller. A successful rewrite transfers the
//! retained inputs to the caller.

mod bounds;
#[cfg(verus_keep_ghost)]
mod chronology;
mod gnu;
mod include;
mod issue;
mod load;
#[cfg(verus_keep_ghost)]
mod model;
#[cfg(verus_keep_ghost)]
mod observations;
mod option;
#[cfg(verus_keep_ghost)]
mod paths;
#[cfg(verus_keep_ghost)]
mod render;
mod replay;
#[cfg(kani)]
#[path = "../proof/response_loader.rs"]
mod response_loader;
#[cfg(kani)]
#[path = "../proof/response_storage.rs"]
mod response_storage;
use crate::staged;
pub use crate::staged::StageError;
pub use bounds::IncludeField;
pub use gnu::Gnu;
pub use issue::{Cause as Error, GrammarError};
use issue::{Cause, contextual};
pub use load::{FileError, LoadError};
pub use option::{Group, Kind, OptionArg, OptionError, OptionKind, option_group};
use replay::{Args, Failure, Frame};
pub use replay::{Edit, Limits};

use crate::files::InputFiles;
use crate::process::{Argument, Arguments, PreparedArgs};
use std::ffi::{CStr, OsStr};
use std::io;
use std::ops::ControlFlow;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

/// A tool's byte-level argument grouping and response-file quoting rules.
///
/// For replay to preserve the vendor's arguments, an implementation must satisfy
/// the following laws for every invocation it accepts.
///
/// * Grouping agrees with the vendor in the supplied source context. A group
///   consumes at least one argument. A replacement changes only the last word.
///   Its prefix and role must still mean the same thing at that position.
/// * Include fields, separators and relative path resolution agree with the
///   vendor. The vendor can open staged response files through `/proc/self/fd`.
/// * Preparing a decoded file preserves its meaning at its original location
///   and expands any location-dependent syntax needed after relocation.
/// * For a list of encodable words, decoding the encoded bytes recovers those
///   exact words in order, including empty words. The vendor must read the
///   same words from those bytes.
///
/// An adapter can reject inputs for which it cannot establish these laws.
pub trait Syntax {
    /// The grammar's view of an ordinary argument group.
    type Word<'a>;

    /// The diagnostic name used when creating a staged response file.
    const STAGED_NAME: &'static CStr;

    /// Resolve nested relative includes against the including file's directory.
    /// The default resolves them against the working directory.
    const FILE_RELATIVE: bool = false;

    /// Parse the next group from the nonempty suffix at its original location.
    /// `source` is `None` for argv and the file path for included words.
    ///
    /// # Errors
    /// Returns an error if the group cannot be recognized or is invalid.
    fn next<'a>(
        &self,
        words: &'a [Argument],
        source: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>>;

    gnu::defaults!();

    /// Decode one file into argument bytes without traversing its includes.
    ///
    /// # Errors
    /// Returns an error if the file contains malformed or unsupported syntax.
    fn decode(&self, contents: &[u8]) -> io::Result<Arguments>;

    /// Encode arguments that the grammar has accepted through [`Self::can_encode`].
    fn encode(&self, words: &[Argument]) -> Vec<u8>;

    /// Check whether a replacement for an ordinary word preserves its role.
    ///
    /// The walker calls this once with the final NUL-free spelling, including
    /// any group prefix, for replacements in argv and in response files.
    ///
    /// # Errors
    ///
    /// Reject spellings that the tool interprets as response-file references
    /// or other structural syntax in this position.
    fn validate_replacement(&self, _word: &[u8]) -> io::Result<()> {
        Ok(())
    }
}

include!("response/walker.rs");

impl<S: Syntax, F> Walker<S, F> {
    fn into_files(self) -> InputFiles {
        self.files
    }
}

#[cfg(test)]
mod tests;
