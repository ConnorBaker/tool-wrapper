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
mod paths;
#[cfg(verus_keep_ghost)]
mod render;
mod replay;
#[cfg(kani)]
#[path = "../proof/response_loader.rs"]
mod response_loader;
pub use crate::staged::StageError;
pub use bounds::IncludeField;
pub use gnu::Gnu;
pub use issue::{Cause as Error, GrammarError};
pub use load::{FileError, LoadError};
pub use option::{Group, Kind, OptionArg, OptionError, OptionKind, option_group};
pub use replay::{Edit, Limits};
use replay::{Failure, Frame, Walker};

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

    /// Decode one filename starting at `cursor` in the original include-list
    /// operand. Return `None` when the suffix contains no more filenames.
    /// The visitor opens this field before requesting the next one.
    ///
    /// # Errors
    /// Return a syntax error at the first malformed field reached. The walker
    /// rejects spans unless `cursor <= span.start < span.end <= next <= input.len()`.
    fn next_file(
        &self,
        input: &[u8],
        separator: Option<u8>,
        cursor: usize,
    ) -> io::Result<Option<IncludeField>> {
        Ok(IncludeField::plain(input, separator, cursor))
    }

    /// Spell a replacement filename for one raw field, or return `None` if
    /// it cannot be represented. In its original context the spelling must
    /// decode to this one filename and preserve the surrounding fields.
    fn encode_file(&self, path: Vec<u8>, separator: Option<u8>) -> Option<Vec<u8>> {
        bounds::encode_plain(path, separator)
    }

    /// Decode one file into argument bytes without traversing its includes.
    ///
    /// # Errors
    /// Returns an error if the file contains malformed or unsupported syntax.
    fn decode(&self, contents: &[u8]) -> io::Result<Arguments>;

    /// Expand any file-local syntax before inspection and potential relocation.
    /// With `FILE_RELATIVE` enabled, `source` is an absolute path.
    ///
    /// # Errors
    /// Returns an error if file-local syntax cannot be interpreted or relocated.
    fn prepare_file(&self, _source: &Path, _words: &mut [Argument]) -> io::Result<()> {
        Ok(())
    }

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

    /// Whether a word can round-trip through a response file.
    ///
    /// Staging checks each final word once in order, including duplicate and
    /// empty words. The first rejection ends the checks and prevents encoding.
    /// Otherwise the walker calls [`Self::encode`] once on the entire list
    /// before attempting storage, even when the list is empty.
    fn can_encode(&self, value: &[u8]) -> bool {
        bounds::nul_free(value)
    }
}

/// Walk effective arguments in order, staging only changed response files
/// and their ancestors. Each include is decoded and prepared before descent.
///
/// Return [`Edit::Keep`] to observe a word without changing it. A replacement
/// transfers its files before validation and keeps them live through callback
/// drop. A file-relative grammar can be asked to encode a rebased reference
/// even for an unchanged file. Only a changed file needs a valid encoding.
///
/// [`Edit::Stop`] leaves later inputs unread, discards pending changes and
/// returns `Break(())`. Completion yields `Continue(None)` if unchanged or
/// `Continue(Some(args))` with the prepared arguments and their owners.
///
/// # Errors
///
/// A failure in inspection, the callback, validation or staging keeps the
/// original error. On return from an error or stop, the walk has released
/// its input files. Other callback effects remain the caller's responsibility.
pub fn walk<S: Syntax>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    edit: impl FnMut(S::Word<'_>) -> io::Result<Edit>,
) -> Result<ControlFlow<(), Option<PreparedArgs>>, Error> {
    let depth = limits.depth;
    let walker = Walker {
        syntax,
        remaining: limits.bytes,
        files: InputFiles::default(),
        editor: edit,
    };
    let frame = Frame {
        args: replay::Args::Borrowed(args),
        source: None,
    };
    replay::session(walker, frame, depth)
}

impl<S, F> replay::Traversal for Walker<S, F>
where
    S: Syntax,
    F: FnMut(S::Word<'_>) -> io::Result<Edit>,
{
    type Word<'w> = S::Word<'w>;

    fn group<'w>(
        &mut self,
        frame: &'w Frame<'_>,
        index: usize,
    ) -> Result<(usize, Group<'w, S::Word<'w>>), Failure> {
        let input = replay::args_slice(&frame.args);
        let spelling = frame.source();
        let source = spelling.map(|path| Path::new(OsStr::from_bytes(path)));
        let answer = self.syntax.next(&input[index..], source);
        Ok(replay::classify_group(
            index,
            input.len(),
            spelling,
            answer,
        )?)
    }

    fn edit(
        &mut self,
        frame: &Frame<'_>,
        _index: usize,
        word: S::Word<'_>,
        prefix: &[u8],
    ) -> Result<Option<Argument>, Failure> {
        let source = frame.source();
        let decision = crate::invoke::one(&mut self.editor, word);
        replay::apply_edit(&mut self.files, decision, prefix, source, |value| {
            self.syntax.validate_replacement(value)
        })
    }

    fn base<'w>(frame: &'w Frame<'_>) -> Option<&'w [u8]> {
        load::base(frame.source(), S::FILE_RELATIVE)
    }

    fn next_file(
        &mut self,
        frame: &Frame<'_>,
        _group: usize,
        input: &[u8],
        separator: Option<u8>,
        cursor: usize,
    ) -> Result<Option<IncludeField>, Failure> {
        let answer = self.syntax.next_file(input, separator, cursor);
        Ok(replay::field_reply(frame.source(), answer)?)
    }

    fn encode_file(
        &mut self,
        _frame: &Frame<'_>,
        _group: usize,
        path: Vec<u8>,
        separator: Option<u8>,
    ) -> Option<Vec<u8>> {
        self.syntax.encode_file(path, separator)
    }

    fn load<'a>(
        &mut self,
        _parent: &Frame<'a>,
        _group: usize,
        _start: usize,
        spelling: &[u8],
    ) -> Result<Frame<'a>, Failure> {
        let (path, words) = load::run(
            &mut &self.syntax,
            spelling,
            S::FILE_RELATIVE,
            &mut self.remaining,
        )?;
        Ok(Frame {
            args: replay::Args::Owned(words),
            source: Some(path),
        })
    }

    fn stage(&mut self, frame: Frame<'_>, _depth: u8) -> Result<Argument, Failure> {
        let path = frame.source.expect("only a loaded child is staged");
        crate::staged::stage_encoded(
            &mut self.files,
            S::STAGED_NAME,
            replay::args_slice(&frame.args),
            |word| self.syntax.can_encode(word),
            |words| self.syntax.encode(words),
        )
        .map_err(|e| load::at(path, e).into())
    }

    fn reject(&mut self, reason: replay::Rejection<'_, '_>) -> Failure {
        replay::rejection(reason).into()
    }

    fn finish(self, args: Option<Arguments>) -> Option<PreparedArgs> {
        replay::finish_owners(self.into_files(), args)
    }
}

impl<S, F> Walker<S, F> {
    fn into_files(self) -> InputFiles {
        self.files
    }
}

impl<S: Syntax> load::Grammar for &S {
    fn absolute(&mut self, spelling: &[u8]) -> io::Result<Vec<u8>> {
        crate::unix_path::absolute_bytes(spelling)
    }

    fn decode(&mut self, bytes: &[u8]) -> io::Result<Arguments> {
        (*self).decode(bytes)
    }

    fn prepare(&mut self, path: &[u8], words: &mut [Argument]) -> io::Result<()> {
        (*self).prepare_file(Path::new(OsStr::from_bytes(path)), words)
    }
}

#[cfg(test)]
mod tests;
