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
pub use bounds::IncludeField;
pub use gnu::Gnu;
pub use option::{Group, Kind, OptionArg, OptionKind, option_group};

use crate::files::{InputFiles, RegularInput, quoted_path};
use crate::process::{Argument, Arguments, PreparedArgs};
use std::borrow::Cow;
use std::ffi::{CStr, OsStr, OsString};
use std::io;
use std::ops::ControlFlow;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, absolute};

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

    /// Parse one group from a nonempty argument list.
    ///
    /// # Errors
    /// Returns an error if the argument group cannot be recognized or is invalid.
    fn next<'a>(&self, words: &'a [Argument]) -> io::Result<Group<'a, Self::Word<'a>>>;

    /// Parse a group when the grammar varies between argv and response files.
    ///
    /// # Errors
    /// Returns a grouping error, as with [`Self::next`].
    fn next_in<'a>(
        &self,
        words: &'a [Argument],
        _source: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>> {
        self.next(words)
    }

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
    /// This receives the final spelling, including any group prefix. The
    /// walker calls it for replacements in argv and in response files.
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

/// Limits for inspecting a command and its nested response files.
///
/// By default, files can nest 15 levels and supply at most 64 MiB of input.
/// The budget counts bytes read from files. It excludes decoded argument
/// storage, replacement payloads, encoded output and retained descriptors.
pub struct Limits {
    /// Maximum included files on one active path. The outer argv has depth zero.
    /// Traversal uses call stack proportional to the active nesting depth.
    pub depth: u8,
    /// Total bytes read across all referenced files, including repeated reads.
    pub bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            depth: 15,
            bytes: 64 * 1024 * 1024,
        }
    }
}

/// Visit effective arguments in command-line order, reporting inspection errors.
///
/// A later error can follow earlier calls to the visitor.
///
/// # Errors
///
/// Returns errors from argument grouping, file inspection, or parsing.
pub fn visit<S: Syntax>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    mut visit: impl FnMut(S::Word<'_>),
) -> io::Result<()> {
    visit_until(args, syntax, limits, move |word| {
        crate::invoke::one(&mut visit, word);
        ControlFlow::Continue(())
    })
    .map(|_| ())
}

/// Visit effective arguments until the callback returns `Break(())`.
/// A response file is decoded and prepared in full before visiting its
/// arguments. A break stops further visits and prevents opening later includes.
///
/// # Errors
///
/// Returns the same inspection errors as [`visit`] for the arguments reached.
pub fn visit_until<S: Syntax>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    mut visit: impl FnMut(S::Word<'_>) -> ControlFlow<()>,
) -> io::Result<ControlFlow<()>> {
    replay::visited(walk(args, syntax, limits, false, move |word, _| {
        Ok(crate::invoke::one(&mut visit, word).map_continue(|()| None))
    }))
}

/// Edit effective arguments, staging only the changed files and their ancestors.
///
/// A command with no changes returns `Ok(None)`. Each callback receives an
/// empty staging collection. The walker retains its descriptors only when
/// the replacement is applied.
///
/// # Errors
///
/// Returns errors from inspection, the callback, replacement validation, or
/// staging. An error drops the walker's staged descriptors. The caller is
/// responsible for separately retained handles and other callback effects.
pub fn rewrite<S: Syntax>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    mut edit: impl FnMut(S::Word<'_>, &mut InputFiles) -> io::Result<Option<Argument>>,
) -> io::Result<Option<PreparedArgs>> {
    rewrite_until(args, syntax, limits, move |word, files| {
        crate::invoke::two(&mut edit, word, files).map(ControlFlow::Continue)
    })
}

/// Rewrite like [`rewrite`], with an option to stop at any effective argument.
///
/// Returning `Break(())` drops all staged replacements, stops traversal,
/// and returns `Ok(None)` so the caller can launch with the original argv.
///
/// # Errors
///
/// Returns the same errors as [`rewrite`] for the arguments reached.
pub fn rewrite_until<S: Syntax>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    edit: impl FnMut(S::Word<'_>, &mut InputFiles) -> io::Result<ControlFlow<(), Option<Argument>>>,
) -> io::Result<Option<PreparedArgs>> {
    replay::rewritten(walk(args, syntax, limits, true, edit))
}

fn walk<S: Syntax>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    replay: bool,
    edit: impl FnMut(S::Word<'_>, &mut InputFiles) -> io::Result<ControlFlow<(), Option<Argument>>>,
) -> io::Result<ControlFlow<(), Option<PreparedArgs>>> {
    let depth = limits.depth;
    let walker = Walker {
        syntax,
        limits,
        files: InputFiles::default(),
        replay,
        edit,
    };
    let frame = Frame {
        args: Cow::Borrowed(args),
        source: None,
    };
    let output = replay::session(walker, frame, depth)?;
    Ok(output.map_continue(|change| change.map(|(args, files)| PreparedArgs::new(args, files))))
}

type Error = replay::Failure<io::Error>;

struct Walker<S, F> {
    syntax: S,
    limits: Limits,
    files: InputFiles,
    replay: bool,
    edit: F,
}

struct Frame<'a> {
    args: Cow<'a, [Argument]>,
    source: Option<std::path::PathBuf>,
}

impl Frame<'_> {
    fn context(&self, error: io::Error) -> io::Error {
        match &self.source {
            Some(path) => file_error(path, error),
            None => error,
        }
    }
}

impl<'a, S, F> replay::Traversal<Frame<'a>> for Walker<S, F>
where
    S: Syntax,
    F: FnMut(S::Word<'_>, &mut InputFiles) -> io::Result<ControlFlow<(), Option<Argument>>>,
{
    type Error = Error;
    type File = std::fs::File;
    type Word<'w> = S::Word<'w>;

    fn len(&self, frame: &Frame<'a>) -> usize {
        frame.args.len()
    }

    fn group<'w>(
        &mut self,
        frame: &'w Frame<'a>,
        index: usize,
    ) -> Result<(usize, Group<'w, S::Word<'w>>), Error> {
        let group = self
            .syntax
            .next_in(&frame.args[index..], frame.source.as_deref())
            .map_err(|e| frame.context(e))?;
        replay::group_step(index, frame.args.len(), group)
            .ok_or_else(|| io::Error::other("invalid response-file argument group").into())
    }

    fn apply(
        &mut self,
        _frame: &Frame<'a>,
        _index: usize,
        word: S::Word<'_>,
    ) -> Result<Option<Argument>, Error> {
        let mut staged = InputFiles::default();
        let decision = crate::invoke::two(&mut self.edit, word, &mut staged);
        let result = replay::apply(&mut self.files, &mut staged, decision);
        drop(staged);
        result
    }

    fn validate(&mut self, frame: &Frame<'a>, word: &[u8]) -> Result<(), Error> {
        if !bounds::nul_free(word) {
            return Err(frame
                .context(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "replacement argument contains a NUL byte",
                ))
                .into());
        }
        self.syntax
            .validate_replacement(word)
            .map_err(|e| frame.context(e).into())
    }

    fn replace(&self, frame: &mut Frame<'a>, index: usize, word: Argument) {
        replay::replace_word(frame.args.to_mut(), index, word);
    }

    fn base<'w>(frame: &'w Frame<'a>) -> Option<&'w [u8]> {
        let base = if S::FILE_RELATIVE {
            frame.source.as_deref().and_then(Path::parent)
        } else {
            None
        };
        base.map(|dir| dir.as_os_str().as_bytes())
    }

    fn replaying(&self, _frame: &Frame<'a>) -> bool {
        self.replay
    }

    fn next_file(
        &mut self,
        frame: &Frame<'a>,
        _group: usize,
        input: &[u8],
        separator: Option<u8>,
        cursor: usize,
    ) -> Result<Option<IncludeField>, Error> {
        self.syntax
            .next_file(input, separator, cursor)
            .map_err(|e| frame.context(e).into())
    }

    fn encode_file(
        &mut self,
        _frame: &Frame<'a>,
        _group: usize,
        _start: usize,
        path: Vec<u8>,
        separator: Option<u8>,
    ) -> Option<Vec<u8>> {
        self.syntax.encode_file(path, separator)
    }

    fn load(
        &mut self,
        _parent: &Frame<'a>,
        _group: usize,
        _start: usize,
        spelling: &[u8],
    ) -> Result<Frame<'a>, Error> {
        let (path, words) = load::run(
            &mut RegularInput,
            &mut LoadGrammar(&self.syntax),
            spelling,
            S::FILE_RELATIVE,
            &mut self.limits.bytes,
        )
        .map_err(io::Error::from)?;
        Ok(Frame {
            args: Cow::Owned(words),
            source: Some(OsString::from_vec(path).into()),
        })
    }

    fn stage(&mut self, frame: Frame<'a>, _depth: u8) -> Result<Argument, Error> {
        self.files
            .stage_encoded(
                S::STAGED_NAME,
                &frame.args,
                |word| self.syntax.can_encode(word),
                |words| self.syntax.encode(words),
            )
            .map_err(|e| frame.context(e))?
            .ok_or_else(|| {
                frame
                    .context(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "cannot represent a rewritten argument in the response file",
                    ))
                    .into()
            })
    }

    fn reject(&mut self, reason: replay::Rejection<'_, Frame<'a>>) -> Error {
        match reason {
            replay::Rejection::Depth(path) => file_error(
                Path::new(OsStr::from_bytes(path)),
                io::Error::other("options files are nested too deeply"),
            ),
            replay::Rejection::InvalidPath => unrepresentable_include(),
            replay::Rejection::InvalidSpan(frame) => frame.context(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid response-file field span",
            )),
            replay::Rejection::InvalidFrame(frame) => frame.context(unrepresentable_include()),
        }
        .into()
    }
}

impl<'a, S, F> replay::Session<Frame<'a>, io::Error> for Walker<S, F>
where
    S: Syntax,
    F: FnMut(S::Word<'_>, &mut InputFiles) -> io::Result<ControlFlow<(), Option<Argument>>>,
{
    fn into_argv(frame: Frame<'a>) -> Arguments {
        frame.args.into_owned()
    }

    fn discard(self) {
        drop(self.into_files());
    }

    fn into_files(self) -> InputFiles {
        self.files
    }
}

struct LoadGrammar<'a, S>(&'a S);

impl<S: Syntax> load::Grammar for LoadGrammar<'_, S> {
    type Error = io::Error;

    fn absolute(&mut self, spelling: &[u8]) -> io::Result<Vec<u8>> {
        Ok(absolute(OsStr::from_bytes(spelling))?
            .into_os_string()
            .into_vec())
    }

    fn decode(&mut self, bytes: &[u8]) -> io::Result<Arguments> {
        self.0.decode(bytes)
    }

    fn prepare(&mut self, path: &[u8], words: &mut [Argument]) -> io::Result<()> {
        self.0
            .prepare_file(Path::new(OsStr::from_bytes(path)), words)
    }
}

type FileError = load::FileError<io::Error>;

impl FileError {
    fn path(&self) -> &Path {
        Path::new(OsStr::from_bytes(&self.path))
    }
}

impl std::fmt::Debug for FileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FileError")
            .field("path", &self.path())
            .field("source", &self.source)
            .finish()
    }
}

impl std::fmt::Display for FileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "response file {}: {}",
            quoted_path(self.path()),
            self.source
        )
    }
}

impl std::error::Error for FileError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.source)
    }
}

impl From<FileError> for io::Error {
    fn from(error: FileError) -> Self {
        Self::new(error.source.kind(), error)
    }
}

fn file_error(path: &Path, source: io::Error) -> io::Error {
    FileError {
        path: path.as_os_str().as_bytes().to_vec(),
        source,
    }
    .into()
}

fn unrepresentable_include() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "cannot preserve the path of a response file",
    )
}

#[cfg(test)]
mod tests;
