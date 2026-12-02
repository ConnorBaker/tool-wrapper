//! Inspect or replay nested response files without flattening them into argv.

mod gnu;
mod option;
pub use gnu::Gnu;
pub use option::{OptionArg, OptionKind, option_group};

use crate::ByteEdits;
use crate::files::{InputFiles, quoted_path, read_regular};
use crate::process::{Argument, Arguments, PreparedArgs};
use std::borrow::Cow;
use std::ffi::{CStr, OsStr};
use std::io;
use std::ops::ControlFlow;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, absolute};

/// A tool's byte-level argument grouping and response-file quoting rules.
///
/// The tool must accept staged response files from `/proc/self/fd`.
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
    fn can_encode(&self, value: &[u8]) -> bool {
        !value.contains(&0)
    }
}

/// A group consumes one or more words. An edit replaces the last word,
/// prepending `prefix` to the new value for forms such as `--option=value`.
pub struct Group<'a, W> {
    /// Number of input arguments consumed, including any separate operand.
    pub words: usize,
    /// Bytes prepended to a replacement for the group's last argument.
    pub prefix: &'a [u8],
    /// The ordinary value or the paths to traverse.
    pub kind: Kind<'a, W>,
}

/// The role of an argument group during traversal.
pub enum Kind<'a, W> {
    /// An ordinary group delivered to the visitor or editor.
    Word(W),
    /// References to response files interpreted by the walker.
    Files {
        /// The path bytes, including delimiters when several paths share one argument.
        paths: &'a [u8],
        /// The delimiter between paths, or `None` for a single path.
        separator: Option<u8>,
    },
}

/// Limits for inspecting a command and its nested response files.
///
/// By default, files can nest 15 levels and use at most 64 MiB in total.
pub struct Limits {
    /// The outer argv has depth zero.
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
    visit_until(args, syntax, limits, |word| {
        visit(word);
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
    let result = Walker {
        syntax,
        limits,
        files: InputFiles::default(),
        replay: false,
        edit: |word: S::Word<'_>, _: &mut InputFiles| Ok(visit(word).map_continue(|()| None)),
    }
    .walk(Cow::Borrowed(args), None, 0);
    match result {
        Ok(_) => Ok(ControlFlow::Continue(())),
        Err(Error::Stopped) => Ok(ControlFlow::Break(())),
        Err(Error::Io(error)) => Err(error),
    }
}

/// Edit effective arguments, staging only the changed files and their ancestors.
///
/// A command with no changes returns `Ok(None)`. Descriptors added by the
/// callback are retained only when its replacement is applied.
///
/// # Errors
///
/// Returns errors from inspection, the callback, replacement validation, or
/// staging. An error drops the staged descriptors. Effects of callbacks
/// outside the returned arguments and descriptors are the caller's responsibility.
pub fn rewrite<S: Syntax>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    mut edit: impl FnMut(S::Word<'_>, &mut InputFiles) -> io::Result<Option<Argument>>,
) -> io::Result<Option<PreparedArgs>> {
    rewrite_until(args, syntax, limits, |word, files| {
        edit(word, files).map(ControlFlow::Continue)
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
    let mut walker = Walker {
        syntax,
        limits,
        files: InputFiles::default(),
        replay: true,
        edit,
    };
    match walker.walk(Cow::Borrowed(args), None, 0) {
        Ok(Some(args)) => Ok(Some(PreparedArgs::new(args, walker.files))),
        Ok(None) | Err(Error::Stopped) => Ok(None),
        Err(Error::Io(error)) => Err(error),
    }
}

#[derive(Debug)]
enum Error {
    Io(io::Error),
    Stopped,
}

impl From<io::Error> for Error {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

struct Walker<S, F> {
    syntax: S,
    limits: Limits,
    files: InputFiles,
    replay: bool,
    edit: F,
}

impl<S, F> Walker<S, F>
where
    S: Syntax,
    F: FnMut(S::Word<'_>, &mut InputFiles) -> io::Result<ControlFlow<(), Option<Argument>>>,
{
    fn walk(
        &mut self,
        mut args: Cow<'_, [Argument]>,
        source: Option<&Path>,
        depth: usize,
    ) -> Result<Option<Arguments>, Error> {
        let include_base = if S::FILE_RELATIVE {
            source.and_then(Path::parent)
        } else {
            None
        };
        let mut edited = false;
        let mut invalid_rebase = false;
        let mut index = 0;
        let context = |error| match source {
            Some(path) => file_error(path, error),
            None => error,
        };
        while index < args.len() {
            let checkpoint = self.files.len();
            let (word, edited_arg) = {
                let tail = &args[index..];
                let group = self.syntax.next_in(tail, source).map_err(context)?;
                if group.words == 0 || group.words > tail.len() {
                    return Err(io::Error::other("invalid response-file argument group").into());
                }
                index += group.words;
                let ordinary = matches!(&group.kind, Kind::Word(_));
                let replacement = match group.kind {
                    Kind::Word(word) => (self.edit)(word, &mut self.files)?
                        .continue_value()
                        .ok_or(Error::Stopped)?
                        .map(|word| (word, true)),
                    Kind::Files { paths, separator } => self.walk_paths(
                        paths,
                        separator,
                        include_base,
                        depth + 1,
                        &mut invalid_rebase,
                    )?,
                };
                let Some((value, edited_arg)) = replacement else {
                    self.files.truncate(checkpoint);
                    continue;
                };
                let word = if group.prefix.is_empty() {
                    value
                } else {
                    [group.prefix, &value].concat()
                };
                if ordinary {
                    if word.contains(&0) {
                        return Err(context(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "replacement argument contains a NUL byte",
                        ))
                        .into());
                    }
                    self.syntax.validate_replacement(&word).map_err(context)?;
                }
                (word, edited_arg)
            };
            args.to_mut()[index - 1] = word;
            edited |= edited_arg;
        }
        if edited && invalid_rebase {
            return Err(context(unrepresentable_include()).into());
        }
        Ok(edited.then(|| args.into_owned()))
    }

    fn walk_paths(
        &mut self,
        paths: &[u8],
        separator: Option<u8>,
        include_base: Option<&Path>,
        depth: usize,
        invalid_rebase: &mut bool,
    ) -> Result<Option<(Argument, bool)>, Error> {
        let mut edited = false;
        let mut replacement = ByteEdits::new(paths);
        for field in paths
            .split(|&b| Some(b) == separator)
            .filter(|field| !field.is_empty())
        {
            let path = Path::new(OsStr::from_bytes(field));
            let rebased = include_base
                .filter(|_| path.is_relative())
                .map(|base| base.join(path));
            let staged = self.walk_file(rebased.as_deref().unwrap_or(path), depth)?;
            let replaced = staged.is_some();
            edited |= replaced;
            if !self.replay {
                continue;
            }
            let Some(value) =
                staged.or_else(|| rebased.map(|path| path.into_os_string().into_vec()))
            else {
                continue;
            };
            if separator.is_some_and(|separator| value.contains(&separator)) {
                if replaced {
                    return Err(unrepresentable_include().into());
                }
                // The original spelling remains usable unless this file moves.
                *invalid_rebase = true;
                continue;
            }
            let range = paths.subslice_range(field).expect("field from split");
            replacement.replace(range, &value);
        }
        Ok(replacement.finish().map(|value| (value, edited)))
    }

    fn walk_file(&mut self, path: &Path, depth: usize) -> Result<Option<Argument>, Error> {
        if depth > usize::from(self.limits.depth) {
            return Err(file_error(
                path,
                io::Error::other("options files are nested too deeply"),
            )
            .into());
        }
        let absolute_path;
        let path = if S::FILE_RELATIVE && path.is_relative() {
            absolute_path = absolute(path).map_err(|error| file_error(path, error))?;
            absolute_path.as_path()
        } else {
            path
        };
        let context = |error| file_error(path, error);
        let contents = read_regular(path.as_os_str(), &mut self.limits.bytes).map_err(context)?;
        let mut words = self.syntax.decode(&contents).map_err(context)?;
        drop(contents);
        self.syntax
            .prepare_file(path, &mut words)
            .map_err(context)?;
        let Some(words) = self.walk(Cow::Owned(words), Some(path), depth)? else {
            return Ok(None);
        };
        if words.iter().any(|word| !self.syntax.can_encode(word)) {
            return Err(context(io::Error::new(
                io::ErrorKind::InvalidData,
                "cannot represent a rewritten argument in the response file",
            ))
            .into());
        }
        let contents = self.syntax.encode(&words);
        Ok(Some(
            self.files
                .stage(S::STAGED_NAME, &contents)
                .map_err(context)?,
        ))
    }
}

#[derive(Debug)]
struct FileError {
    path: std::path::PathBuf,
    source: io::Error,
}

impl std::fmt::Display for FileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "response file {}: {}",
            quoted_path(&self.path),
            self.source
        )
    }
}

impl std::error::Error for FileError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.source)
    }
}

fn file_error(path: &Path, source: io::Error) -> io::Error {
    io::Error::new(
        source.kind(),
        FileError {
            path: path.into(),
            source,
        },
    )
}

fn unrepresentable_include() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "cannot preserve the path of a response file",
    )
}

#[cfg(test)]
mod tests;
