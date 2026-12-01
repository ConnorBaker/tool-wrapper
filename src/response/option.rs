use super::{Group, Kind};
use crate::process::Argument;
use std::ffi::OsStr;
use std::io;
use std::os::unix::ffi::OsStrExt;

/// How a tool interprets an option spelling.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OptionKind {
    /// One ordinary word, even when its spelling includes `=`.
    Plain,
    /// An option that requires a value.
    Operand,
    /// An option whose value names one or more response files.
    Files {
        /// The delimiter between paths, or `None` for a single path.
        separator: Option<u8>,
    },
}

/// The original bytes and classification of an ordinary named-option group.
pub struct OptionArg<'a> {
    /// The leading word up to its first `=`.
    pub name: &'a [u8],
    /// The full word for a plain argument, or its inline or separate operand.
    pub value: &'a [u8],
    /// The grammar's classification of the option.
    pub kind: OptionKind,
    /// The original arguments consumed by the group.
    pub words: &'a [Argument],
}

/// Group an option with a required operand in `--flag=value` or `--flag value` form.
///
/// The caller classifies the name before the first `=` and sees the next word
/// when there is no inline value. `Plain` keeps the whole
/// word as its value and consumes only that word. Named file options use the
/// same two forms and delegate traversal to the response-file walker.
///
/// # Errors
/// Returns the classifier's error or an error for a missing required operand.
///
/// # Panics
/// Panics if `words` is empty, which violates the [`super::Syntax::next`] contract.
pub fn option_group(
    words: &[Argument],
    classify: impl FnOnce(&[u8], Option<&[u8]>) -> io::Result<OptionKind>,
) -> io::Result<Group<'_, OptionArg<'_>>> {
    let word = words[0].as_slice();
    let mut parts = word.splitn(2, |&byte| byte == b'=');
    let name = parts.next().unwrap_or_default();
    let inline = parts.next();
    let next = words.get(1).map(Vec::as_slice);
    let kind = classify(name, if inline.is_none() { next } else { None })?;
    let (value, count, prefix) = match (kind, inline, next) {
        (OptionKind::Plain, _, _) => (word, 1, &word[..0]),
        (_, Some(value), _) => (value, 1, &word[..=name.len()]),
        (_, None, Some(value)) => (value, 2, &word[..0]),
        _ => {
            return Err(io::Error::other(format!(
                "{} is missing its value",
                OsStr::from_bytes(name).to_string_lossy()
            )));
        }
    };
    let kind = match kind {
        OptionKind::Files { separator } => Kind::Files {
            paths: value,
            separator,
        },
        _ => Kind::Word(OptionArg {
            name,
            value,
            kind,
            words: &words[..count],
        }),
    };
    Ok(Group {
        words: count,
        prefix,
        kind,
    })
}
