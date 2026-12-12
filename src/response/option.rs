#[cfg(not(verus_keep_ghost))]
use crate::process::Argument;
#[cfg(verus_keep_ghost)]
type Argument = Vec<u8>;
#[cfg(not(verus_keep_ghost))]
use std::ffi::OsStr;
#[cfg(not(verus_keep_ghost))]
use std::io::Error;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::ffi::OsStrExt;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

/// How a tool interprets an option spelling.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

// Verus checks the public body for any error type and missing-value constructor.
// The native instantiation uses io::Error and this diagnostic.
#[cfg(not(verus_keep_ghost))]
fn missing(name: &[u8]) -> Error {
    Error::other(format!(
        "{} is missing its value",
        OsStr::from_bytes(name).to_string_lossy()
    ))
}

verus! {
    pub closed spec fn name_of(words: &[Argument]) -> Seq<u8> {
        let word = words@[0]@;
        word.take(crate::bytes::position(word,b'='))
    }

    pub closed spec fn lookahead(words: &[Argument]) -> Option<Seq<u8>> {
        if crate::bytes::position(words@[0]@,b'=') == words@[0]@.len() && words.len() > 1 {
            Some(words@[1]@)
        } else { None }
    }

    #[verifier::prophetic]
    pub closed spec fn classified<'a,E,M: FnOnce(&'a [u8])->E>(words: &'a [Argument],
        callback: Result<OptionKind,E>, name:&'a [u8], missing:M, result: Result<Group<'a,OptionArg<'a>>,E>) -> bool {
        let word = words@[0]@;
        let at = crate::bytes::position(word,b'=');
        match callback {
            Err(error) => result == Err(error),
            Ok(kind) => if kind != OptionKind::Plain && at == word.len() && words.len() == 1 {
                result matches Err(error) && missing.ensures((name,),error)
            } else {
                let inline = kind != OptionKind::Plain && at < word.len();
                let count = if kind != OptionKind::Plain && !inline { 2int } else { 1int };
                let value = if matches!(kind, OptionKind::Plain) { word } else if inline {
                    word.skip(at + 1)
                } else { words@[1]@ };
                &&& result is Ok
                &&& result->Ok_0.words == count
                &&& result->Ok_0.prefix@ == word.take(if inline { at + 1 } else { 0 })
                &&& match (kind, result->Ok_0.kind) {
                    (OptionKind::Files{separator:s},Kind::Files{paths,separator:t}) =>
                        s == t && paths@ == value,
                    (OptionKind::Files{..},_) => false,
                    (_, Kind::Word(arg)) => arg.name@ == name_of(words) && arg.kind == kind
                        && arg.value@ == value && arg.words@ == words@.take(count),
                    _ => false,
                }
            },
        }
    }
}

/// Group an option with a required operand in `--flag=value` or `--flag value` form.
///
/// The classifier receives the bytes before the first `=` exactly once. With an inline
/// operand the callback receives no lookahead, including when the operand is
/// empty. Otherwise it receives the next word if present. A separate empty
/// word is a valid operand. `Plain` keeps the whole first word as its value
/// and consumes one word. File options use the same operand forms and pass
/// their paths and separator to the response-file walker.
///
/// # Errors
/// Returns the classifier's error or an error for a missing required operand.
///
/// # Panics
/// Panics if `words` is empty, which violates the [`super::Syntax::next`] contract.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires words.len() > 0,
        forall|name: &'a [u8]| name@ == name_of(words) ==> #[trigger] missing.requires((name,)),
        forall|name: &'a [u8], next: Option<&'a [u8]>|
            name@ == name_of(words) && (match next {Some(s)=>Some(s@),None=>None}) == lookahead(words) ==>
                #[trigger] classify.requires((name,next)),
    ensures exists|name: &'a [u8], next: Option<&'a [u8]>, response: Result<OptionKind,Error>|
        name@ == name_of(words) && (match next {Some(s)=>Some(s@),None=>None}) == lookahead(words)
        && #[trigger] classify.ensures((name,next),response) && classified(words,response,name,missing,result),
))]
pub fn option_group<'a, #[cfg(verus_keep_ghost)] Error>(
    words: &'a [Argument],
    classify: impl FnOnce(&[u8], Option<&[u8]>) -> Result<OptionKind, Error>,
    #[cfg(verus_keep_ghost)] missing: impl FnOnce(&'a [u8]) -> Error,
) -> Result<Group<'a, OptionArg<'a>>, Error> {
    let word = words[0].as_slice();
    let at = crate::bytes::first(word, b'=');
    let name = &word[..at];
    let next = if at == word.len() && words.len() > 1 {
        Some(words[1].as_slice())
    } else {
        None
    };
    proof! {
        assert(name@ =~= name_of(words));
        assert((match next {Some(s)=>Some(s@),None=>None}) == lookahead(words));
    }
    let response = classify(name, next);
    let kind = response?;
    let (value, count, prefix) = if matches!(kind, OptionKind::Plain) {
        (word, 1, &word[..0])
    } else if at < word.len() {
        (&word[at + 1..], 1, &word[..at + 1])
    } else if let Some(value) = next {
        (value, 2, &word[..0])
    } else {
        let error = missing(name);
        let result = Err(error);
        proof! {
            assert(name@ =~= word@);
            assert(missing.ensures((name,),error));
            assert(classified(words,response,name,missing,result));
        }
        return result;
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
    let result = Ok(Group {
        words: count,
        prefix,
        kind,
    });
    proof! {
        assert(prefix@ =~= word@.take(if at < word.len() && response->Ok_0 != OptionKind::Plain { at + 1 } else { 0 }));
        if at < word.len() && response->Ok_0 != OptionKind::Plain { assert(value@ =~= word@.skip(at+1)); }
        assert(match kind { Kind::Word(arg) => arg.words@ =~= words@.take(count as int), _ => true });
        assert(classified(words,response,name,missing,result));
    }
    result
}
