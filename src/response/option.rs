#[cfg(not(verus_keep_ghost))]
use crate::process::Argument;
#[cfg(verus_keep_ghost)]
type Argument = Vec<u8>;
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

/// Why the next named option could not be grouped.
#[derive(Debug)]
pub enum OptionError<'a, E> {
    /// There was no argument to classify.
    Empty,
    /// The classifier rejected this option.
    Classify(E),
    /// This option requires an operand and neither form supplied one.
    MissingValue(&'a [u8]),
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

    pub closed spec fn classified<'a,E>(words: &'a [Argument],
        callback: Result<OptionKind,E>, result: Result<Group<'a,OptionArg<'a>>,OptionError<'a,E>>) -> bool {
        let word = words@[0]@;
        let at = crate::bytes::position(word,b'=');
        match callback {
            Err(error) => result == Err(OptionError::Classify(error)),
            Ok(kind) => if kind != OptionKind::Plain && at == word.len() && words.len() == 1 {
                result matches Err(OptionError::MissingValue(name)) && name@ == word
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
/// Empty input returns [`OptionError::Empty`] without calling the classifier.
/// Otherwise a refusal retains the original error or the exact option name
/// whose required value was absent.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|name: &'a [u8], next: Option<&'a [u8]>|
        words.len()>0 && name@ == name_of(words)
        && (match next {Some(s)=>Some(s@),None=>None}) == lookahead(words) ==>
            #[trigger] classify.requires((name,next)),
    ensures if words.len()==0 { result==Err(OptionError::Empty) }
        else { exists|name: &'a [u8], next: Option<&'a [u8]>, response: Result<OptionKind,E>|
            name@ == name_of(words) && (match next {Some(s)=>Some(s@),None=>None}) == lookahead(words)
            && #[trigger] classify.ensures((name,next),response) && classified(words,response,result) },
))]
pub fn option_group<'a, E>(
    words: &'a [Argument],
    classify: impl FnOnce(&[u8], Option<&[u8]>) -> Result<OptionKind, E>,
) -> Result<Group<'a, OptionArg<'a>>, OptionError<'a, E>> {
    if words.is_empty() {
        return Err(OptionError::Empty);
    }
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
    let kind = match response {
        Ok(kind) => kind,
        Err(error) => return Err(OptionError::Classify(error)),
    };
    let (value, count, prefix) = if matches!(kind, OptionKind::Plain) {
        (word, 1, &word[..0])
    } else if at < word.len() {
        (&word[at + 1..], 1, &word[..at + 1])
    } else if let Some(value) = next {
        (value, 2, &word[..0])
    } else {
        let result = Err(OptionError::MissingValue(name));
        proof! {
            assert(name@ =~= word@);
            assert(classified(words,response,result));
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
        assert(classified(words,response,result));
    }
    result
}
