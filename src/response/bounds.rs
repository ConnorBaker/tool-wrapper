#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) open spec fn field_range(bytes: Seq<u8>, sep: Option<u8>, cursor: int, start: int, end: int) -> bool {
        &&& cursor <= start < end <= bytes.len()
        &&& forall|k: int| cursor <= k < start ==> Some(#[trigger] bytes[k]) == sep
        &&& forall|k: int| start <= k < end ==> Some(#[trigger] bytes[k]) != sep
        &&& end < bytes.len() ==> Some(bytes[end]) == sep
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires cursor <= paths.len(),
    ensures match result {
        Some((start, end)) => field_range(paths@, separator, cursor as int, start as int, end as int),
        None => forall|k: int| cursor <= k < paths.len() ==> Some(#[trigger] paths@[k]) == separator,
    },
))]
pub(super) fn next_field(
    paths: &[u8],
    separator: Option<u8>,
    cursor: usize,
) -> Option<(usize, usize)> {
    let remaining = &paths[cursor..];
    let Some(separator) = separator else {
        return if remaining.is_empty() {
            None
        } else {
            Some((cursor, paths.len()))
        };
    };
    let skip = remaining.iter().position({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == (*b != separator),))]
        |b: &u8| *b != separator
    });
    proof! { assert forall|i:int| cursor <= i < paths.len() implies #[trigger] paths@[i] == remaining@[i-cursor] by {}; }
    let skip = skip?;
    let start = cursor + skip;
    let field = &paths[start..];
    let end = start + crate::bytes::first(field, separator);
    proof! { assert forall|i:int| start <= i < paths.len() implies #[trigger] paths@[i] == field@[i-start] by {}; }
    Some((start, end))
}

// GNU uses the invocation working directory for every include. The leading
// '@' is structural only when followed by at least one path byte.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        Some(path) => word.len() > 1 && word@[0] == b'@' && path@ == word@.skip(1),
        None => word.len() <= 1 || word@[0] != b'@',
    },
))]
pub(super) fn gnu_include(word: &[u8]) -> Option<&[u8]> {
    if word.len() > 1 && word[0] == b'@' {
        Some(&word[1..])
    } else {
        None
    }
}

// The same first-word decision that the built-in GNU Syntax returns to the walker.
#[cfg_attr(verus_keep_ghost, verus_spec(group =>
    requires words.len() > 0,
    ensures group.words == 1, {
        let word = words@[0]@;
        if word.len() > 1 && word[0] == b'@' {
            &&& group.kind matches super::option::Kind::Files { paths, separator } &&
                separator is None && paths@ == word.skip(1)
            &&& group.prefix@ == seq![b'@']
        } else {
            &&& group.kind matches super::option::Kind::Word(w) && w@ == word
            &&& group.prefix@.len() == 0
        }
    },
))]
pub(super) fn gnu_group(words: &[Vec<u8>]) -> super::option::Group<'_, &[u8]> {
    use super::option::{Group, Kind};
    let word = words[0].as_slice();
    let (prefix, kind) = match gnu_include(word) {
        Some(paths) => (
            &word[..1],
            Kind::Files {
                paths,
                separator: None,
            },
        ),
        None => (&word[..0], Kind::Word(word)),
    };
    Group {
        words: 1,
        prefix,
        kind,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == !word@.contains(0),))]
pub(super) fn nul_free(word: &[u8]) -> bool {
    !word.contains(&0)
}
