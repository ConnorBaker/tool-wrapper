#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

/// One filename returned by a response-list grammar, in original operand coordinates.
#[derive(Debug)]
pub struct IncludeField {
    /// Source bytes to replace if the resolved filename changes.
    pub span: std::ops::Range<usize>,
    /// Offset where the parser resumes after visiting this file.
    pub next: usize,
    /// The filename to open. `None` borrows the raw bytes at `span`.
    pub decoded: Option<Vec<u8>>,
}

verus! {
    impl IncludeField {
        pub open spec fn valid(self, cursor: int, len: nat) -> bool {
            cursor <= self.span.start < self.span.end <= self.next <= len
        }
        pub(super) open spec fn filename(self, input: Seq<u8>) -> Seq<u8> {
            match self.decoded { Some(v) => v@, None => input.subrange(self.span.start as int, self.span.end as int) }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl IncludeField {
    /// Take the next maximal nonempty run between separators. Without a
    /// separator, the whole remaining operand is one filename.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        r matches Some(f) ==> f.valid(cursor as int, input@.len()) && f.decoded is None
            && f.next == f.span.end && field_range(input@, separator, cursor as int, f.span.start as int, f.span.end as int),
        r is None ==> forall|i:int| cursor <= i < input.len() ==> Some(#[trigger] input@[i]) == separator,
        separator is None && cursor < input.len() ==> (r matches Some(f) && f.span.start == cursor && f.next == input.len()),
    ))]
    pub fn plain(input: &[u8], separator: Option<u8>, cursor: usize) -> Option<Self> {
        if cursor >= input.len() {
            return None;
        }
        let Some(separator) = separator else {
            return Some(Self {
                span: cursor..input.len(),
                next: input.len(),
                decoded: None,
            });
        };
        let remaining = &input[cursor..];
        let skip = remaining.iter().position({
            #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == (*b != separator),))]
            |b: &u8| *b != separator
        });
        proof! { assert forall|i:int| cursor <= i < input.len() implies #[trigger] input@[i] == remaining@[i-cursor] by {}; }
        let start = cursor + skip?;
        let field = &input[start..];
        let end = start + crate::bytes::first(field, separator);
        proof! { assert forall|i:int| start <= i < input.len() implies #[trigger] input@[i] == field@[i-start] by {}; }
        Some(Self {
            span: start..end,
            next: end,
            decoded: None,
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.valid(cursor as int, len as nat),))]
    pub(super) fn in_bounds(&self, cursor: usize, len: usize) -> bool {
        cursor <= self.span.start
            && self.span.start < self.span.end
            && self.span.end <= self.next
            && self.next <= len
    }
}

verus! {
    pub open spec fn field_range(bytes: Seq<u8>, sep: Option<u8>, cursor: int, start: int, end: int) -> bool {
        &&& cursor <= start < end <= bytes.len()
        &&& forall|k: int| cursor <= k < start ==> Some(#[trigger] bytes[k]) == sep
        &&& forall|k: int| start <= k < end ==> Some(#[trigger] bytes[k]) != sep
        &&& end < bytes.len() ==> Some(bytes[end]) == sep
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == if path.len() == 0 || (separator matches Some(b) && path@.contains(b)) { None } else { Some(path) },
))]
pub(super) fn encode_plain(path: Vec<u8>, separator: Option<u8>) -> Option<Vec<u8>> {
    if path.is_empty() || matches!(separator, Some(b) if path.contains(&b)) {
        None
    } else {
        Some(path)
    }
}

verus! {
    // The default spelling denotes exactly one filename when replayed.
    fn plain_roundtrip(path:Vec<u8>, separator:Option<u8>) {
        let ghost expected = path@;
        if let Some(bytes) = encode_plain(path,separator) {
            let first = IncludeField::plain(&bytes,separator,0);
            assert forall|i:int| 0 <= i < bytes.len() implies Some(#[trigger] bytes@[i]) != separator by {
                if let Some(b) = separator { assert(bytes@[i] == b ==> bytes@.contains(b)); }
            }
            assert(first matches Some(f) && f.span.start == 0 && f.next == bytes.len() && f.filename(bytes@) =~= expected) by {
                assert(bytes@.subrange(0,bytes.len() as int) =~= expected);
                if let Some(f) = first {
                    if f.span.start > 0 { assert(Some(bytes@[0]) == separator); }
                    if f.span.end < bytes.len() { assert(Some(bytes@[f.span.end as int]) == separator); }
                } else { assert(Some(bytes@[0]) == separator); }
            }
            let last = IncludeField::plain(&bytes,separator,bytes.len());
            assert(last is None);
        }
    }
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
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures !r,))]
pub(super) const fn gnu_file_relative() -> bool {
    false
}
#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    crate::installed_open::label(GNU_STAGED_NAME) == b"gnu-response"@,
))]
pub(super) const GNU_STAGED_NAME: &std::ffi::CStr = {
    let bytes = b"gnu-response\0";
    proof! {
        reveal_byteslit(b"gnu-response\0");
        reveal_byteslit(b"gnu-response");
        assert(bytes@.drop_last() =~= b"gnu-response"@);
    }
    match std::ffi::CStr::from_bytes_with_nul(bytes) {
        Ok(name) => name,
        Err(_) => panic!("invalid staging name"),
    }
};
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures crate::response_diagnostic::literal(r,std::io::ErrorKind::InvalidData,true,text.spec_bytes()),
))]
pub(super) fn invalid_data(text: &'static str) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, text)
}

pub(super) const GNU_QUOTING_ERROR: &str = "unsupported GNU response-file quoting";
pub(super) const GNU_REPLACEMENT_ERROR: &str =
    "GNU replacement would be expanded as a response file";
