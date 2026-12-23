use super::bounds::{
    GNU_QUOTING_ERROR, GNU_REPLACEMENT_ERROR, GNU_STAGED_NAME, gnu_group, gnu_include, invalid_data,
};
use super::{Group, Syntax};
use crate::quoting::{double_quoted_lines, split_gnu};
use std::ffi::CStr;
use std::io;
use std::path::Path;
#[cfg(verus_keep_ghost)]
use {
    super::{IncludeField, bounds, lexer},
    vstd::prelude::*,
};

// Cargo inherits these methods from Syntax. Verus needs their bodies on
// the concrete grammar because custom grammars supply their own laws.
macro_rules! defaults {
    () => {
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

        /// Expand any file-local syntax before inspection and potential relocation.
        /// With `FILE_RELATIVE` enabled, `source` is an absolute path.
        ///
        /// # Errors
        /// Returns an error if file-local syntax cannot be interpreted or relocated.
        fn prepare_file(&self, _source: &Path, _words: &mut [Vec<u8>]) -> io::Result<()> {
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
    };
}
#[cfg(not(verus_keep_ghost))]
pub(super) use defaults;

/// GNU libiberty-style `@file` arguments as used by GNU ar and GCC.
///
/// Ambiguous escape sequences produce an inspection error. Libiberty versions differ
/// in how they interpret backslashes inside quotes and before a newline.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Gnu;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Syntax for Gnu {
    #[cfg(not(verus_keep_ghost))]
    type Word<'a> = &'a [u8];

    #[cfg(not(verus_keep_ghost))]
    const STAGED_NAME: &'static CStr = GNU_STAGED_NAME;
    #[cfg(verus_keep_ghost)]
    fn staged_name() -> &'static CStr {
        GNU_STAGED_NAME
    }

    const FILE_RELATIVE: bool = false;
    verus! { proof fn gnu_base() {} }

    fn next<'a>(
        &self,
        words: &'a [Vec<u8>],
        _source: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>> {
        Ok(gnu_group(words))
    }

    fn decode(&self, contents: &[u8]) -> io::Result<Vec<Vec<u8>>> {
        match split_gnu(contents) {
            Some(words) => {
                proof! { lexer::accepted(contents, words); }
                Ok(words)
            }
            None => Err(invalid_data(GNU_QUOTING_ERROR)),
        }
    }

    #[cfg(verus_keep_ghost)]
    defaults!();

    fn encode(&self, words: &[Vec<u8>]) -> Vec<u8> {
        double_quoted_lines(words)
    }

    fn validate_replacement(&self, word: &[u8]) -> io::Result<()> {
        if gnu_include(word).is_some() {
            return Err(invalid_data(GNU_REPLACEMENT_ERROR));
        }
        Ok(())
    }
}
