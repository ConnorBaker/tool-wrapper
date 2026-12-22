use super::bounds::{
    GNU_QUOTING_ERROR, GNU_REPLACEMENT_ERROR, GNU_STAGED_NAME, gnu_file_relative, gnu_group,
    gnu_include, invalid_data,
};
use super::{Group, Syntax};
use crate::process::{Argument, Arguments};
use crate::quoting::{double_quoted_lines, split_gnu};
use std::ffi::CStr;
use std::io;
use std::path::Path;

/// GNU libiberty-style `@file` arguments as used by GNU ar and GCC.
///
/// Ambiguous escape sequences produce an inspection error. Libiberty versions differ
/// in how they interpret backslashes inside quotes and before a newline.
pub struct Gnu;

impl Syntax for Gnu {
    type Word<'a> = &'a [u8];

    const STAGED_NAME: &'static CStr = GNU_STAGED_NAME;

    const FILE_RELATIVE: bool = gnu_file_relative();

    fn next<'a>(
        &self,
        words: &'a [Argument],
        _: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>> {
        Ok(gnu_group(words))
    }

    fn decode(&self, contents: &[u8]) -> io::Result<Arguments> {
        split_gnu(contents).ok_or_else(|| invalid_data(GNU_QUOTING_ERROR))
    }

    fn encode(&self, words: &[Argument]) -> Vec<u8> {
        double_quoted_lines(words)
    }

    fn validate_replacement(&self, word: &[u8]) -> io::Result<()> {
        if gnu_include(word).is_some() {
            return Err(invalid_data(GNU_REPLACEMENT_ERROR));
        }
        Ok(())
    }
}
