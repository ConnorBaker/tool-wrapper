use super::bounds::{gnu_group, gnu_include};
use super::{Group, Syntax};
use crate::process::{Argument, Arguments};
use crate::quoting::{double_quoted_lines, split_gnu};
use std::ffi::CStr;
use std::io;

/// GNU libiberty-style `@file` arguments as used by GNU ar and GCC.
///
/// Ambiguous escape sequences produce an inspection error. Libiberty versions differ
/// in how they interpret backslashes inside quotes and before a newline.
pub struct Gnu;

impl Syntax for Gnu {
    type Word<'a> = &'a [u8];

    const STAGED_NAME: &'static CStr = c"gnu-response";

    fn next<'a>(&self, words: &'a [Argument]) -> io::Result<Group<'a, Self::Word<'a>>> {
        Ok(gnu_group(words))
    }

    fn decode(&self, contents: &[u8]) -> io::Result<Arguments> {
        split_gnu(contents).ok_or_else(invalid_input)
    }

    fn encode(&self, words: &[Argument]) -> Vec<u8> {
        double_quoted_lines(words)
    }

    fn validate_replacement(&self, word: &[u8]) -> io::Result<()> {
        if gnu_include(word).is_some() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "GNU replacement would be expanded as a response file",
            ));
        }
        Ok(())
    }
}

fn invalid_input() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "unsupported GNU response-file quoting",
    )
}
