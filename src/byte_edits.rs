use std::ops::Range;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::convert::IntoSpec};

/// Assemble a byte string from ordered edits to the original input.
#[must_use = "apply edits and use the bytes returned by finish"]
pub struct ByteEdits<'a> {
    input: &'a [u8],
    output: Vec<u8>,
    copied_until: Option<usize>,
}

verus! {
    impl<'a> ByteEdits<'a> {
        #[verifier::type_invariant]
        spec fn bounds(&self) -> bool {
            self.copied_until.unwrap_or(0) <= self.input@.len()
        }

        pub closed spec fn original(&self) -> Seq<u8> { self.input@ }
        pub closed spec fn rendered(&self) -> Seq<u8> { self.output@ }
        /// Signed change in the eventual output length from edits accepted so far.
        pub closed spec fn length_change(&self) -> int {
            self.output@.len() as int - self.copied_until.unwrap_or(0) as int
        }
        pub closed spec fn cursor(&self) -> Option<usize> { self.copied_until }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> ByteEdits<'a> {
    /// Start collecting edits to the given original bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures
            result.original() == input@,
            result.rendered() == Seq::<u8>::empty(),
            result.cursor() is None,
            result.length_change() == 0,
    ))]
    pub const fn new(input: &'a [u8]) -> Self {
        Self {
            input,
            output: Vec::new(),
            copied_until: None,
        }
    }

    /// Replace a range in the original input. An empty range inserts bytes.
    ///
    /// # Panics
    /// Panics if the range is out of bounds, reversed, or starts before the
    /// end of the previous edit.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            R::obeys_into_spec(),
            old(self).cursor().unwrap_or(0) <= range.into_spec().start,
            range.into_spec().start <= range.into_spec().end <= old(self).original().len(),
        ensures
            final(self).original() == old(self).original(),
            final(self).length_change() == old(self).length_change() + replacement@.len() as int
                - (range.into_spec().end as int - range.into_spec().start as int),
            final(self).cursor() == Some(range.into_spec().end),
            final(self).rendered() == old(self).rendered()
                + old(self).original().subrange(old(self).cursor().unwrap_or(0) as int, range.into_spec().start as int)
                + replacement@,
    ))]
    pub fn replace<R: Into<Range<usize>>>(&mut self, range: R, replacement: &[u8]) {
        let range = range.into();
        let start = self.copied_until.unwrap_or(0);
        assert!(start <= range.start && range.start <= range.end && range.end <= self.input.len());
        self.output
            .extend_from_slice(&self.input[start..range.start]);
        self.output.extend_from_slice(replacement);
        self.copied_until = Some(range.end);
    }

    /// Return the edited bytes, or `None` if no edits were made.
    /// The output length is the input length minus all removed bytes plus all inserted bytes.
    #[must_use = "finish returns the edited bytes without changing the original input"]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures match self.cursor() {
            None => result is None,
            Some(end) => result matches Some(bytes) && bytes@.len() == self.original().len() + self.length_change()
                && bytes@ == self.rendered() + self.original().subrange(end as int, self.original().len() as int),
        },
    ))]
    pub fn finish(mut self) -> Option<Vec<u8>> {
        proof! { use_type_invariant(&self); }
        self.output
            .extend_from_slice(&self.input[self.copied_until?..]);
        Some(self.output)
    }
}
