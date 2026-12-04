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
    /// Replace an original-input interval in the full value after earlier ordered edits.
    #[verifier::opaque]
    pub open spec fn splice(original_len: nat, value: Seq<u8>, start: int, end: int, bytes: Seq<u8>) -> Seq<u8> {
        let delta = value.len() as int - original_len as int;
        value.take(start + delta) + bytes + value.skip(end + delta)
    }

    impl<'a> ByteEdits<'a> {
        #[verifier::type_invariant]
        spec fn bounds(&self) -> bool {
            self.copied_until.unwrap_or(0) <= self.input@.len()
        }

        pub closed spec fn original(&self) -> Seq<u8> { self.input@ }
        /// The entire current byte string, including the untouched suffix.
        pub closed spec fn value(&self) -> Seq<u8> {
            self.output@ + self.input@.skip(self.copied_until.unwrap_or(0) as int)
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
            result.value() == input@,
            result.cursor() is None,
    ))]
    pub const fn new(input: &'a [u8]) -> Self {
        proof! { assert(Seq::<u8>::empty() + input@.skip(0) =~= input@); }
        Self {
            input,
            output: Vec::new(),
            copied_until: None,
        }
    }

    /// Replace a range in the original input. An empty range inserts bytes.
    /// Earlier edits shift its position in the result by the total change in
    /// length so far. Insertions at the same position appear in call order.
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
            final(self).cursor() == Some(range.into_spec().end),
            final(self).value().len() == old(self).value().len() + replacement@.len()
                - (range.into_spec().end as int - range.into_spec().start as int),
            final(self).value() == splice(old(self).original().len(), old(self).value(),
                range.into_spec().start as int, range.into_spec().end as int, replacement@),
    ))]
    pub fn replace<R: Into<Range<usize>>>(&mut self, range: R, replacement: &[u8]) {
        let range = range.into();
        let start = self.copied_until.unwrap_or(0);
        assert!(start <= range.start && range.start <= range.end && range.end <= self.input.len());
        proof! {
            reveal(splice);
            use_type_invariant(&*self);
            let delta = self.value().len() as int - self.original().len() as int;
            assert(self.value().take(range.start as int + delta) =~=
                self.output@ + self.input@.subrange(start as int, range.start as int));
            assert(self.value().skip(range.end as int + delta) =~= self.input@.skip(range.end as int));
        }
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
            Some(_) => result matches Some(bytes) && bytes@ == self.value(),
        },
    ))]
    pub fn finish(mut self) -> Option<Vec<u8>> {
        proof! { use_type_invariant(&self); }
        self.output
            .extend_from_slice(&self.input[self.copied_until?..]);
        Some(self.output)
    }
}
