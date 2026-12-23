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
        pub open spec fn pending(&self) -> Option<Seq<u8>> {
            if self.cursor() is Some { Some(self.value()) } else { None }
        }

        pub open spec fn ordered(&self, range: Range<usize>) -> bool {
            self.cursor().unwrap_or(0) <= range.start <= range.end <= self.original().len()
        }

        pub open spec fn applied(before: &Self, after: &Self, range: Range<usize>, replacement: Seq<u8>) -> bool {
            &&& after.original() == before.original()
            &&& after.cursor() == Some(range.end)
            &&& after.value().len() == before.value().len() + replacement.len() - (range.end as int - range.start as int)
            &&& after.value() == splice(before.original().len(), before.value(), range.start as int, range.end as int, replacement)
        }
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
    /// end of the previous edit. A rejected range leaves the builder
    /// unchanged after conversion.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires R::obeys_into_spec(), old(self).ordered(range.into_spec()),
        ensures Self::applied(old(self), final(self), range.into_spec(), replacement@),
    ))]
    pub fn replace<R: Into<Range<usize>>>(&mut self, range: R, replacement: &[u8]) {
        ::core::assert!(
            self.replace_checked(range, replacement),
            "byte edit range must be ordered and within the original input"
        );
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(applied =>
        requires R::obeys_into_spec(),
        ensures applied == old(self).ordered(range.into_spec()),
            if applied { Self::applied(old(self), final(self), range.into_spec(), replacement@) }
            else { *final(self) == *old(self) },
    ))]
    fn replace_checked<R: Into<Range<usize>>>(&mut self, range: R, replacement: &[u8]) -> bool {
        let range = range.into();
        let start = self.copied_until.unwrap_or(0);
        if !(start <= range.start && range.start <= range.end && range.end <= self.input.len()) {
            return false;
        }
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
        proof! {
            reveal(splice);
            assert(self.value() =~= splice(old(self).original().len(), old(self).value(), range.start as int, range.end as int, replacement@));
        }
        true
    }

    /// Return the edited bytes, or `None` if no edits were made.
    /// The output length is the input length minus all removed bytes plus all inserted bytes.
    #[must_use = "finish returns the edited bytes without changing the original input"]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures match result { Some(bytes) => Some(bytes@), None => None } == self.pending(),
    ))]
    pub fn finish(mut self) -> Option<Vec<u8>> {
        proof! { use_type_invariant(&self); }
        self.output
            .extend_from_slice(&self.input[self.copied_until?..]);
        Some(self.output)
    }
}

#[cfg(test)]
#[test]
fn rejected_edits_panic_before_mutating_the_builder() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    for (start, end) in [(6, 7), (5, 4), (3, 5)] {
        let mut edits = ByteEdits::new(b"abcdef");
        edits.replace(2..4, b"X");
        assert!(catch_unwind(AssertUnwindSafe(|| edits.replace(start..end, b"Y"))).is_err());
        assert_eq!(edits.finish().as_deref(), Some(b"abXef".as_slice()));
    }
}
