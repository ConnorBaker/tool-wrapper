//! Byte-oriented quoting primitives for argument files and text formats.

#[cfg(verus_keep_ghost)]
#[path = "../proof/response/tujob_gnu.rs"]
pub(crate) mod tujob_gnu;
#[path = "quoting/words.rs"]
mod words;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use words::{State, initial, parse};

verus! {
    pub open spec fn word_bytes(words: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
        words.map_values(|w:Vec<u8>| w@)
    }

    /// Total argument payload, excluding separators and the Vec headers.
    pub open spec fn payload(argv: Seq<Seq<u8>>) -> nat {
        argv.fold_left(0nat, |n:nat, word:Seq<u8>| n + word.len())
    }

    pub open spec fn escape_count(word: Seq<u8>) -> nat {
        word.fold_left(0nat, |n:nat, b:u8| n + (if b == b'\\' || b == b'"' { 1nat } else { 0nat }))
    }

    pub open spec fn escaped_payload(word: Seq<u8>) -> Seq<u8> {
        word.fold_left(Seq::<u8>::empty(), |out:Seq<u8>, b:u8|
            if b == b'\\' || b == b'"' { out.push(b'\\').push(b) } else { out.push(b) })
    }

    pub open spec fn encoded_lines(argv: Seq<Seq<u8>>) -> Seq<u8> {
        argv.fold_left(Seq::<u8>::empty(), |out:Seq<u8>, word:Seq<u8>|
            (out.push(b'"') + escaped_payload(word)).push(b'"').push(b'\n'))
    }

    pub open spec fn line_bytes(argv: Seq<Seq<u8>>) -> nat {
        argv.fold_left(0nat, |n:nat, w:Seq<u8>| n + w.len() + escape_count(w) + 3)
    }

    pub open spec fn split_size(input: Seq<u8>, result: Option<Vec<Vec<u8>>>) -> bool {
        result matches Some(words) ==> {
            let bytes = payload(word_bytes(words@));
            &&& bytes <= input.len()
            &&& bytes + words@.len() <= input.len() + 1
            &&& 2 * words@.len() <= input.len() + 1
        }
    }

    pub open spec fn split_bytes(result: Option<Vec<Vec<u8>>>) -> Option<Seq<Seq<u8>>> {
        match result { Some(ws) => Some(word_bytes(ws@)), None => None }
    }

    pub open spec fn gnu_decode(bytes: Seq<u8>) -> Option<Seq<Seq<u8>>> {
        if bytes.contains(0) { None } else { words::finished(parse(initial(Seq::empty()),bytes)) }
    }

    pub open spec fn gnu_represents(bytes: Seq<u8>, argv: Seq<Seq<u8>>) -> bool {
        !bytes.contains(0) && parse(initial(Seq::empty()), bytes) == Some(initial(argv))
    }
}

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures split_size(input@,result), split_bytes(result) == gnu_decode(input@),
))]
pub(crate) fn split_gnu(input: &[u8]) -> Option<Vec<Vec<u8>>> {
    if input.contains(&0) {
        return None;
    }
    #[expect(
        clippy::byte_char_slices,
        reason = "Verus needs the two individual byte values"
    )]
    let quotes = [b'\'', b'"'];
    proof! { assert(!input@.contains(0)); assert(quotes@ =~= seq![b'\'', b'"']); }
    words::split(input, &words::GNU_SEPARATORS, &quotes, &mut (), {
        #[cfg_attr(verus_keep_ghost, verus_spec(r: Escape => ensures r == words::gnu_escape(q,b),))]
        |_: &mut (), q: Option<u8>, b: u8| match (q, b) {
            (_, b'\n') | (Some(b'\''), _) => Escape::Reject,
            (Some(b'"'), byte) if !matches!(byte, b'\\' | b'"' | b'$' | b'`') => Escape::Reject,
            _ => Escape::Keep,
        }
    })
}

/// What an escape means in the caller's grammar.
pub enum Escape {
    /// Include the escaped byte in the word.
    Keep,
    /// Omit the escaped byte and mark the word as present. A standalone
    /// escape with this outcome produces an empty word.
    Drop,
    /// Fail to decode the word.
    Reject,
}

/// Split at the supplied separator bytes outside quotes. A quoted separator is
/// literal. Backslash and quote handling take precedence when the sets overlap.
///
/// Backslash consumes the next byte, including inside quotes. For each such
/// byte, the borrowed handler receives the active quote and byte exactly once
/// in input order. The caller retains its updated state even on failure.
/// A rejected escape stops parsing immediately. An unfinished quote or trailing
/// backslash returns `None` at end of input. On success the total payload is at
/// most the input length, with at most one word for every two input bytes,
/// rounded up. These counts exclude vector capacity and allocator overhead.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|callback:&mut F, q:Option<u8>, b:u8| #[trigger] callback.requires((q,b)),
    ensures split_size(input@,result), exists|decisions: Seq<Escape>, calls: Seq<words::Call>|
        #[trigger] words::observation(input@,separators@,quotes@,decisions,calls,result)
        && #[trigger] callback_trace(*old(escape),calls,*final(escape)),
))]
pub fn split_words<F: FnMut(Option<u8>, u8) -> Escape>(
    input: &[u8],
    separators: &[u8],
    quotes: &[u8],
    escape: &mut F,
) -> Option<Vec<Vec<u8>>> {
    let decide = {
        #[cfg_attr(verus_keep_ghost, verus_spec(a: Escape =>
            requires cb.requires((q,b)), ensures exists|observed:&mut F| #[trigger] observed.ensures((q,b),a)
                && *observed == *old(cb) && *final(observed) == *final(cb),
        ))]
        |cb: &mut F, q: Option<u8>, b: u8| crate::invoke::two(cb, (q, b))
    };
    let result = words::split(input, separators, quotes, escape, decide);
    proof! {
        let logged = |calls:Seq<words::Call>,end:F| callback_trace(*old(escape),calls,end);
        assert forall|cb:&mut F,q:Option<u8>,b:u8,a:Escape,calls:Seq<words::Call>|
            #[trigger] logged(calls,*cb) && #[trigger] decide.ensures((cb,q,b),a)
            implies logged(calls.push((q,b,a)),*final(cb)) by {
            assert(calls.push((q,b,a)).drop_last() =~= calls);
        }
        assert(words::records(decide,*old(escape),logged));
    }
    result
}

verus! {
    #[verifier::prophetic]
    pub open spec fn callback_trace<F: FnMut(Option<u8>,u8)->Escape>(
        initial:F, calls:Seq<words::Call>, end:F,
    ) -> bool
        decreases calls.len(),
    {
        if calls.len() == 0 { initial == end } else {
            let (quote,byte,action) = calls.last();
            exists|callback:&mut F| #[trigger] callback.ensures((quote,byte),action)
                && *final(callback) == end && callback_trace(initial,calls.drop_last(),*callback)
        }
    }
}

/// Append a double-quoted word, escaping backslashes and double quotes.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(text)@ == (old(text)@.push(b'"') + escaped_payload(word@)).push(b'"'),
        final(text)@.len() == old(text)@.len() + word.len() + 2 + escape_count(word@),
        final(text)@.len() <= old(text)@.len() + 2 * word.len() + 2,
        final(text)@.contains(0) == (old(text)@.contains(0) || word@.contains(0)),
        forall|prior: Seq<Seq<u8>>| parse(initial(Seq::empty()),old(text)@) == Some(#[trigger] initial(prior)) ==>
            parse(initial(Seq::empty()),final(text)@) == Some(State {
                words:prior, word:word@, present:true, quote:None, escaped:false }),
))]
pub fn push_double_quoted(text: &mut Vec<u8>, word: &[u8]) {
    proof_decl! { let ghost before = parse(initial(Seq::empty()),text@); }
    proof! { broadcast use words::appended, vstd::seq_lib::lemma_seq_contains_after_push; }
    text.push(b'"');
    proof! { assert(word@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            text@ == old(text)@.push(b'"') + escaped_payload(word@.take(iter.index())),
            text@.len() == old(text)@.len() + iter.index() + 1 + escape_count(word@.take(iter.index())),
            escape_count(word@.take(iter.index())) <= iter.index(),
            text@.contains(0) == (old(text)@.contains(0) || word@.take(iter.index()).contains(0)),
            forall|prior: Seq<Seq<u8>>| before == Some(#[trigger] initial(prior)) ==>
                parse(initial(Seq::empty()),text@) == Some(State {
                    words:prior, word:word@.take(iter.index()), present:true, quote:Some(b'"'), escaped:false }),
    ))]
    for &byte in word {
        proof! {
            broadcast use words::appended, vstd::seq_lib::lemma_seq_contains_after_push;
            assert(word@.take(iter.index()+1) =~= word@.take(iter.index()).push(byte));
            assert(word@.take(iter.index()+1).drop_last() =~= word@.take(iter.index()));
        }
        if matches!(byte, b'\\' | b'"') {
            text.push(b'\\');
        }
        text.push(byte);
        proof! { assert(text@ =~= old(text)@.push(b'"') + escaped_payload(word@.take(iter.index()+1))); }
    }
    proof! { assert(word@.take(word.len() as int) =~= word@); }
    text.push(b'"');
}

/// Encode one escaped, double-quoted word per line. Each word adds three
/// framing bytes (two quotes and a newline), its payload, and one extra byte
/// per double quote or backslash in that payload.
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result@ == encoded_lines(word_bytes(words@)), result@.len() == line_bytes(word_bytes(words@)),
        result@.len() <= 3 * words.len() + 2 * payload(word_bytes(words@)),
        parse(initial(Seq::empty()), result@) == Some(initial(word_bytes(words@))),
        (forall|i:int| 0 <= i < words.len() ==> !(#[trigger] words@[i]@.contains(0))) ==>
            gnu_represents(result@, word_bytes(words@)),
        result@.contains(0) == exists|i:int| 0 <= i < words.len() && #[trigger] words@[i]@.contains(0),
))]
pub fn double_quoted_lines(words: &[Vec<u8>]) -> Vec<u8> {
    proof! { broadcast use words::appended, vstd::seq_lib::lemma_seq_contains_after_push; }
    let mut text = Vec::new();
    proof! { assert(word_bytes(words@).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            text@ == encoded_lines(word_bytes(words@).take(iter.index())),
            text@.len() == line_bytes(word_bytes(words@).take(iter.index())),
            text@.len() <= 3 * iter.index() + 2 * payload(word_bytes(words@).take(iter.index())),
            parse(initial(Seq::empty()),text@) == Some(initial(word_bytes(words@).take(iter.index()))),
            text@.contains(0) == exists|j:int| 0 <= j < iter.index() && #[trigger] words@[j]@.contains(0),
    ))]
    for word in words {
        proof_decl! { let ghost prior = word_bytes(words@).take(iter.index()); }
        proof! { broadcast use words::appended, vstd::seq_lib::lemma_seq_contains_after_push; }
        push_double_quoted(&mut text, word);
        proof! {
            assert(parse(initial(Seq::empty()), text@) == Some(State {
                words:prior,word:word@,present:true,quote:None,escaped:false }));
        }
        text.push(b'\n');
        proof! {
            assert(word_bytes(words@).take(iter.index()+1) =~= prior.push(word@));
            assert(word_bytes(words@).take(iter.index()+1).drop_last() =~= prior);
        }
    }
    proof! { assert(word_bytes(words@).take(words.len() as int) =~= word_bytes(words@)); }
    text
}

#[cfg(test)]
mod tests {
    use super::{Escape, split_words};

    #[test]
    fn rejection_stops_a_stateful_escape_callback() {
        let mut calls = Vec::new();
        let result = split_words(br"\a |b\c| \d \e", b" ", b"|", &mut |quote, byte| {
            calls.push((quote, byte));
            match calls.len() {
                1 => Escape::Keep,
                2 => Escape::Drop,
                _ => Escape::Reject,
            }
        });
        assert!(result.is_none());
        assert_eq!(calls, [(None, b'a'), (Some(b'|'), b'c'), (None, b'd')]);
    }

    #[test]
    fn custom_separators_only_split_unquoted_unescaped_bytes() {
        let result = split_words(b"a\x0bb,\"c,d\"\\,e", b",", b"\"", &mut |_, _| Escape::Keep);
        assert_eq!(result, Some(vec![b"a\x0bb".to_vec(), b"c,d,e".to_vec()]));
    }

    #[test]
    fn dropping_an_escape_preserves_the_argument() {
        let words = split_words(b"a \\\" b\\\"c", b" ", b"\"", &mut |_, _| Escape::Drop);
        assert_eq!(words, Some(vec![b"a".to_vec(), Vec::new(), b"bc".to_vec()]));
    }
}
