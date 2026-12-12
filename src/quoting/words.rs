//! State transitions shared by the public word splitter and the GNU response grammar.

use super::Escape;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Unquoted separators accepted by the GNU response grammar.
#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const GNU_SEPARATORS: [u8; 6] = [b' ', b'\t', b'\n', 11, 12, b'\r'];

verus! {
    pub struct State {
        pub words: Seq<Seq<u8>>,
        pub word: Seq<u8>,
        pub present: bool,
        pub quote: Option<u8>,
        pub escaped: bool,
    }

    pub open spec fn initial(words: Seq<Seq<u8>>) -> State {
        State { words, word: Seq::empty(), present: false, quote: None, escaped: false }
    }

    pub open spec fn gnu_escape(q: Option<u8>, b: u8) -> Escape {
        if b == b'\n' || q == Some(b'\'') || (q == Some(b'"') &&
            b != b'\\' && b != b'"' && b != b'$' && b != b'`') { Escape::Reject } else { Escape::Keep }
    }

    pub open spec fn finish(s: State) -> Seq<Seq<u8>> {
        if s.present { s.words.push(s.word) } else { s.words }
    }

    // GNU includes form feed and vertical tab among its unquoted separators.
    proof fn gnu_separator_bytes(b: u8)
        ensures GNU_SEPARATORS@.contains(b) == (b == 32 || 9 <= b <= 13),
    {
        assert(GNU_SEPARATORS@ =~= seq![32u8, 9, 10, 11, 12, 13]);
    }

    pub open spec fn step(s: State, b: u8) -> Option<State> {
        custom_step(s,b,GNU_SEPARATORS@,seq![b'\'', b'"'],gnu_escape(s.quote,b))
    }

    pub open spec fn custom_step(s: State, b: u8, separators: Seq<u8>, quotes: Seq<u8>, action: Escape) -> Option<State> {
        if s.escaped {
            match action {
                Escape::Reject => None,
                Escape::Drop => Some(State { escaped:false, present:true, ..s }),
                Escape::Keep => Some(State { escaped:false, present:true, word:s.word.push(b), ..s }),
            }
        } else if b == b'\\' {
            Some(State { escaped:true, ..s })
        } else if s.quote == Some(b) {
            Some(State { quote:None, ..s })
        } else if s.quote is None && quotes.contains(b) {
            Some(State { quote:Some(b), present:true, ..s })
        } else if s.quote is None && separators.contains(b) {
            Some(initial(finish(s)))
        } else {
            Some(State { present:true, word:s.word.push(b), ..s })
        }
    }

    pub type Call = (Option<u8>,u8,Escape);

    // Custom grammars supply a decision for each consumed byte. Only an
    // escaped byte calls the policy. GNU's fixed escape rule needs no log.
    pub open spec fn fold(s:State, bytes:Seq<u8>, separators:Seq<u8>, quotes:Seq<u8>, decisions:Option<Seq<Escape>>)
        -> (Option<State>,Seq<Call>)
        decreases bytes.len(),
    {
        if bytes.len() == 0 { (Some(s),Seq::empty()) } else {
            let earlier = match decisions { Some(d) => Some(d.drop_last()), None => None };
            let (prior,calls) = fold(s,bytes.drop_last(),separators,quotes,earlier);
            match prior {
                None => (None,calls),
                Some(last) => {
                    let b = bytes.last();
                    let action = match decisions { Some(d) => d.last(), None => gnu_escape(last.quote,b) };
                    (custom_step(last,b,separators,quotes,action),
                        if decisions is Some && last.escaped { calls.push((last.quote,b,action)) } else { calls })
                },
            }
        }
    }

    pub open spec fn finished(parsed:Option<State>, result:Option<Vec<Vec<u8>>>) -> bool {
        match parsed {
            Some(s) if !s.escaped && s.quote is None =>
                result matches Some(ws) && super::word_bytes(ws@) == finish(s),
            _ => result is None,
        }
    }

    pub open spec fn observation(bytes: Seq<u8>, separators:Seq<u8>, quotes:Seq<u8>, decisions:Seq<Escape>,
        calls:Seq<Call>, result:Option<Vec<Vec<u8>>>) -> bool {
        let (state, events) = fold(initial(Seq::empty()),bytes.take(decisions.len() as int),separators,quotes,Some(decisions));
        &&& decisions.len() <= bytes.len()
        &&& calls == events
        // Stop at the first rejected escape, even though fold absorbs suffixes.
        &&& if state is Some { decisions.len() == bytes.len() } else {
            decisions.len() > 0 && fold(initial(Seq::empty()),bytes.take(decisions.len() - 1),
                separators,quotes,Some(decisions.drop_last())).0 is Some
        }
        &&& finished(state,result)
    }

    pub open spec fn parse(s: State, bytes: Seq<u8>) -> Option<State>
    {
        fold(s,bytes,GNU_SEPARATORS@,seq![b'\'', b'"'],None).0
    }

    pub(super) broadcast proof fn appended(s: State, bytes: Seq<u8>, b: u8)
        ensures #[trigger] parse(s,bytes.push(b)) == match parse(s,bytes) {
            Some(last) => step(last,b), None => None,
        },
    {
        assert(bytes.push(b).drop_last() =~= bytes);
    }

    proof fn rejected(s: State, bytes: Seq<u8>, n: int)
        requires 0 <= n <= bytes.len(), parse(s,bytes.take(n)) is None,
        ensures parse(s,bytes) is None,
        decreases bytes.len() - n,
    {
        if n == bytes.len() { assert(bytes.take(n) =~= bytes); } else {
            assert(bytes.drop_last().take(n) =~= bytes.take(n));
            rejected(s,bytes.drop_last(),n);
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn gnu_policy<S, D: Fn(&mut S,Option<u8>,u8)->Escape>(decide:D, separators:Seq<u8>, quotes:Seq<u8>) -> bool {
        &&& separators == GNU_SEPARATORS@
        &&& quotes == seq![b'\'', b'"']
        &&& forall|state:&mut S,q:Option<u8>,b:u8,a:Escape|
            #[trigger] decide.ensures((state,q,b),a) ==> a == gnu_escape(q,b)
    }

    // Induction over actual callback invocations. A caller can instantiate this
    // with any relation preserved by one observed change to its callback state.
    #[verifier::prophetic]
    pub(super) open spec fn records<S,D: Fn(&mut S, Option<u8>,u8)->Escape>(
        decide:D, initial:S, logged:spec_fn(Seq<Call>,S)->bool,
    ) -> bool {
        &&& logged(Seq::empty(),initial)
        &&& forall|cb:&mut S, q:Option<u8>, b:u8, a:Escape, calls:Seq<Call>|
                #[trigger] logged(calls,*cb) && #[trigger] decide.ensures((cb,q,b),a) ==>
                    logged(calls.push((q,b,a)),*final(cb))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|state:&mut S,q:Option<u8>,b:u8| #[trigger] decide.requires((state,q,b)),
    ensures super::split_size(input@, result), exists|d:Seq<Escape>, calls:Seq<Call>|
        #[trigger] observation(input@,separators@,quotes@,d,calls,result)
        && (forall|logged:spec_fn(Seq<Call>,S)->bool| #[trigger] records(decide,*old(state),logged)
            ==> logged(calls,*final(state))),
        gnu_policy(decide,separators@,quotes@) ==> finished(parse(initial(Seq::empty()),input@),result),
))]
pub(super) fn split<S, D: Fn(&mut S, Option<u8>, u8) -> Escape>(
    input: &[u8],
    separators: &[u8],
    quotes: &[u8],
    state: &mut S,
    decide: D,
) -> Option<Vec<Vec<u8>>> {
    let mut words = Vec::new();
    let mut word = Vec::new();
    let mut present = false;
    let mut quote = None;
    let mut escaped = false;
    proof_decl! {
        let ghost mut decisions = Seq::<Escape>::empty();
        let ghost mut calls = Seq::<Call>::empty();
    }
    proof! {
        assert(input@.take(0) =~= Seq::empty());
        assert(super::word_bytes(words@) =~= Seq::<Seq<u8>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant !present ==> word.len() == 0,
            forall|state:&mut S,q:Option<u8>,b:u8| #[trigger] decide.requires((state,q,b)),
            decisions.len() == iter.index(),
            gnu_policy(decide,separators@,quotes@) ==> parse(initial(Seq::empty()),input@.take(iter.index())) ==
                Some(State {words:super::word_bytes(words@),word:word@,present,quote,escaped}),
            super::payload(super::word_bytes(words@)) + word.len() + words.len() <= iter.index(),
            2 * words.len() + (if present { 1int } else { 0int }) <= iter.index(),
            fold(initial(Seq::empty()),input@.take(iter.index()),separators@,quotes@,Some(decisions)) ==
                (Some(State {words:super::word_bytes(words@),word:word@,present,quote,escaped}),calls),
            forall|logged:spec_fn(Seq<Call>,S)->bool| #[trigger] records(decide,*old(state),logged)
                ==> logged(calls,*state),
    ))]
    for &b in input {
        proof_decl! {
            let ghost i = iter.index()+1;
            let ghost before = State { words:super::word_bytes(words@), word:word@, quote, escaped, present };
        }
        proof! { assert(input@.take(i as int).drop_last() =~= input@.take(i as int-1)); }
        let action = if escaped {
            let action = decide(state, quote, b);
            proof! { calls = calls.push((quote,b,action)); }
            action
        } else {
            Escape::Keep
        };
        proof! {
            assert(decisions.push(action).drop_last() =~= decisions);
            decisions = decisions.push(action);
            if gnu_policy(decide,separators@,quotes@) {
                let prefix = input@.take(i as int-1);
                assert(prefix.push(b) =~= input@.take(i as int));
                appended(initial(Seq::empty()),prefix,b);
            }
            assert(fold(initial(Seq::empty()),input@.take(i as int),separators@,quotes@,Some(decisions))
                == (custom_step(before,b,separators@,quotes@,action),calls));
        }
        if escaped {
            match action {
                Escape::Keep => word.push(b),
                Escape::Drop => (),
                Escape::Reject => {
                    proof! {
                        if gnu_policy(decide,separators@,quotes@) { rejected(initial(Seq::empty()),input@,i as int); }
                        assert(observation(input@,separators@,quotes@,decisions,calls,None));
                    }
                    return None;
                }
            }
            escaped = false;
            present = true;
        } else if b == b'\\' {
            escaped = true;
        } else if quote == Some(b) {
            quote = None;
        } else if quote.is_none() && quotes.contains(&b) {
            present = true;
            quote = Some(b);
        } else if quote.is_none() && separators.contains(&b) {
            if present {
                words.push(word);
                proof! {
                    assert(super::word_bytes(words@) =~= before.words.push(before.word));
                    assert(super::word_bytes(words@).drop_last() =~= before.words);
                }
                word = Vec::new();
            }
            present = false;
        } else {
            word.push(b);
            present = true;
        }
        proof! {
            let next = custom_step(before,b,separators@,quotes@,action)->Some_0;
            assert(next.words == super::word_bytes(words@));
            assert(next.word == word@);
        }
    }
    proof! { assert(input@.take(input.len() as int) =~= input@); }
    if escaped || quote.is_some() {
        proof! { assert(observation(input@,separators@,quotes@,decisions,calls,None)); }
        return None;
    }
    if present {
        proof_decl! { let ghost prior = super::word_bytes(words@);
        let ghost expected = prior.push(word@); }
        words.push(word);
        proof! {
            assert(super::word_bytes(words@) =~= expected);
            assert(expected.drop_last() =~= prior);
        }
    }
    let result = Some(words);
    proof! { assert(observation(input@,separators@,quotes@,decisions,calls,result)); }
    result
}
