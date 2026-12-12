//! GNU response tokens before recursive @file lookup. The independent machine follows
//! expand-response-params.c in nixpkgs 885ba4d038f1, under its default C locale.
//! It also emits a final partial token on malformed input. The correspondence is
//! one-way because the wrapper deliberately rejects ambiguous escapes and unfinished words.
use super::words;
use vstd::prelude::*;

verus! {
    enum Mode { Gap, Word, Single, Double, WordEscape, SingleEscape, DoubleEscape }
    use Mode::*;

    struct Lexer { mode: Mode, token: Seq<u8>, tokens: Seq<Seq<u8>> }

    spec fn advance(mode: Mode, b: u8) -> Mode {
        match mode {
            WordEscape => Word,
            SingleEscape => Single,
            DoubleEscape => Double,
            Single => if b == b'\'' { Word } else if b == b'\\' { SingleEscape } else { Single },
            Double => if b == b'"' { Word } else if b == b'\\' { DoubleEscape } else { Double },
            Gap | Word => match b {
                9..=13 | 32 => Gap,
                b'\'' => Single,
                b'"' => Double,
                b'\\' => WordEscape,
                _ => Word,
            },
        }
    }

    spec fn read(s: Lexer, b: u8) -> Lexer {
        let mode = advance(s.mode, b);
        if s.mode == Word && mode == Gap {
            Lexer { mode, token: Seq::empty(), tokens: s.tokens.push(s.token) }
        } else {
            let escaped = s.mode == WordEscape || s.mode == SingleEscape || s.mode == DoubleEscape;
            let keep = if s.mode == Gap { mode == Word } else { mode == s.mode };
            Lexer { mode, token: if escaped || keep { s.token.push(b) } else { s.token }, ..s }
        }
    }

    spec fn scan(input: Seq<u8>) -> Lexer
        decreases input.len(),
    {
        if input.len() == 0 { Lexer { mode: Gap, token: Seq::empty(), tokens: Seq::empty() } }
        else { read(scan(input.drop_last()), input.last()) }
    }

    pub(crate) closed spec fn tokens(input: Seq<u8>) -> Seq<Seq<u8>> {
        let s = scan(input);
        if s.mode == Gap { s.tokens } else { s.tokens.push(s.token) }
    }

    spec fn agrees(v: Lexer, s: words::State) -> bool {
        &&& v.token == s.word && v.tokens == s.words
        &&& !s.present ==> s.word == Seq::<u8>::empty()
        &&& s.quote is Some ==> s.present
        &&& match s.quote {
            Some(q) => if q == b'\'' { v.mode == if s.escaped { SingleEscape } else { Single } }
                       else { q == b'"' && v.mode == if s.escaped { DoubleEscape } else { Double } },
            None => v.mode == if s.escaped { WordEscape } else if s.present { Word } else { Gap },
        }
    }

    proof fn step(v: Lexer, s: words::State, b: u8)
        requires agrees(v, s),
        ensures words::step(s, b) matches Some(next) ==> agrees(read(v, b), next),
    {
        assert(words::GNU_SEPARATORS@ =~= seq![32u8, 9, 10, 11, 12, 13]);
        assert(words::GNU_SEPARATORS@.contains(b) == (b == 32 || 9 <= b <= 13));
        assert(seq![b'\'', b'"'].contains(b) == (b == b'\'' || b == b'"'));
    }

    proof fn prefixes(input: Seq<u8>)
        ensures words::parse(words::initial(Seq::empty()), input) matches Some(s) ==> agrees(scan(input), s),
            !input.contains(0) ==> !scan(input).token.contains(0) &&
                forall|i:int| 0 <= i < scan(input).tokens.len() ==> !(#[trigger] scan(input).tokens[i]).contains(0),
        decreases input.len(),
    {
        if input.len() > 0 {
            broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
            let before = input.drop_last();
            let b = input.last();
            prefixes(before);
            let start = words::initial(Seq::empty());
            assert(before.push(b) =~= input);
            words::appended(start, before, b);
            if let Some(s) = words::parse(start, before) {
                step(scan(before), s, b);
            }
        }
    }

    pub(crate) open spec fn decoded(input: Seq<u8>, argv: Seq<Seq<u8>>) -> bool {
        super::gnu_decode(input) == Some(argv)
    }

    pub(crate) proof fn decoded_tokens(input: Seq<u8>, argv: Seq<Seq<u8>>)
        requires decoded(input, argv),
        ensures tokens(input) == argv,
            forall|i:int| 0 <= i < argv.len() ==> !(#[trigger] argv[i]).contains(0),
    {
        prefixes(input);
    }

    pub(crate) proof fn encoded_tokens(input: Seq<u8>, argv: Seq<Seq<u8>>)
        requires super::gnu_represents(input, argv),
        ensures tokens(input) == argv,
    {
        decoded_tokens(input, argv);
    }

    /// A successful return of the production GNU lexer has exactly the vendor tokens.
    pub(crate) proof fn accepted(input: &[u8], result: Vec<Vec<u8>>)
        requires super::split_gnu.ensures((input,), Some(result)),
        ensures decoded(input@, super::word_bytes(result@)), super::word_bytes(result@) == tokens(input@),
    {
        decoded_tokens(input@, super::word_bytes(result@));
    }
}
