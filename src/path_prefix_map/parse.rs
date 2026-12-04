//! Decode the ordered rules in BUILD_PATH_PREFIX_MAP without converting path bytes to text.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Rule = (Vec<u8>, Vec<u8>);

verus! {
    type Pair = (Seq<u8>, Seq<u8>);
    spec fn values(rules: Seq<Rule>) -> Seq<Pair> { rules.map_values(|r: Rule| (r.0@, r.1@)) }
    spec fn control(b: u8) -> bool { b == b'%' || b == b':' || b == b'=' }
    spec fn span(raw: Seq<u8>) -> nat {
        raw.map_values(|b: u8| control(b)).index_of_first(true).unwrap_or(raw.len() as int) as nat
    }
    spec fn escape(b: u8) -> Option<u8> {
        match b { b'#' => Some(b'%'), b'+' => Some(b'='), b'.' => Some(b':'), _ => None }
    }
    spec fn field(raw: Seq<u8>, out: Seq<u8>) -> Option<Pair>
        decreases raw.len(),
    {
        let n = span(raw) as int;
        let plain = out + raw.take(n);
        let rest = raw.skip(n);
        if n >= raw.len() || rest[0] != b'%' { Some((plain, rest)) }
        else if rest.len() < 2 { None }
        else {
            match escape(rest[1]) {
                Some(byte) => field(rest.skip(2), plain.push(byte)),
                None => None,
            }
        }
    }

    spec fn rules(raw: Seq<u8>, out: Seq<Pair>) -> Option<Seq<Pair>>
        decreases raw.len(),
    {
        if raw.len() == 0 { Some(out) }
        else if raw[0] == b':' { rules(raw.skip(1), out) }
        else {
            match field(raw, Seq::empty()) {
                Some((target, sep)) if sep.len() > 0 && sep[0] == b'=' => match field(sep.skip(1), Seq::empty()) {
                    Some((source, tail)) if tail.len() == 0 => Some(out.push((target, source))),
                    Some((source, tail)) if tail[0] == b':' && tail.len() <= raw.len() =>
                        rules(tail.skip(1), out.push((target, source))),
                    _ => None,
                },
                _ => None,
            }
        }
    }

    pub(super) closed spec fn decoded(input: Seq<u8>) -> Option<Seq<Pair>> { rules(input, Seq::empty()) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Some((value, tail)) => field(input@, Seq::empty()) == Some((value@, tail@)) && tail.len() <= input.len(),
        _ => field(input@, Seq::empty()) is None,
    },
))]
fn next_field(input: &[u8]) -> Option<(Vec<u8>, &[u8])> {
    let mut raw = input;
    let mut out = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant field(input@, Seq::empty()) == field(raw@, out@), raw.len() <= input.len(),
        decreases raw.len(),
    ))]
    loop {
        let found = raw.iter().position({
            #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == control(*b),))]
            |b: &u8| matches!(b, b'%' | b':' | b'=')
        });
        let n = found.unwrap_or(raw.len());
        proof! {
            let flags = raw@.map_values(|b: u8| control(b));
            flags.index_of_first_ensures(true);
            if let Some(i) = found {
                let k = span(raw@);
                if k < i { assert(!control(raw@[k as int])); }
                if i < k { assert(flags[i as int]); }
            }
            assert(n == span(raw@));
        }
        proof_decl! { let ghost before = out@; let ghost orig = raw@; }
        out.extend_from_slice(&raw[..n]);
        raw = &raw[n..];
        proof! { assert(out@ =~= before + orig.take(n as int)); assert(raw@ =~= orig.skip(n as int)); }
        if raw.first() != Some(&b'%') {
            return Some((out, raw));
        }
        out.push(match raw.get(1)? {
            b'#' => b'%',
            b'+' => b'=',
            b'.' => b':',
            _ => return None,
        });
        raw = &raw[2..];
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures decoded(input@) == match r { Some(rs) => Some(rs@.map_values(|r: Rule| (r.0@, r.1@))), _ => None },
))]
pub(super) fn parse(input: &[u8]) -> Option<Vec<Rule>> {
    let mut raw = input;
    let mut out = Vec::new();
    proof! { assert(values(out@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant decoded(input@) == rules(raw@, values(out@)),
        decreases raw.len(),
    ))]
    while !raw.is_empty() {
        if raw[0] == b':' {
            raw = &raw[1..];
            continue;
        }
        let (target, remaining) = next_field(raw)?;
        if remaining.first() != Some(&b'=') {
            return None;
        }
        let (source, remaining) = next_field(&remaining[1..])?;
        proof_decl! { let ghost previous = values(out@); }
        out.push((target, source));
        proof! { assert(values(out@) =~= previous.push((target@, source@))); }
        match remaining.first() {
            None => return Some(out),
            Some(b':') => raw = &remaining[1..],
            _ => return None,
        }
    }
    Some(out)
}
