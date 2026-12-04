//! Decode the ordered rules in BUILD_PATH_PREFIX_MAP without converting path bytes to text.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Rule = (Vec<u8>, Vec<u8>);

verus! {
    type Pair = (Seq<u8>, Seq<u8>);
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

    spec fn prefixed(prefix: Seq<Pair>, suffix: Option<Seq<Pair>>) -> Option<Seq<Pair>> {
        match suffix { Some(rs) => Some(prefix + rs), None => None }
    }

    pub(super) closed spec fn decoded(raw: Seq<u8>) -> Option<Seq<Pair>>
        decreases raw.len(),
    {
        if raw.len() == 0 { Some(Seq::empty()) }
        else if raw[0] == b':' { decoded(raw.skip(1)) }
        else {
            match field(raw, Seq::empty()) {
                Some((target, sep)) if sep.len() > 0 && sep[0] == b'=' => match field(sep.skip(1), Seq::empty()) {
                    Some((source, tail)) if tail.len() == 0 => Some(seq![(target, source)]),
                    Some((source, tail)) if tail[0] == b':' && tail.len() <= raw.len() =>
                        prefixed(seq![(target, source)], decoded(tail.skip(1))),
                    _ => None,
                },
                _ => None,
            }
        }
    }

    // Appending a delimiter preserves a field and appends to its unconsumed tail.
    proof fn delimited_field(a: Seq<u8>, tail: Seq<u8>, out: Seq<u8>)
        requires tail.len() > 0, tail[0] == b':',
        ensures field(a+tail,out) == match field(a,out) {
            Some((value,rest)) => Some((value,rest+tail)), None => None,
        },
        decreases a.len(),
    {
        let n = span(a) as int;
        let joined = a+tail;
        let k = span(joined) as int;
        let flags = |s:Seq<u8>| s.map_values(|b:u8| control(b));
        flags(a).index_of_first_ensures(true);
        flags(joined).index_of_first_ensures(true);
        if k < n { assert(flags(a)[k]); }
        if k > n { assert(flags(joined)[n]); }
        assert(k == n);
        let rest = a.skip(n);
        assert(joined.take(n) =~= a.take(n));
        assert(joined.skip(n) =~= rest+tail);
        if rest.len() == 0 { assert((rest+tail)[0] == b':'); }
        if rest.len() == 1 { assert((rest+tail)[1] == b':'); }
        if rest.len() >= 2 && rest[0] == b'%' && escape(rest[1]) is Some {
            assert((rest+tail).skip(2) =~= rest.skip(2)+tail);
            delimited_field(rest.skip(2),tail,(out+a.take(n)).push(escape(rest[1]).unwrap()));
        }
    }

    /// A literal colon composes maps in wire order, including parse failures.
    pub(super) proof fn decoded_join(a: Seq<u8>, b: Seq<u8>)
        ensures decoded(a+seq![b':']+b) == match (decoded(a),decoded(b)) {
            (Some(left),Some(right)) => Some(left+right), _ => None,
        },
        decreases a.len(),
    {
        hide(field);
        let suffix = seq![b':']+b;
        assert(a+seq![b':']+b =~= a+suffix);
        if a.len() == 0 { assert(suffix.skip(1) =~= b); }
        else if a[0] == b':' {
            assert((a+suffix).skip(1) =~= a.skip(1)+seq![b':']+b);
            decoded_join(a.skip(1),b);
        } else {
            delimited_field(a,suffix,Seq::empty());
            if let Some((target,sep)) = field(a,Seq::empty()) {
                if sep.len() > 0 && sep[0] == b'=' {
                    assert((sep+suffix).skip(1) =~= sep.skip(1)+suffix);
                    delimited_field(sep.skip(1),suffix,Seq::empty());
                    if let Some((source,rest)) = field(sep.skip(1),Seq::empty()) {
                        if rest.len() == 0 { assert((rest+suffix).skip(1) =~= b); }
                        if rest.len() > 0 && rest[0] == b':' && rest.len() <= a.len() {
                            assert((rest+suffix).skip(1) =~= rest.skip(1)+seq![b':']+b);
                            decoded_join(rest.skip(1),b);
                        }
                    }
                }
            }
        }
    }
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
    ensures decoded(input@) == match r { Some(rs) => Some(rs.deep_view()), _ => None },
))]
pub(super) fn parse(input: &[u8]) -> Option<Vec<Rule>> {
    let mut raw = input;
    let mut out = Vec::new();
    proof! {
        assert(out.deep_view() =~= Seq::empty());
        if let Some(rs) = decoded(input@) { assert(Seq::empty()+rs =~= rs); }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant decoded(input@) == prefixed(out.deep_view(), decoded(raw@)),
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
        proof_decl! { let ghost before = out; }
        out.push((target, source));
        proof! {
            assert(out.deep_view().last() == (target@,source@));
            assert(out.deep_view() =~= before.deep_view() + seq![(target@, source@)]);
        }
        match remaining.first() {
            None => return Some(out),
            Some(b':') => raw = &remaining[1..],
            _ => return None,
        }
    }
    Some(out)
}
