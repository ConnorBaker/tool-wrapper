//! Select the last applicable byte-prefix rule on a path component boundary.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) open spec fn applies(path: Seq<u8>, source: Seq<u8>) -> bool {
        source.is_prefix_of(path)
        && (source.len() == 0 || source.last() == b'/' || source.len() == path.len()
            || path[source.len() as int] == b'/')
    }

    type Rule = (Seq<u8>, Seq<u8>);
    type Rules = Seq<Rule>;

    pub(super) open spec fn mapped(rules: Rules, path: Seq<u8>) -> Option<Seq<u8>> {
        let hits = rules.filter(|rule: Rule| applies(path, rule.1));
        if hits.len() == 0 { None } else {
            let (target, source) = hits.last();
            Some(target + path.skip(source.len() as int))
        }
    }

    /// Later rules win, even when an earlier matching source is longer.
    pub(super) proof fn mapped_join(a: Rules, b: Rules, path: Seq<u8>)
        ensures mapped(a+b,path) == match mapped(b,path) { None => mapped(a,path), hit => hit },
    {
        Seq::filter_distributes_over_add(a, b, |rule: Rule| applies(path, rule.1));
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result <==> applies(path@, source@),
))]
fn matches(path: &[u8], source: &[u8]) -> bool {
    let n = source.len();
    n <= path.len()
        && (n == 0 || source[n - 1] == b'/' || n == path.len() || path[n] == b'/')
        && path.starts_with(source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures (match result { None => None, Some(value) => Some(value@) }) == mapped(rules.deep_view(),path@),
))]
pub(super) fn remap(rules: &[(Vec<u8>, Vec<u8>)], path: &[u8]) -> Option<Vec<u8>> {
    let mut rules_iter = rules.iter();
    let hit = rules_iter.rfind({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == applies(path@,rule.1@),))]
        |rule: &&(Vec<u8>, Vec<u8>)| matches(path, &rule.1)
    });
    proof! {
        use vstd::std_specs::iter::IteratorSpec;
        let rs = rules.deep_view();
        let predicate = |rule: Rule| applies(path@, rule.1);
        let i = rules_iter.remaining().len() as int;
        let end = if hit is Some { i+1 } else { 0int };
        let suffix = rs.skip(end);
        assert forall|j: int| 0 <= j < suffix.len() implies !predicate(#[trigger] suffix[j]) by {
            assert(rules@[end + j].1@ == suffix[j].1);
        }
        suffix.lemma_all_neg_filter_empty(predicate);
        let prefix = rs.take(end);
        assert(prefix + suffix =~= rs);
        Seq::filter_distributes_over_add(prefix, suffix, predicate);
        if hit is Some {
            assert(prefix =~= rs.take(i).push(rs[i]));
            assert(predicate(rs[i]));
            rs.take(i).lemma_filter_push(rs[i], predicate);
        }
    }
    let (target, source) = hit?;
    let mut value = target.clone();
    value.extend_from_slice(&path[source.len()..]);
    Some(value)
}

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
proof_trait! {
    trait Directories {
        spec {
            type Status;
            type Origin;
            spec fn origin(&self) -> Self::Origin;
            spec fn samples(&self) -> Seq<(Seq<u8>,Self::Status)>;
            spec fn connected(&self) -> bool;
            spec fn identity_of(status: Self::Status) -> Option<crate::file_identity::FileIdentity>;
        }
        fn identity(&mut self, path: &[u8]) -> (id: Option<crate::file_identity::FileIdentity>) {
            requires old(self).connected(),
            ensures final(self).connected(), final(self).origin() == old(self).origin(),
                final(self).samples() ==
                    old(self).samples().push((path@,final(self).samples().last().1)),
                id == Self::identity_of(final(self).samples().last().1),
        }
    }
}

verus! {
    pub(super) open spec fn identities<D: Directories>(samples: Seq<(Seq<u8>,D::Status)>)
        -> Seq<(Seq<u8>,Option<crate::file_identity::FileIdentity>)>
    {
        samples.map_values(|sample: (Seq<u8>,D::Status)| (sample.0,D::identity_of(sample.1)))
    }

    pub(super) open spec fn mapped_directory(
        candidate: Option<Seq<u8>>,
        lookups: Seq<(Seq<u8>,Option<crate::file_identity::FileIdentity>)>,
        returned: Option<Seq<u8>>,
    ) -> bool {
        match candidate {
            Some(path) if path.len() > 0 && path[0] == b'/' => {
                &&& lookups.len() > 0 && lookups[0].0 == (b".")@
                &&& match lookups[0].1 {
                    None => lookups.len() == 1 && returned is None,
                    Some(actual) => lookups.len() == 2 && lookups[1].0 == path
                        && returned == if lookups[1].1 == Some(actual) { Some(path) } else { None },
                }
            }
            _ => lookups.len() == 0 && returned is None,
        }
    }
}

// Compare the observed directory identities before presenting a mapped alias.
#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(dirs).connected(),
    ensures final(dirs).connected(), final(dirs).origin() == old(dirs).origin(),
        old(dirs).samples().is_prefix_of(final(dirs).samples()),
        mapped_directory(mapped(rules.deep_view(),cwd@),
            identities::<D>(final(dirs).samples().skip(old(dirs).samples().len() as int)),
            match result { None => None, Some(path) => Some(path@) }),
))]
pub(super) fn working_directory<D: Directories>(
    rules: &[(Vec<u8>, Vec<u8>)],
    cwd: &[u8],
    dirs: &mut D,
) -> Option<Vec<u8>> {
    let mapped = remap(rules, cwd)?;
    if mapped.first() != Some(&b'/') {
        return None;
    }
    let dot: &[u8] = b".";
    proof! { assert(dot@ =~= (b".")@); }
    proof_decl! { let ghost before = dirs.samples(); }
    let actual = dirs.identity(dot);
    proof! {
        let last = dirs.samples().last();
        assert(dirs.samples().skip(before.len() as int) =~= seq![last]);
        assert(identities::<D>(seq![last]) =~= seq![(dot@,actual)]);
    }
    let actual = actual?;
    proof_decl! { let ghost first = dirs.samples().last(); }
    let alias = dirs.identity(&mapped);
    proof! {
        let last = dirs.samples().last();
        assert(dirs.samples().skip(before.len() as int) =~= seq![first,last]);
        assert(identities::<D>(seq![first,last]) =~= seq![(dot@,Some(actual)),(mapped@,alias)]);
    }
    let alias = alias?;
    if crate::file_identity::same_identity(actual, alias) {
        Some(mapped)
    } else {
        None
    }
}
