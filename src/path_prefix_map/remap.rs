//! Select the last applicable byte-prefix rule on a path component boundary.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) open spec fn applies(path: Seq<u8>, source: Seq<u8>) -> bool {
        source.is_prefix_of(path)
        && (source.len() == 0 || source.last() == b'/' || source.len() == path.len()
            || path[source.len() as int] == b'/')
    }

    pub(super) open spec fn last_rule(rules: Seq<(Vec<u8>, Vec<u8>)>, path: Seq<u8>, i: int) -> bool {
        0 <= i < rules.len() && applies(path,rules[i].1@) &&
            forall|j: int| i < j < rules.len() ==> !applies(path, #[trigger] rules[j].1@)
    }

    pub(super) open spec fn mapped(rules: Seq<(Vec<u8>, Vec<u8>)>, path: Seq<u8>) -> Option<Seq<u8>> {
        if exists|i:int| #[trigger] last_rule(rules,path,i) {
            let i = choose|i:int| #[trigger] last_rule(rules,path,i);
            Some(rules[i].0@ + path.skip(rules[i].1@.len() as int))
        } else { None }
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
    ensures (match result { None => None, Some(value) => Some(value@) }) == mapped(rules@,path@),
        match result {
        None => forall|i: int| 0 <= i < rules@.len() ==> !applies(path@, #[trigger] rules@[i].1@),
        Some(value) => exists|i: int| #[trigger] last_rule(rules@,path@,i)
            && value@ == rules@[i].0@ + path@.skip(rules@[i].1@.len() as int),
    },
))]
pub(super) fn remap(rules: &[(Vec<u8>, Vec<u8>)], path: &[u8]) -> Option<Vec<u8>> {
    let mut rules_iter = rules.iter();
    let (target, source) = rules_iter.rfind({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == applies(path@,rule.1@),))]
        |rule: &&(Vec<u8>, Vec<u8>)| matches(path, &rule.1)
    })?;
    let mut value = target.clone();
    value.extend_from_slice(&path[source.len()..]);
    proof! {
        use vstd::std_specs::iter::IteratorSpec;
        let i = rules_iter.remaining().len() as int;
        assert(last_rule(rules@,path@,i));
        let chosen = choose|j:int| #[trigger] last_rule(rules@,path@,j);
        if chosen < i { assert(!applies(path@,rules@[i].1@)); }
        if i < chosen { assert(!applies(path@,rules@[chosen].1@)); }
    }
    Some(value)
}

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
proof_trait! {
    trait Directories {
        spec { spec fn identity_at(&self, path: Seq<u8>) -> Option<crate::file_identity::FileIdentity>; }
        fn identity(&self, path: &[u8]) -> (id: Option<crate::file_identity::FileIdentity>) {
            ensures id == self.identity_at(path@),
        }
    }
}

// Compare the observed directory identities before presenting a mapped alias.
#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures (match result {None => None, Some(path) => Some(path@)}) == match mapped(rules@,cwd@) {
        Some(path) if path.len() > 0 && path[0] == b'/' && dirs.identity_at((b".")@) is Some &&
            dirs.identity_at((b".")@) == dirs.identity_at(path) => Some(path),
        _ => None,
    },
))]
pub(super) fn working_directory<D: Directories>(
    rules: &[(Vec<u8>, Vec<u8>)],
    cwd: &[u8],
    dirs: &D,
) -> Option<Vec<u8>> {
    let mapped = remap(rules, cwd)?;
    if mapped.first() != Some(&b'/') {
        return None;
    }
    let dot: &[u8] = b".";
    proof! { assert(dot@ =~= (b".")@); }
    let actual = dirs.identity(dot)?;
    let alias = dirs.identity(&mapped)?;
    if crate::file_identity::same_identity(actual, alias) {
        Some(mapped)
    } else {
        None
    }
}
