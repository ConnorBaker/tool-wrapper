//! Public byte and path entry points with std observations projected to byte and component values.

use crate::{blank, lexical, prefix_map_parse as parse, remap, scan::HASH_LEN};
use crate::{
    bytes,
    path_coordinates::{Forward, path_parts},
};
use vstd::prelude::*;

#[path = "public_values_environment.rs"]
pub(super) mod environment;

use environment::{Environment, lookup, observed, var_os};

mod io {
    pub(super) use super::Error;
}

verus! {

pub(super) enum Error { Other(&'static str) }

impl Error {
    fn other(message: &'static str) -> (error: Self)
        ensures error == Self::Other(message),
    { Self::Other(message) }
}

type Bytes = Seq<u8>;
pub(super) type Rules = Seq<(Bytes, Bytes)>;
type Rule = (Vec<u8>, Vec<u8>);

pub(super) struct PathPrefixMap(pub(super) Vec<Rule>);

pub(super) closed spec fn decoded(value: Bytes) -> Result<Rules, Error> {
    match parse::decoded(value) {
        Some(rules) => Ok(rules),
        None => Err(Error::Other("invalid BUILD_PATH_PREFIX_MAP")),
    }
}

pub(super) open spec fn map_view(result: Result<PathPrefixMap,Error>) -> Result<Rules,Error> {
    match result { Ok(map) => Ok(map.0.deep_view()), Err(error) => Err(error) }
}

impl PathPrefixMap {
    pub(super) fn from_environment(environment: &mut impl Environment) -> (r: Result<Self,Error>)
        ensures final(environment).reads() == old(environment).reads().push(
            (b"BUILD_PATH_PREFIX_MAP"@, final(environment).reads().last().1)),
            map_view(r) == decoded(lookup(final(environment).reads().last().1,
            b"BUILD_PATH_PREFIX_MAP"@).unwrap_or(Seq::empty())),
    {
        proof { reveal_byteslit(b"BUILD_PATH_PREFIX_MAP"); }
        assert(!b"BUILD_PATH_PREFIX_MAP"@.contains(b'='));
        assert(b""@ =~= Seq::<u8>::empty());
        include!(concat!(env!("PUBLIC_VALUES"), "/environment.rs"))
    }

    fn parse(encoded: &[u8]) -> (r: Result<Self,Error>)
        ensures map_view(r) == decoded(encoded@),
    { include!(concat!(env!("PUBLIC_VALUES"), "/parse.rs")) }

    fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.0.deep_view().len() == 0),
    { include!(concat!(env!("PUBLIC_VALUES"), "/empty.rs")) }

    fn remap(&self, path: &[u8]) -> (r: Option<Vec<u8>>)
        ensures observed(r) == remap::mapped(self.0.deep_view(),path@),
    { include!(concat!(env!("PUBLIC_VALUES"), "/remap.rs")) }
}

spec fn parent() -> Bytes { (b"..")@ }

fn is_parent(part: &[u8]) -> (r: bool)
    ensures r == (part@ == parent()),
{
    bytes::equal(part,b"..")
}

spec fn normal(part: Bytes) -> bool {
    part != (b"/")@ && part != (b".")@ && part != parent()
}

fn as_normal(part: Option<&[u8]>) -> (r: Option<&[u8]>)
    ensures r == match part { Some(name) if normal(name@) => Some(name), _ => None },
{
    let name = part?;
    if bytes::equal(name,b"/") || bytes::equal(name,b".") || is_parent(name) {
        None
    } else { Some(name) }
}

fn equal_component(candidate: Option<&[u8]>, expected: &[u8]) -> (r: bool)
    ensures r == (candidate matches Some(name) && name@ == expected@),
{
    match candidate { Some(name) => bytes::equal(name,expected), None => false }
}

#[verifier::loop_isolation(false)]
fn contains_parent(parts: &mut Forward<'_>) -> (r: bool)
    ensures r == old(parts).remaining().contains(parent()),
{
    let ghost start = parts.remaining();
    loop
        invariant start.contains(parent()) == parts.remaining().contains(parent()),
        decreases parts.remaining().len(),
    {
        let ghost before = parts.remaining();
        let Some(part) = parts.next() else { return false; };
        proof {
            let after = parts.remaining();
            assert(before[0] == part@);
            assert(before.skip(1) =~= after);
            assert(before.contains(parent()) == (part@ == parent() || after.contains(parent()))) by {
                if before.contains(parent()) && part@ != parent() {
                    let i = choose|i:int| 0 <= i < before.len() && before[i] == parent();
                    assert(after[i-1] == parent());
                }
                if after.contains(parent()) {
                    let i = choose|i:int| 0 <= i < after.len() && after[i] == parent();
                    assert(before[i+1] == parent());
                }
            }
        }
        if is_parent(part) { return true; }
    }
}

spec fn suffix_hash(parts: Seq<Bytes>) -> Option<Bytes> {
    if parts.len() > 0 && normal(parts[0]) && !parts.skip(1).contains(parent()) {
        lexical::item_hash(parts[0])
    } else { None }
}

struct StoreHash([u8; HASH_LEN]);

spec fn hash_view(r: Option<StoreHash>) -> Option<Bytes> {
    match r { Some(hash) => Some(hash.0@), None => None }
}

impl StoreHash {
    #[verifier::type_invariant]
    spec fn valid(self) -> bool { lexical::valid(self.0@) }

    fn wrap(bytes: [u8; HASH_LEN]) -> (hash: Self)
        requires lexical::valid(bytes@),
        ensures hash == Self(bytes),
    { Self(bytes) }

    fn from_bytes(bytes: &[u8]) -> (hash: Option<Self>)
        ensures hash_view(hash) == if lexical::valid(bytes@) { Some(bytes@) } else { None },
    { include!(concat!(env!("PUBLIC_VALUES"), "/bare_hash.rs")) }

    #[verifier::loop_isolation(false)]
    fn from_store_path(store_dir:&[u8],path:&[u8]) -> (r: Option<Self>)
        ensures hash_view(r) == if path_parts(store_dir@).is_prefix_of(path_parts(path@)) {
            suffix_hash(path_parts(path@).skip(path_parts(store_dir@).len() as int))
        } else { None },
    { include!(concat!(env!("PUBLIC_VALUES"), "/store_path.rs")) }

    fn blank_in(&self, bytes: &mut [u8]) -> (changed: bool)
        ensures (final(bytes)@, changed) == blank::render(old(bytes)@, 0, Some(&self.0)),
            final(bytes)@.len() == old(bytes)@.len(),
            changed == (final(bytes)@ != old(bytes)@),
            changed == (exists|i:int| #[trigger] blank::matches_at(old(bytes)@,i,Some(&self.0))),
            forall|i:int| !#[trigger] blank::matches_at(final(bytes)@,i,Some(&self.0)),
    {
        proof {
            use_type_invariant(self);
            blank::normal_form(bytes@,0,Some(&self.0));
            assert(bytes@.skip(0) =~= bytes@);
        }
        include!(concat!(env!("PUBLIC_VALUES"), "/blank_hash.rs"))
    }
}

}
