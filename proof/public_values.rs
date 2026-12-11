//! Public byte and path entry points with std observations projected to byte and component values.

use crate::{blank, lexical, prefix_map_parse as parse, remap, scan::HASH_LEN};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

mod io {
    pub(super) use super::Error;
}

verus! {

enum Error { Other(&'static str) }

impl Error {
    fn other(message: &'static str) -> (error: Self)
        ensures error == Self::Other(message),
    { Self::Other(message) }
}

type Bytes = Seq<u8>;
type Rules = Seq<(Bytes, Bytes)>;
type Rule = (Vec<u8>, Vec<u8>);
type Read = (Seq<char>, Option<Bytes>);

spec fn observed(value: Option<Vec<u8>>) -> Option<Bytes> {
    match value { Some(bytes) => Some(bytes@), None => None }
}

trait Environment {
    spec fn reads(&self) -> Seq<Read>;
    fn var_os(&mut self, key: &str) -> (value: Option<Vec<u8>>)
        ensures final(self).reads() == old(self).reads().push((key@, observed(value)));
}

struct PathPrefixMap(Vec<Rule>);

spec fn decoded(value: Bytes) -> Result<Rules, Error> {
    match parse::decoded(value) {
        Some(rules) => Ok(rules),
        None => Err(Error::Other("invalid BUILD_PATH_PREFIX_MAP")),
    }
}

spec fn map_view(result: Result<PathPrefixMap,Error>) -> Result<Rules,Error> {
    match result { Ok(map) => Ok(map.0.deep_view()), Err(error) => Err(error) }
}

impl PathPrefixMap {
    fn from_environment<E: Environment>(environment: &mut E) -> (r: Result<Self,Error>)
        ensures
            final(environment).reads().len() == old(environment).reads().len() + 1,
            final(environment).reads().drop_last() == old(environment).reads(),
            ({
                let (key,value) = final(environment).reads().last();
                &&& key == ("BUILD_PATH_PREFIX_MAP")@
                &&& map_view(r) == decoded(value.unwrap_or(Seq::empty()))
            }),
    { include!(concat!(env!("PUBLIC_VALUES"), "/environment.rs")) }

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

enum Component<'a> { RootDir, CurDir, ParentDir, Normal(&'a [u8]) }

// These are the components supplied by std's Unix Path iterator. A successful
// strip_prefix exposes exactly the suffix after a whole-component prefix.
type Path<'a> = &'a [Component<'a>];
trait Paths {
    fn suffix<'a>(&self, path: Path<'a>, base: Path<'_>) -> (tail: Option<Path<'a>>)
        ensures
            match tail {
                Some(components) => base@.is_prefix_of(path@) && components@ == path@.skip(base.len() as int),
                None => !base@.is_prefix_of(path@),
            };
}

spec fn suffix_hash(parts: Seq<Component<'_>>) -> Option<Bytes> {
    if parts.len() > 0 && parts.skip(1).all(|part: Component| !(part is ParentDir)) {
        match parts[0] { Component::Normal(name) => lexical::item_hash(name@), _ => None }
    } else { None }
}

struct StoreHash([u8; HASH_LEN]);

spec fn hash_view(r: Option<StoreHash>) -> Option<Bytes> {
    match r { Some(hash) => Some(hash.0@), None => None }
}

impl StoreHash {
    fn wrap(bytes: [u8; HASH_LEN]) -> (hash: Self) ensures hash == Self(bytes) { Self(bytes) }

    fn from_bytes(bytes: &[u8]) -> (hash: Option<Self>)
        ensures hash_view(hash) == if lexical::valid(bytes@) { Some(bytes@) } else { None },
    { include!(concat!(env!("PUBLIC_VALUES"), "/bare_hash.rs")) }

    fn from_store_path(paths: &impl Paths, store_dir: Path<'_>, path: Path<'_>) -> (r: Option<Self>)
        ensures hash_view(r) == if store_dir@.is_prefix_of(path@) {
            suffix_hash(path@.skip(store_dir.len() as int))
        } else { None },
    { include!(concat!(env!("PUBLIC_VALUES"), "/store_path.rs")) }

    fn blank_in(&self, bytes: &mut [u8]) -> (changed: bool)
        ensures (final(bytes)@, changed) == blank::render(old(bytes)@, 0, Some(&self.0)),
            final(bytes)@.len() == old(bytes)@.len(),
    { include!(concat!(env!("PUBLIC_VALUES"), "/blank_hash.rs")) }
}

}
