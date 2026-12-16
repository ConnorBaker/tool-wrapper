//! Prefix-map composition at the Unix environment boundary.

pub(super) use crate::path_prefix_map::PathPrefixMap;
use crate::prefix_map_parse as parse;
use vstd::prelude::*;

#[path = "public_values_environment.rs"]
pub(super) mod environment;

use environment::{Environment, lookup};

verus! {

pub(super) enum Error { Other(&'static str) }

type Bytes = Seq<u8>;
pub(super) type Rules = Seq<(Bytes, Bytes)>;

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
        let value = environment.prefix_map();
        let encoded = match &value { Some(bytes) => Some(bytes.as_slice()), None => None };
        match Self::from_bytes(encoded) {
            Some(map) => Ok(map),
            None => Err(Error::Other("invalid BUILD_PATH_PREFIX_MAP")),
        }
    }
}

}
