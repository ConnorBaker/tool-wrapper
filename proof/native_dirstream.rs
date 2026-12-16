//! Directory object coordinates for returning filesystem effects.

use crate::{native_unlink::Name, prepare::component};
use vstd::prelude::*;

#[path = "native_dirstream_close.rs"]
pub(super) mod release;

verus! {

pub(super) const EINTR:i32 = 4;

// These are the views already exposed by the native unlink kernel. The
// directory object identifies the opened location, including mount context.
// It is independent of the open-file-description identity in DescriptorTable.
pub(super) type Bindings = Map<i32, nat>;
pub(super) type RootLookup = Option<(Seq<u8>, Name)>;

pub(super) open spec fn addressed(
    table: Bindings, parent: Option<i32>, path: Seq<u8>, root: RootLookup,
) -> Option<Name> {
    match parent {
        Some(fd) => if 0 <= fd && table.contains_key(fd) && component(path) {
            Some((table[fd], path))
        } else { None },
        None => match root {
            Some((spelling, key)) if spelling == path => Some(key),
            _ => None,
        },
    }
}

pub(super) trait DirectoryScope: Sized {
    spec fn root(self, path: Seq<u8>) -> RootLookup;
    spec fn directories(self) -> Set<nat>;
}

} // verus!
