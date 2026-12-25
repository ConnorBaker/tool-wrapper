//! Vocabulary for the observable effects and ownership of response files.

use crate::staged::OpenFile;
use vstd::prelude::*;

#[path = "../../proof/response/gnu_expansion.rs"]
pub(super) mod gnu_expansion;

verus! {
    pub(super) type Words = Seq<Seq<u8>>;

    // The observer can project a borrowed syntax value to any byte words.
    pub(super) struct Observation {
        pub word: Words,
        pub replacement: Option<Seq<u8>>,
    }

    // A child is identified by its parent, argument group, and starting byte
    // in the group's path list. No filesystem snapshot is assumed.
    pub(super) type Address = Seq<(int, int)>;

    // A parser sees the caller's argv or the prepared input of this exact
    // Read. The traversal law fixes the context at entry, before any edit.
    pub(super) struct Context {
        pub(super) at: Address,
        pub(super) source: Option<Seq<u8>>,
        pub(super) words: Words,
    }

    pub(super) struct Operand {
        pub(super) context: Context,
        pub(super) bytes: Seq<u8>,
        pub(super) sep: Option<u8>,
    }



    // Observation at registration. The slot and byte image describe the same
    // owner as the returned procfs path, before a consumer can mutate it.
    pub(super) struct Image {
        pub path: Seq<u8>,
        pub slot: u32,
        pub description: int,
        pub bytes: Seq<u8>,
        pub words: Words,
    }

    // Internal response registrations only. Files staged by an adapter callback
    // are committed separately and need not contain response-file syntax.
    pub(super) struct Registration {
        pub address: Address,
        pub depth: nat,
        pub owner: int,
        pub image: Image,
    }
    pub(super) open spec fn backs<F: OpenFile>(owner: F, image: Image) -> bool {
        &&& owner.slot() == image.slot
        &&& owner.description() == image.description
    }

    pub(super) open spec fn backed<F: OpenFile>(log:crate::observations::History, owners: Seq<F>) -> bool {
        forall|reg:Registration| #[trigger] log.contains(crate::observations::Reply::Stage(reg)) ==>
            0 <= reg.owner < owners.len() && backs(owners[reg.owner],reg.image)
    }
}
