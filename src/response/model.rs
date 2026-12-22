//! Vocabulary for the observable effects and ownership of response files.

use crate::staged::OpenFile;
use vstd::prelude::*;

#[path = "../../proof/gnu_expansion.rs"]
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
        pub image: Image,
    }
    pub(super) type Registrations = Set<Registration>;
    pub(super) open spec fn backs<F: OpenFile>(owner: F, image: Image) -> bool {
        &&& owner.slot() == image.slot
        &&& owner.description() == image.description
    }

    pub(super) open spec fn has_owner<F: OpenFile>(owners: Seq<F>, occurrence: Registration) -> bool {
        exists|i:int| 0 <= i < owners.len() && #[trigger] backs(owners[i], occurrence.image)
    }

    pub(super) open spec fn backed<F: OpenFile>(registrations: Registrations, owners: Seq<F>) -> bool {
        forall|occurrence: Registration| #[trigger] registrations.contains(occurrence) ==> has_owner(owners, occurrence)
    }

    pub(super) proof fn keep_owners<F: OpenFile>(registrations: Registrations, old: Seq<F>, current: Seq<F>)
        requires backed(registrations,old), super::replay::prefix(old,current),
        ensures backed(registrations,current),
    {
        assert forall|occurrence: Registration| #[trigger] registrations.contains(occurrence) implies has_owner(current,occurrence) by {
            let i = choose|i:int| 0 <= i < old.len() && #[trigger] backs(old[i],occurrence.image);
            assert(current[i] == old[i]);
        }
    }

    pub(super) proof fn register_owner<F: OpenFile>(registrations: Registrations, owners: Seq<F>,
        occurrence: Registration, owner: F)
        requires backed(registrations,owners), backs(owner,occurrence.image),
        ensures backed(registrations.insert(occurrence),owners.push(owner)),
    {
        let current = owners.push(owner);
        keep_owners(registrations,owners,current);
        assert(current[owners.len() as int] == owner);
        assert(has_owner(current,occurrence));
    }

}
