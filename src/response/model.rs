//! Vocabulary for the observable effects and ownership of response files.

use crate::staged::OpenFile;
use std::sync::Arc;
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
    pub(super) enum Event {
        NextField(Address, int, int),
        Read(Address, Seq<u8>),
        Word(Observation),
    }
    pub(super) type Trace = Seq<Event>;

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
    pub(super) open spec fn backs<F: OpenFile>(owner: Arc<F>, image: Image) -> bool {
        &&& owner.slot() == image.slot
        &&& owner.description() == image.description
        &&& owner.bytes() == image.bytes
    }

    pub(super) open spec fn has_owner<F: OpenFile>(owners: Seq<Arc<F>>, occurrence: Registration) -> bool {
        exists|i:int| 0 <= i < owners.len() && #[trigger] backs(owners[i], occurrence.image)
    }

    pub(super) open spec fn backed<F: OpenFile>(registrations: Registrations, owners: Seq<Arc<F>>) -> bool {
        forall|occurrence: Registration| #[trigger] registrations.contains(occurrence) ==> has_owner(owners, occurrence)
    }

    pub(super) proof fn keep_owners<F: OpenFile>(registrations: Registrations, old: Seq<Arc<F>>, current: Seq<Arc<F>>)
        requires backed(registrations,old), super::replay::prefix(old,current),
        ensures backed(registrations,current),
    {
        assert forall|occurrence: Registration| #[trigger] registrations.contains(occurrence) implies has_owner(current,occurrence) by {
            let i = choose|i:int| 0 <= i < old.len() && #[trigger] backs(old[i],occurrence.image);
            assert(current[i] == old[i]);
        }
    }

    pub(super) proof fn register_owner<F: OpenFile>(registrations: Registrations, owners: Seq<Arc<F>>,
        occurrence: Registration, owner: Arc<F>)
        requires backed(registrations,owners), backs(owner,occurrence.image),
        ensures backed(registrations.insert(occurrence),owners.push(owner)),
    {
        let current = owners.push(owner);
        keep_owners(registrations,owners,current);
        assert(current[owners.len() as int] == owner);
        assert(has_owner(current,occurrence));
    }

    // Instantiate the same storage/encoder call that Walker uses for GNU.
    // The read-back slice is a kernel observation of the registered file.
    fn gnu_staged_input<N, D: crate::staged::Storage<N>>(
        storage: &mut D, files: &mut crate::staged::Owners<Arc<D::File>>, name: N,
        words: &[Vec<u8>], readback: &[u8],
    ) {
        use crate::staged::OpenFile;
        let accepts = |w: &Vec<u8>| -> (r: bool)
            ensures r == !w@.contains(0),
        { super::bounds::nul_free(w.as_slice()) };
        let encode = crate::quoting::double_quoted_lines;
        let observe = |storage:&mut D, _live:&crate::staged::Owners<Arc<D::File>>, _image:&Result<Vec<u8>,usize>,
            _checked:Ghost<nat>, _context:&mut ()| -> (r:())
            ensures *final(storage)==*old(storage),
        {};
        let ghost before = files.0@;
        let mut ready = Ghost(*storage);
        if let Ok(path) = crate::staged::stage_encoded(storage,files,name,words,accepts,encode,observe,&mut (),&mut ready) {
            assert forall|i:int| 0 <= i < words.len() implies !(#[trigger] words@[i]@.contains(0)) by {
                assert(accepts.ensures((&words@[i],), true));
            }
            let ghost owner = files.0@.last();
            let ghost bytes = choose|bytes:Vec<u8>| #[trigger] encode.ensures((words,),bytes)
                && crate::staged::stored(before,files.0@,bytes@,Ok::<_,crate::staged::StoreError<D::Error>>(path))
                && crate::staged::store_success(&ready@,storage,name,bytes@,*owner);
            assert(files.0@ == before.push(owner));
            assert(owner.slot() >= 3 && owner.offset() == 0 && crate::staged::names_slot(path@, owner.slot()));
            let ghost argv = crate::quoting::word_bytes(words@);
            assert(owner.bytes() == crate::quoting::encoded_lines(argv));
            assert(crate::quoting::gnu_represents(owner.bytes(), argv));
            assert(owner.bytes().len() == crate::quoting::line_bytes(argv));
            assert(owner.bytes().len() <= 3 * argv.len() + 2 * crate::quoting::payload(argv));
            let decoded = crate::quoting::split_gnu(readback);
            assert(readback@ == owner.bytes() ==> (decoded matches Some(argv) &&
                crate::quoting::word_bytes(argv@) == crate::quoting::word_bytes(words@)));
            assert(readback@ == owner.bytes() ==> crate::quoting::tujob_gnu::tokens(readback@) == argv) by {
                if readback@ == owner.bytes() { crate::quoting::tujob_gnu::accepted(readback, decoded->Some_0); }
            }
        } else {
            assert(files.0@ == before);
        }
    }

}
