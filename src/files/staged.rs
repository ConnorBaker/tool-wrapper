//! Store and retain the open files named in arguments.

#[cfg(verus_keep_ghost)]
use crate::inheritance::{DescriptorTable, duplicated_table};
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Owns the descriptors named by prepared arguments.
pub struct Owners<T>(pub(crate) Vec<T>);

#[cfg(not(verus_keep_ghost))]
impl<T> Default for Owners<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

// A live File supplies its process-local slot for the entire retained lifetime.
proof_trait! {
    pub(crate) trait OpenFile {
        spec {
            spec fn slot(&self) -> u32;
            // Identifies the open file description throughout this owner's lifetime.
            spec fn description(&self) -> int;
            // Snapshot at registration, before the consumer can write through an alias.
            spec fn bytes(&self) -> Seq<u8>;
            spec fn offset(&self) -> int;
            // Snapshot of this descriptor's FD_CLOEXEC flag.
            spec fn close_on_exec(&self) -> bool;
        }
        fn raw_slot(&self) -> (slot:u32) { ensures slot == self.slot(), }
    }
}

verus! {
    pub(crate) open spec fn same_descriptor<F: OpenFile + ?Sized>(before: &F, after: &F) -> bool {
        &&& after.slot() == before.slot() && after.description() == before.description()
        &&& after.offset() == before.offset() && after.close_on_exec() == before.close_on_exec()
    }

    pub(crate) open spec fn duplicate_of<F: OpenFile>(original: &F, copy: &F) -> bool {
        &&& copy.slot() >= 3 && copy.slot() != original.slot() && copy.close_on_exec()
        &&& copy.description() == original.description()
        &&& copy.bytes() == original.bytes() && copy.offset() == original.offset()
    }
}

#[expect(
    clippy::byte_char_slices,
    reason = "Verus reads the elements of an explicit byte array"
)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const PROC_SELF_FD: &[u8; 14] = &[
    b'/', b'p', b'r', b'o', b'c', b'/', b's', b'e', b'l', b'f', b'/', b'f', b'd', b'/',
];

verus! {
    pub(super) open spec fn names_slot(path: Seq<u8>, slot: u32) -> bool {
        let prefix = PROC_SELF_FD@;
        let suffix = path.skip(prefix.len() as int);
        &&& path == prefix + suffix
        &&& suffix.len() > 0 && crate::decimal::digits(suffix) && crate::decimal::number(suffix) == slot
        &&& (suffix.len() > 1 ==> suffix[0] != b'0')
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(path =>
    ensures names_slot(path@, slot),
))]
pub(super) fn slot_path(slot: u32) -> Vec<u8> {
    let mut path = Vec::with_capacity(PROC_SELF_FD.len() + 10);
    path.extend_from_slice(PROC_SELF_FD);
    proof! { assert(path@ =~= PROC_SELF_FD@); }
    crate::decimal::append(&mut path, slot);
    path
}

#[cfg_attr(verus_keep_ghost, verus_spec(path =>
    ensures final(files)@ == old(files)@.push(file), names_slot(path@, final(files)@.last().slot()),
))]
pub(super) fn register<F: OpenFile>(files: &mut Vec<Arc<F>>, file: Arc<F>) -> Vec<u8> {
    let path = slot_path(file.raw_slot());
    files.push(file);
    path
}

proof_trait! {
    pub(crate) trait Duplicate {
        spec {
            spec fn duplicates(&self, file: Self::File, result: Result<Self::File,Self::Error>) -> bool;
            spec fn duplicate_scope(&self, after: &Self) -> bool;
            spec fn table(&self) -> DescriptorTable;
            spec fn releases(&self) -> Seq<(u32,int)>;
        }
        type File: OpenFile;
        type Error;
        fn above_stdio(&mut self, file: &Self::File) -> (r: Result<Self::File, Self::Error>) {
            ensures old(self).duplicates(*file,r), r matches Ok(copy) ==> duplicate_of(file,&copy),
                final(self).releases() == old(self).releases(), old(self).duplicate_scope(final(self)),
                duplicated_table(old(self).table(),final(self).table(),file,r),
        }
    }
}

proof_trait! {
    trait Storage<N>: Duplicate {
        spec {
            // The actual outcomes of the creation and write operations used by the driver.
            spec fn creates(&self, name:N, result:Result<Self::File,Self::Error>) -> bool;
            spec fn writes(&self, prior:Self::File, bytes:Seq<u8>,
                result:Result<Self::File,Self::Error>) -> bool;
        }
        fn create(&self, name: N) -> (r: Result<Self::File, Self::Error>) {
            ensures self.creates(name,r), r matches Ok(file) ==> file.bytes().len() == 0 && file.offset() == 0
                && file.close_on_exec(),
        }
        fn write_at_zero(&self, file: &mut Self::File, contents: &[u8]) -> (r: Result<(), Self::Error>) {
            requires old(file).bytes().len() == 0,
            ensures self.writes(*old(file),contents@,match r {Ok(_) => Ok(*final(file)), Err(e) => Err(e)}),
                same_descriptor(old(file), final(file)), r is Ok ==> final(file).bytes() == contents@,
        }
        fn release(&mut self, file: Self::File) -> (r: ()) {
            ensures final(self).releases() == old(self).releases().push((file.slot(), file.description())),
        }
    }
}

verus! {
    pub(super) open spec fn released<F: OpenFile>(file: F) -> Seq<(u32,int)> {
        seq![(file.slot(), file.description())]
    }

    pub(super) open spec fn store_error<N,D:Storage<N>>(
        storage:&D, name:N, bytes:Seq<u8>, error:D::Error, releases:Seq<(u32,int)>,
    ) -> bool {
        (storage.creates(name,Err(error)) && releases.len() == 0) || exists|empty:D::File|
            #[trigger] storage.creates(name,Ok(empty)) && releases == released(empty) && (
                storage.writes(empty,bytes,Err(error)) || exists|filled:D::File|
                    #[trigger] storage.writes(empty,bytes,Ok(filled)) && filled.slot() < 3 &&
                        storage.duplicates(filled,Err(error)) && released(filled) == released(empty))
    }

    pub(super) open spec fn store_success<N,D:Storage<N>>(
        storage:&D, name:N, bytes:Seq<u8>, retained:D::File, releases:Seq<(u32,int)>,
    ) -> bool {
        exists|empty:D::File, filled:D::File|
            #[trigger] storage.creates(name,Ok(empty)) &&
            #[trigger] storage.writes(empty,bytes,Ok(filled)) &&
            if filled.slot() < 3 {
                storage.duplicates(filled,Ok(retained)) && releases == released(filled)
            } else { retained == filled && releases.len() == 0 }
    }

    pub(super) open spec fn stored<F: OpenFile,E>(
        before: Seq<Arc<F>>, after: Seq<Arc<F>>, contents: Seq<u8>, result: Result<Vec<u8>, E>,
    ) -> bool {
        match result {
            Err(_) => after == before,
            Ok(path) => {
                let owner = after.last();
                &&& after == before.push(owner)
                &&& owner.bytes() == contents && owner.offset() == 0 && owner.close_on_exec()
                &&& owner.slot() >= 3 && names_slot(path@, owner.slot())
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures stored(old(files)@, final(files)@, contents@, r),
        old(storage).releases().is_prefix_of(final(storage).releases()),
        r matches Err(e) ==> store_error(old(storage),name,contents@,e,
            final(storage).releases().skip(old(storage).releases().len() as int)),
        r is Ok ==> store_success(old(storage),name,contents@,*final(files)@.last(),
            final(storage).releases().skip(old(storage).releases().len() as int)),
))]
pub(super) fn store<N, D: Storage<N>>(
    storage: &mut D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
    contents: &[u8],
) -> Result<Vec<u8>, D::Error> {
    proof_decl! { let ghost prior = *storage; }
    let mut file = storage.create(name)?;
    proof_decl! { let ghost empty = file; }
    if let Err(error) = storage.write_at_zero(&mut file, contents) {
        proof_decl! { let ghost discarded = file; }
        storage.release(file);
        proof! {
            let before = prior.releases();
            assert(storage.releases().skip(before.len() as int) =~= released(discarded));
        }
        return Err(error);
    }
    proof_decl! { let ghost filled = file; }
    let (retained, replaced) = if file.raw_slot() < 3 {
        match storage.above_stdio(&file) {
            Ok(retained) => (retained, Some(file)),
            Err(error) => {
                storage.release(file);
                proof! {
                    let before = prior.releases();
                    assert(storage.releases().skip(before.len() as int) =~= released(filled));
                }
                return Err(error);
            }
        }
    } else {
        (file, None)
    };
    let path = register(files, Arc::new(retained));
    if let Some(file) = replaced {
        storage.release(file);
        proof! {
            let before = prior.releases();
            assert(storage.releases().skip(before.len() as int) =~= released(filled));
        }
    }
    Ok(path)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires encode.requires((words,)),
        forall|i: int| 0 <= i < words.len() ==> accepts.requires((&(#[trigger] words@[i]),)),
    ensures match r {
        Ok(None) => final(files).0@ == old(files).0@ && final(storage).releases() == old(storage).releases() &&
            exists|i: int| 0 <= i < words.len() && accepts.ensures((&(#[trigger] words@[i]),), false),
        Err(e) => final(files).0@ == old(files).0@ && exists|bytes:Vec<u8>|
            #[trigger] encode.ensures((words,), bytes) && store_error(old(storage),name,bytes@,e,
                final(storage).releases().skip(old(storage).releases().len() as int)),
        Ok(Some(path)) => {
            &&& forall|i: int| 0 <= i < words.len() ==> accepts.ensures((&(#[trigger] words@[i]),), true)
            &&& exists|bytes: Vec<u8>| #[trigger] encode.ensures((words,), bytes) &&
                stored(old(files).0@, final(files).0@, bytes@, Result::<_, D::Error>::Ok(path))
        },
    },
))]
pub(super) fn encode_store<N, D: Storage<N>>(
    storage: &mut D,
    files: &mut Owners<Arc<D::File>>,
    name: N,
    words: &[Vec<u8>],
    accepts: impl Fn(&Vec<u8>) -> bool,
    encode: impl FnOnce(&[Vec<u8>]) -> Vec<u8>,
) -> Result<Option<Vec<u8>>, D::Error> {
    if !words.iter().all(accepts) {
        return Ok(None);
    }
    let bytes = encode(words);
    proof! { assert(encode.ensures((words,), bytes)); }
    let path = store(storage, &mut files.0, name, &bytes)?;
    Ok(Some(path))
}
