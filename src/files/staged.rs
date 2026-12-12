//! Store and retain the open files named in arguments.

#[cfg(verus_keep_ghost)]
use crate::inheritance::{Descriptor, DescriptorTable, duplicated_table};
#[cfg(verus_keep_ghost)]
use crate::native_commit::{Observations, retains};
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
            type Native: Observations;
            spec fn descriptor_actor(&self) -> Self::Native;
            spec fn duplicates(&self, file: Self::File, result: Result<Self::File,Self::Error>) -> bool;
            spec fn duplicate_scope(&self, after: &Self, file: &Self::File, result: Result<Self::File,Self::Error>) -> bool;
            spec fn table(&self) -> DescriptorTable;
            spec fn releases(&self) -> Seq<(u32,int)>;
        }
        type File: OpenFile;
        type Error;
        fn above_stdio(&mut self, file: &Self::File) -> (r: Result<Self::File, Self::Error>) {
            ensures retains(&old(self).descriptor_actor(),&final(self).descriptor_actor()),
                old(self).duplicates(*file,r), r matches Ok(copy) ==> duplicate_of(file,&copy),
                final(self).releases() == old(self).releases(), old(self).duplicate_scope(final(self),file,r),
                duplicated_table(old(self).table(),final(self).table(),file,r),
        }
    }
}

proof_trait! {
    trait Storage<N>: Duplicate {
        spec {
            // The actual outcomes of the creation and write operations used by the driver.
            spec fn creates(&self, after:&Self, name:N, result:Result<Self::File,Self::Error>) -> bool;
            spec fn closes(&self, after:&Self, slot:u32, description:int) -> bool;
            spec fn writes(&self, prior:Self::File, bytes:Seq<u8>,
                result:Result<Self::File,Self::Error>) -> bool;
        }
        fn create(&mut self, name: N) -> (r: Result<Self::File, Self::Error>) {
            ensures retains(&old(self).descriptor_actor(),&final(self).descriptor_actor()),
                old(self).creates(final(self),name,r), final(self).releases() == old(self).releases(),
                created_table(old(self).table(),final(self).table(),r),
        }
        fn write_at_zero(&self, file: &mut Self::File, contents: &[u8]) -> (r: Result<(), Self::Error>) {
            requires old(file).bytes().len() == 0,
            ensures self.writes(*old(file),contents@,match r {Ok(_) => Ok(*final(file)), Err(e) => Err(e)}),
                same_descriptor(old(file), final(file)), r is Ok ==> final(file).bytes() == contents@,
        }
        fn release(&mut self, file: Self::File) -> (r: ()) {
            requires file.slot() <= i32::MAX, old(self).table().contains_key(file.slot()),
                old(self).table()[file.slot()].description == file.description(),
            ensures retains(&old(self).descriptor_actor(),&final(self).descriptor_actor()),
                old(self).closes(final(self),file.slot(),file.description()),
                final(self).table() == old(self).table().remove(file.slot()),
                final(self).releases() == old(self).releases().push((file.slot(),file.description())),
        }
    }
}

verus! {
    pub(super) open spec fn created<N,D:Storage<N> + ?Sized>(
        before:&D, after:&D, name:N, result:Result<D::File,D::Error>,
    ) -> bool {
        &&& before.creates(after,name,result) && after.releases() == before.releases()
        &&& created_table(before.table(),after.table(),result)
    }

    pub(super) open spec fn created_table<F:OpenFile,E>(
        prior:DescriptorTable, after:DescriptorTable, result:Result<F,E>,
    ) -> bool {
        match result {
            Err(_) => after == prior,
            Ok(file) => {
                &&& file.bytes().len() == 0 && file.offset() == 0 && file.close_on_exec()
                &&& file.slot() <= i32::MAX && !prior.contains_key(file.slot())
                &&& after == prior.insert(file.slot(),Descriptor { description:file.description(),close_on_exec:true })
                &&& forall|s:u32| prior.contains_key(s) ==> (#[trigger] prior[s]).description != file.description()
            },
        }
    }

    pub(crate) open spec fn copied<D:Duplicate + ?Sized>(
        before:&D, after:&D, file:&D::File, result:Result<D::File,D::Error>,
    ) -> bool {
        &&& before.duplicates(*file,result) && before.duplicate_scope(after,file,result)
        &&& after.releases() == before.releases()
        &&& duplicated_table(before.table(),after.table(),file,result)
        &&& result matches Ok(copy) ==> duplicate_of(file,&copy)
    }

    pub(super) open spec fn copy_then_release<N,D:Storage<N>>(
        storage:&D, end:&D, file:D::File, result:Result<D::File,D::Error>,
    ) -> bool {
        &&& exists|copy:D| #[trigger] copied(storage,&copy,&file,result)
            && copy.closes(end,file.slot(),file.description()) && end.table() == copy.table().remove(file.slot())
        &&& end.releases() == storage.releases().push((file.slot(),file.description()))
    }

    pub(super) open spec fn store_error<N,D:Storage<N>>(
        storage:&D, end:&D, name:N, bytes:Seq<u8>, error:D::Error,
    ) -> bool {
        &&& retains(&storage.descriptor_actor(),&end.descriptor_actor())
        &&& end.table() == storage.table()
        &&& created(storage,end,name,Err(error)) || exists|made:D,empty:D::File|
            #[trigger] created(storage,&made,name,Ok(empty)) && (
                (made.writes(empty,bytes,Err(error)) && made.closes(end,empty.slot(),empty.description())
                    && end.releases() == storage.releases().push((empty.slot(),empty.description())))
                || exists|filled:D::File| #[trigger] made.writes(empty,bytes,Ok(filled))
                    && filled.slot() < 3 && copy_then_release::<N,D>(&made,end,filled,Err(error)))
    }

    pub(super) open spec fn store_success<N,D:Storage<N>>(
        storage:&D, end:&D, name:N, bytes:Seq<u8>, retained:D::File,
    ) -> bool {
        &&& retains(&storage.descriptor_actor(),&end.descriptor_actor())
        &&& !storage.table().contains_key(retained.slot())
        &&& end.table() =~= storage.table().insert(retained.slot(),
            Descriptor { description:retained.description(), close_on_exec:true })
        &&& exists|made:D, empty:D::File, filled:D::File|
            #[trigger] created(storage,&made,name,Ok(empty)) &&
            #[trigger] made.writes(empty,bytes,Ok(filled)) && same_descriptor(&empty,&filled) &&
            if filled.slot() < 3 { copy_then_release::<N,D>(&made,end,filled,Ok(retained)) }
            else { retained == filled && *end == made }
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
        r matches Err(e) ==> store_error(old(storage),final(storage),name,contents@,e),
        r is Ok ==> store_success(old(storage),final(storage),name,contents@,*final(files)@.last()),
))]
pub(super) fn store<N, D: Storage<N>>(
    storage: &mut D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
    contents: &[u8],
) -> Result<Vec<u8>, D::Error> {
    let mut file = storage.create(name)?;
    proof_decl! { let ghost made = *storage; }
    proof! { assert(created(old(storage),storage,name,Ok(file))); }
    if let Err(error) = storage.write_at_zero(&mut file, contents) {
        storage.release(file);
        proof! { assert(storage.table() =~= old(storage).table()); }
        return Err(error);
    }
    proof_decl! { let ghost filled = file; }
    let (retained, replaced) = if file.raw_slot() < 3 {
        match storage.above_stdio(&file) {
            Ok(retained) => (retained, Some(file)),
            Err(error) => {
                proof! { assert(copied(&made,storage,&filled,Err(error))); }
                storage.release(file);
                proof! {
                    assert(storage.table() =~= old(storage).table());
                    assert(copy_then_release::<N,D>(&made,storage,filled,Err(error)));
                }
                return Err(error);
            }
        }
    } else {
        (file, None)
    };
    let path = register(files, Arc::new(retained));
    if let Some(file) = replaced {
        proof! { assert(copied(&made,storage,&filled,Ok(*files@.last()))); }
        storage.release(file);
        proof! { assert(copy_then_release::<N,D>(&made,storage,filled,Ok(*files@.last()))); }
    }
    Ok(path)
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn accepted_prefix(words:&[Vec<u8>], test:impl Fn(&Vec<u8>)->bool, n:int) -> bool {
        forall|i:int| 0 <= i < n ==> test.ensures((&(#[trigger] words@[i]),), true)
    }

    #[verifier::prophetic]
    pub(super) open spec fn can_stage(words:&[Vec<u8>], test:impl Fn(&Vec<u8>)->bool,
        encode:impl FnOnce(&[Vec<u8>])->Vec<u8>) -> bool {
        &&& forall|i:int| 0 <= i < words.len() ==> test.requires((&(#[trigger] words@[i]),))
        &&& accepted_prefix(words,test,words.len() as int) ==> encode.requires((words,))
    }

    #[verifier::prophetic]
    pub(super) open spec fn encoded_stage<N,D:Storage<N>>(
        before:&D, after:&D, owners:Seq<Arc<D::File>>, kept:Seq<Arc<D::File>>,
        name:N, words:&[Vec<u8>], test:impl Fn(&Vec<u8>)->bool,
        encode:impl FnOnce(&[Vec<u8>])->Vec<u8>, r:Result<Option<Vec<u8>>,D::Error>,
    ) -> bool {
        match r {
            Ok(None) => kept == owners && *before == *after &&
                exists|i:int| 0 <= i < words.len() && accepted_prefix(words,test,i)
                    && test.ensures((&(#[trigger] words@[i]),), false),
            Err(e) => kept == owners && accepted_prefix(words,test,words.len() as int) && exists|bytes:Vec<u8>|
                #[trigger] encode.ensures((words,),bytes) && store_error(before,after,name,bytes@,e),
            Ok(Some(path)) => accepted_prefix(words,test,words.len() as int) && exists|bytes:Vec<u8>|
                #[trigger] encode.ensures((words,),bytes) &&
                stored(owners,kept,bytes@,Result::<_,D::Error>::Ok(path)) &&
                store_success(before,after,name,bytes@,*kept.last()),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires can_stage(words,accepts,encode),
    ensures encoded_stage(old(storage),final(storage),old(files).0@,final(files).0@,name,words,accepts,encode,r),
))]
pub(super) fn encode_store<N, D: Storage<N>>(
    storage: &mut D,
    files: &mut Owners<Arc<D::File>>,
    name: N,
    words: &[Vec<u8>],
    accepts: impl Fn(&Vec<u8>) -> bool,
    encode: impl FnOnce(&[Vec<u8>]) -> Vec<u8>,
) -> Result<Option<Vec<u8>>, D::Error> {
    if let Some(_i) = words.iter().position({
        #[cfg_attr(verus_keep_ghost, verus_spec(no: bool =>
            requires accepts.requires((word,)),
            ensures accepts.ensures((word,), !no),
        ))]
        |word: &Vec<u8>| !accepts(word)
    }) {
        proof! { assert(accepted_prefix(words,accepts,_i as int)); }
        return Ok(None);
    }
    let bytes = encode(words);
    proof! { assert(encode.ensures((words,), bytes)); }
    let path = store(storage, &mut files.0, name, &bytes)?;
    Ok(Some(path))
}
