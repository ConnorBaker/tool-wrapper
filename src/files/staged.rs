//! Store and retain the open files named in arguments.

#[cfg(verus_keep_ghost)]
use crate::command_drop::{append_close, batch_close, close_attempt};
#[cfg(verus_keep_ghost)]
use crate::inheritance::{Descriptor, DescriptorTable, duplicated_table};
#[cfg(verus_keep_ghost)]
use crate::native_commit::{Observations, retain, retains};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// The failed step of retaining an anonymous input.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(verus_keep_ghost), derive(Eq, PartialEq))]
pub enum StoreOperation {
    /// The kernel did not create the file.
    Create,
    /// Writing the contents stopped before completion.
    Write,
    /// No retained descriptor could be obtained for the completed file or writer.
    Duplicate,
}

/// The first failure while storing or reserving an input.
#[derive(Debug)]
pub struct StoreError<E = std::io::Error> {
    /// Which operation failed, independent of its error code.
    pub operation: StoreOperation,
    /// The original error from that operation.
    pub source: E,
}

#[cfg(not(verus_keep_ghost))]
impl<E: std::fmt::Display> std::fmt::Display for StoreError<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.source.fmt(f)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<E: std::error::Error + 'static> std::error::Error for StoreError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.source)
    }
}

/// Owns the descriptors named by prepared arguments.
pub struct Owners<T>(pub(crate) Vec<T>);

#[cfg(not(verus_keep_ghost))]
impl<T> Default for Owners<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

// File::as_raw_fd returns the same live nonnegative descriptor.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(slot =>
    requires raw >= 0,
    ensures slot == raw,
))]
pub(crate) fn raw_slot(raw: i32) -> u32 {
    raw as u32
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
pub(super) fn register<F: OpenFile>(files: &mut Vec<F>, file: F) -> Vec<u8> {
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
        }
        type File: OpenFile;
        type Error;
        fn above_stdio(&mut self, file: &Self::File) -> (r: Result<Self::File, Self::Error>) {
            ensures retains(&old(self).descriptor_actor(),&final(self).descriptor_actor()),
                old(self).duplicates(*file,r), r matches Ok(copy) ==> duplicate_of(file,&copy),
                old(self).duplicate_scope(final(self),file,r),
                duplicated_table(old(self).table(),final(self).table(),file,r),
        }
    }
}

proof_trait! {
    trait Storage<N>: Duplicate {
        spec {
            // A created file allows a buffered write at registration.
            spec fn buffered(file:Self::File) -> bool;
            // The actual outcomes of the creation and write operations used by the driver.
            spec fn creates(&self, after:&Self, name:N, result:Result<Self::File,Self::Error>) -> bool;
            spec fn closes(&self, after:&Self, file:Self::File) -> bool;
            spec fn writes(&self, prior:Self::File, file:Self::File, bytes:Seq<u8>, result:Result<(),Self::Error>) -> bool;
        }
        fn create(&mut self, name: N) -> (r: Result<Self::File, Self::Error>) {
            ensures retains(&old(self).descriptor_actor(),&final(self).descriptor_actor()),
                old(self).creates(final(self),name,r),
                created_table(old(self).table(),final(self).table(),r),
                r matches Ok(file) ==> Self::buffered(file),
        }
        fn write_at_zero(&self, file: &mut Self::File, contents: &[u8]) -> (r: Result<(), Self::Error>) {
            requires old(file).bytes().len() == 0, Self::buffered(*old(file)),
            ensures self.writes(*old(file),*final(file),contents@,match r { Ok(()) => Ok(()), Err(e) => Err(e) }),
                same_descriptor(old(file), final(file)), r is Ok ==> final(file).bytes() == contents@,
                r is Err ==> final(file).bytes().is_prefix_of(contents@) && final(file).bytes().len() < contents.len(),
        }
        fn release(&mut self, file: Self::File) -> (r: ()) {
            requires file.slot() <= i32::MAX, old(self).table().contains_key(file.slot()),
                old(self).table()[file.slot()].description == file.description(),
            ensures retains(&old(self).descriptor_actor(),&final(self).descriptor_actor()),
                old(self).closes(final(self),file),
                close_attempt(&old(self).descriptor_actor(),&final(self).descriptor_actor(),file.slot()),
                final(self).table() == old(self).table().remove(file.slot()),
        }
    }
}

verus! {
    pub(super) open spec fn created<N,D:Storage<N> + ?Sized>(
        before:&D, after:&D, name:N, result:Result<D::File,D::Error>,
    ) -> bool {
        &&& before.creates(after,name,result)
        &&& created_table(before.table(),after.table(),result)
        &&& result matches Ok(file) ==> D::buffered(file)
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
        &&& duplicated_table(before.table(),after.table(),file,result)
        &&& result matches Ok(copy) ==> duplicate_of(file,&copy)
    }

    pub(super) open spec fn copy_then_release<N,D:Storage<N>>(
        storage:&D, end:&D, file:D::File, result:Result<D::File,D::Error>,
    ) -> bool {
        exists|copy:D| #[trigger] copied(storage,&copy,&file,result)
            && copy.closes(end,file) && end.table() == copy.table().remove(file.slot())
    }

    // None requests a separate writer. Some(empty) requests a finished, empty input.
    pub(super) open spec fn store_error<N,D:Storage<N>>(
        storage:&D, end:&D, name:N, image:Option<Seq<u8>>, failure:StoreError<D::Error>,
    ) -> bool {
        &&& retains(&storage.descriptor_actor(),&end.descriptor_actor())
        &&& end.table() == storage.table()
        &&& match failure.operation {
            StoreOperation::Create => created(storage,end,name,Err(failure.source)),
            StoreOperation::Write => image matches Some(bytes) && exists|made:D,empty:D::File,partial:D::File|
                #[trigger] created(storage,&made,name,Ok(empty))
                && made.writes(empty,partial,bytes,Err(failure.source)) && same_descriptor(&empty,&partial)
                && partial.bytes().is_prefix_of(bytes) && partial.bytes().len() < bytes.len()
                && #[trigger] made.closes(end,partial),
            StoreOperation::Duplicate => match image {
                None => exists|made:D,writer:D::File| #[trigger] created(storage,&made,name,Ok(writer))
                    && copy_then_release::<N,D>(&made,end,writer,Err(failure.source)),
                Some(bytes) => exists|made:D,empty:D::File,filled:D::File|
                    #[trigger] created(storage,&made,name,Ok(empty))
                    && made.writes(empty,filled,bytes,Ok(())) && #[trigger] same_descriptor(&empty,&filled)
                    && filled.bytes()==bytes && filled.slot()<3
                    && copy_then_release::<N,D>(&made,end,filled,Err(failure.source)),
            },
        }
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
            #[trigger] made.writes(empty,filled,bytes,Ok(())) && same_descriptor(&empty,&filled) && filled.bytes()==bytes &&
            if filled.slot() < 3 { copy_then_release::<N,D>(&made,end,filled,Ok(retained)) }
            else { retained == filled && *end == made }
    }

    pub(super) open spec fn stored<F: OpenFile,E>(
        before: Seq<F>, after: Seq<F>, contents: Seq<u8>, result: Result<Vec<u8>, E>,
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

verus! {
    pub(super) open spec fn owner_slots<F:OpenFile>(files:Seq<F>) -> Seq<u32> {
        files.map_values(|file:F| file.slot())
    }

    pub(super) open spec fn occupied<F:OpenFile>(files:Seq<F>,table:DescriptorTable) -> bool {
        forall|i:int| 0<=i<files.len() ==> {
            let file = #[trigger] files[i];
            &&& file.slot() <= i32::MAX
            &&& table.contains_key(file.slot())
            &&& table[file.slot()].description == file.description()
        }
    }

    pub(super) open spec fn released<N,D:Storage<N>>(files:Seq<D::File>,before:&D,after:&D) -> bool {
        let prior = before.descriptor_actor();
        let end = after.descriptor_actor();
        &&& retains(&prior,&end)
        &&& batch_close(&end,files,prior.history().len() as int,end.history().len() as int)
        &&& after.table() =~= before.table().remove_keys(owner_slots(files).to_set())
    }

    proof fn retire_next<N,D:Storage<N>>(start:&D,before:&D,after:&D,files:Seq<D::File>,file:D::File)
        requires released::<N,D>(files,start,before), after.table() == before.table().remove(file.slot()),
            close_attempt(&before.descriptor_actor(),&after.descriptor_actor(),file.slot()),
        ensures released::<N,D>(files.push(file),start,after),
    {
        let prior = start.descriptor_actor();
        let mid = before.descriptor_actor();
        let end = after.descriptor_actor();
        append_close(&mid,&end,files,file,prior.history().len() as int);
        retain(&prior,&mid,&end);
        owner_slots(files).lemma_push_to_set_commute(file.slot());
        assert(owner_slots(files.push(file)) =~= owner_slots(files).push(file.slot()));
        assert(after.table() =~= start.table().remove_keys(owner_slots(files.push(file)).to_set()));
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires occupied(files.0@,old(storage).table()), owner_slots(files.0@).no_duplicates(),
    ensures released::<N,D>(files.0@,old(storage),final(storage)),
        files.0@.len()==0 ==> *old(storage)==*final(storage),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn retire<N, D: Storage<N>>(storage: &mut D, files: Owners<D::File>) {
    proof_decl! { let ghost all = files.0@; }
    proof! {
        reveal(batch_close);
        assert(all.take(0) =~= Seq::<D::File>::empty());
        assert(owner_slots(all.take(0)) =~= Seq::<u32>::empty());
        assert(storage.table().remove_keys(owner_slots(all.take(0)).to_set()) =~= storage.table());
    }
    let mut rest = files.0.into_iter();
    proof_decl! { let ghost mut i:int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0<=i<=all.len(), rest.remaining() == all.skip(i),
            rest.obeys_prophetic_iter_laws(),
            occupied(all.skip(i),storage.table()), i==0 ==> *storage==*old(storage),
            released::<N,D>(all.take(i),old(storage),storage),
        decreases all.len()-i,
    ))]
    loop {
        let Some(file) = rest.next() else {
            proof! {
                assert(i==all.len());
                assert(all.take(i) =~= all);
            }
            return;
        };
        proof_decl! { let ghost before = *storage; let ghost owner = file; }
        proof! { assert(all.skip(i)[0] == owner); }
        storage.release(file);
        proof! {
            assert forall|j:int| 0<=j<all.skip(i+1).len() implies {
                let live = #[trigger] all.skip(i+1)[j];
                &&& live.slot() <= i32::MAX
                &&& storage.table().contains_key(live.slot())
                &&& storage.table()[live.slot()].description == live.description()
            } by {
                assert(all.skip(i+1)[j] == all.skip(i)[j+1]);
                assert(owner_slots(all)[i+j+1] != owner_slots(all)[i]);
            }
            assert(all.take(i+1) =~= all.take(i).push(owner));
            retire_next::<N,D>(old(storage),&before,storage,all.take(i),owner);
            assert(rest.remaining() =~= all.skip(i+1));
            i = i + 1;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures retains(&old(storage).descriptor_actor(),&final(storage).descriptor_actor()),
        match r {
            Ok(file) => created(old(storage),final(storage),name,Ok(file)),
            Err(StoreError { operation:StoreOperation::Create,source }) =>
                created(old(storage),final(storage),name,Err(source)),
            _ => false,
        },
))]
pub(super) fn create_input<N, D: Storage<N>>(
    storage: &mut D,
    name: N,
) -> Result<D::File, StoreError<D::Error>> {
    match storage.create(name) {
        Ok(file) => Ok(file),
        Err(source) => Err(StoreError {
            operation: StoreOperation::Create,
            source,
        }),
    }
}

type DuplicatedInput<F, E> = Result<(F, F), StoreError<E>>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires file.slot() <= i32::MAX, old(storage).table().contains_key(file.slot()),
        old(storage).table()[file.slot()].description == file.description(),
    ensures retains(&old(storage).descriptor_actor(),&final(storage).descriptor_actor()),
        match r {
            Ok((original, retained)) => original == file
                && copied(old(storage),final(storage),&file,Ok(retained)),
            Err(StoreError { operation:StoreOperation::Duplicate,source }) =>
                final(storage).table() == old(storage).table().remove(file.slot())
                && copy_then_release::<N,D>(old(storage),final(storage),file,Err(source)),
            _ => false,
        },
))]
pub(super) fn duplicate_input<N, D: Storage<N>>(
    storage: &mut D,
    file: D::File,
) -> DuplicatedInput<D::File, D::Error> {
    match storage.above_stdio(&file) {
        Ok(retained) => Ok((file, retained)),
        Err(source) => {
            proof! { assert(copied(old(storage),storage,&file,Err(source))); }
            storage.release(file);
            Err(StoreError {
                operation: StoreOperation::Duplicate,
                source,
            })
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures stored(old(files)@, final(files)@, contents@, r),
        r matches Err(e) ==> store_error(old(storage),final(storage),name,Some(contents@),e),
        r is Ok ==> store_success(old(storage),final(storage),name,contents@,final(files)@.last()),
))]
pub(super) fn store<N, D: Storage<N>>(
    storage: &mut D,
    files: &mut Vec<D::File>,
    name: N,
    contents: &[u8],
) -> Result<Vec<u8>, StoreError<D::Error>> {
    let mut file = create_input(storage, name)?;
    proof_decl! { let ghost made = *storage; }
    proof! { assert(created(old(storage),storage,name,Ok(file))); }
    if let Err(source) = storage.write_at_zero(&mut file, contents) {
        storage.release(file);
        proof! { assert(storage.table() =~= old(storage).table()); }
        return Err(StoreError {
            operation: StoreOperation::Write,
            source,
        });
    }
    proof_decl! { let ghost filled = file; }
    let (retained, replaced) = if file.raw_slot() < 3 {
        let copied = duplicate_input::<N, D>(storage, file);
        proof! {
            if let Err(error) = &copied {
                assert(storage.table() =~= old(storage).table());
                assert(store_error(old(storage),storage,name,Some(contents@),*error));
            }
        }
        let (original, retained) = copied?;
        (retained, Some(original))
    } else {
        (file, None)
    };
    let path = register(files, retained);
    if let Some(file) = replaced {
        proof! { assert(copied(&made,storage,&filled,Ok(files@.last()))); }
        storage.release(file);
        proof! { assert(copy_then_release::<N,D>(&made,storage,filled,Ok(files@.last()))); }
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
}

/// Why a completed child argument list could not be staged.
#[derive(Debug)]
pub enum StageError<E> {
    /// The syntax refused this zero-based argument index before encoding.
    Word(usize),
    /// Creating, writing or retaining the encoded file failed.
    Store(StoreError<E>),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires can_stage(words,accepts,encode),
    ensures match r {
        Err(i) => i < words.len() && accepted_prefix(words,accepts,i as int)
            && accepts.ensures((&words@[i as int],), false),
        Ok(bytes) => accepted_prefix(words,accepts,words.len() as int) && encode.ensures((words,),bytes),
    },
))]
pub(super) fn accepted_image(
    words: &[Vec<u8>],
    accepts: impl Fn(&Vec<u8>) -> bool,
    encode: impl FnOnce(&[Vec<u8>]) -> Vec<u8>,
) -> Result<Vec<u8>, usize> {
    let first_refusal = words.iter().position(
        #[cfg_attr(verus_keep_ghost, verus_spec(refused: bool =>
            requires accepts.requires((word,)),
            ensures accepts.ensures((word,), !refused),
        ))]
        |word: &Vec<u8>| !accepts(word),
    );
    if let Some(i) = first_refusal {
        return Err(i);
    }
    let bytes = encode(words);
    proof! { assert(encode.ensures((words,), bytes)); }
    Ok(bytes)
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn observed_image<D,T,O>(observe:impl FnOnce(&mut D,&Owners<T>,&Result<Vec<u8>,usize>,Ghost<nat>,&mut O),
        before:&D,after:&D,live:&Owners<T>,image:Result<Vec<u8>,usize>,checked:nat) -> bool {
        exists|used:&mut D,context:&mut O| *used==*before && *final(used)==*after
            && #[trigger] observe.ensures((used,live,&image,Ghost(checked),context),())
    }
}

// A refusal names the first rejected word. An accepted image reaches storage
// once, after the grammar's returning effects have been observed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires can_stage(words,accepts,encode),
        forall|used:&mut D, context:&mut O, image:&Result<Vec<u8>,usize>, n:nat|
            #[trigger] observe.requires((used,old(files),image,Ghost(n),context)),
    ensures {
        let reported = |n,image| observed_image(observe,old(storage),&final(ready)@,old(files),image,n);
        match r {
            Err(StageError::Word(i)) => final(files).0@ == old(files).0@ && *final(storage) == final(ready)@
                && i < words.len() && accepted_prefix(words,accepts,i as int)
                && accepts.ensures((&words@[i as int],),false) && reported(i as nat+1,Err(i)),
            Err(StageError::Store(e)) => final(files).0@ == old(files).0@ && accepted_prefix(words,accepts,words.len() as int)
                && exists|bytes:Vec<u8>| #[trigger] encode.ensures((words,),bytes) && reported(words@.len(),Ok(bytes))
                    && store_error(&final(ready)@,final(storage),name,Some(bytes@),e),
            Ok(path) => accepted_prefix(words,accepts,words.len() as int)
                && exists|bytes:Vec<u8>| #[trigger] encode.ensures((words,),bytes) && reported(words@.len(),Ok(bytes))
                    && stored(old(files).0@,final(files).0@,bytes@,Ok::<_,StoreError<D::Error>>(path))
                    && store_success(&final(ready)@,final(storage),name,bytes@,final(files).0@.last()),
        }
    },
))]
pub(super) fn stage_encoded<N, D: Storage<N>, #[cfg(verus_keep_ghost)] O>(
    storage: &mut D,
    files: &mut Owners<D::File>,
    name: N,
    words: &[Vec<u8>],
    accepts: impl Fn(&Vec<u8>) -> bool,
    encode: impl FnOnce(&[Vec<u8>]) -> Vec<u8>,
    #[cfg(verus_keep_ghost)] observe: impl FnOnce(
        &mut D,
        &Owners<D::File>,
        &Result<Vec<u8>, usize>,
        Ghost<nat>,
        &mut O,
    ),
    #[cfg(verus_keep_ghost)] context: &mut O,
    #[cfg(verus_keep_ghost)] ready: &mut Ghost<D>,
) -> Result<Vec<u8>, StageError<D::Error>> {
    let image = accepted_image(words, accepts, encode);
    #[cfg(verus_keep_ghost)]
    {
        proof_decl! { let ghost before = *storage; }
        proof_decl! { let ghost checked = if let Err(i) = image { i as nat + 1 } else { words@.len() }; }
        observe(
            storage,
            files,
            &image,
            verus_exec_expr!(Ghost(checked)),
            context,
        );
        proof! {
            *ready = Ghost(*storage);
            assert(observed_image(observe,&before,storage,files,image,checked));
        }
    }
    match image {
        Ok(bytes) => match store(storage, &mut files.0, name, &bytes) {
            Ok(path) => Ok(path),
            Err(error) => Err(StageError::Store(error)),
        },
        Err(i) => Err(StageError::Word(i)),
    }
}
