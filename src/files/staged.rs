//! Store and retain the open files named in arguments.

#[cfg(verus_keep_ghost)]
use crate::command_drop::{append_close, batch_close, batch_result};
pub(crate) use crate::inheritance::OpenFile;
#[cfg(verus_keep_ghost)]
use crate::inheritance::{Descriptor, DescriptorTable};
use crate::installed_open as installed;
#[cfg(verus_keep_ghost)]
use crate::native_commit::{current_slots as table, restored_slots, retain, retains};
#[cfg(verus_keep_ghost)]
use crate::{
    native_direct_output::PathIo,
    response_stage::{self, appended, closed, copied, created, written},
};
use std::{ffi::CStr, fs::File};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// The failed step of retaining an anonymous input.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(verus_keep_ghost), derive(Eq, PartialEq))]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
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
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub struct StoreError {
    /// Which operation failed, independent of its error code.
    pub operation: StoreOperation,
    /// The original error from that operation.
    pub source: std::io::Error,
}

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.source.fmt(f)
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::error::Error for StoreError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.source)
    }
}

/// Owns anonymous files named in arguments. Commands prepared by
/// `Tool::command_prepared` inherit them and keep their descriptor paths valid.
pub struct InputFiles(pub(crate) Vec<File>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for InputFiles {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures empty_owners(r),))]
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

verus! {
    pub(crate) open spec fn same_descriptor<F: OpenFile + ?Sized>(before: &F, after: &F) -> bool {
        &&& after.slot() == before.slot() && after.description() == before.description()
        &&& after.offset() == before.offset() && after.close_on_exec() == before.close_on_exec()
    }

    pub open(crate) spec fn empty_owners(files:InputFiles) -> bool { files.0@ == Seq::<File>::empty() }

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
fn register(files: &mut Vec<File>, file: File) -> Vec<u8> {
    let path = slot_path(file.raw_slot());
    files.push(file);
    path
}

verus! {
    pub(super) open spec fn copy_then_release<D:PathIo>(
        storage:&D, end:&D, file:File, result:Result<File,std::io::Error>,
    ) -> bool {
        exists|copy:D| #[trigger] copied(storage,&copy,&file,result)
            && closed(&copy,end,file)
    }

    // None requests a separate writer. Some(empty) requests a finished, empty input.
    pub(super) open spec fn store_error<D:PathIo>(
        storage:&D, end:&D, name: &CStr, image:Option<Seq<u8>>, failure:StoreError,
    ) -> bool {
        restored_slots(storage,end) && failed_attempt(storage,end,name,image,failure)
    }

    pub(super) open spec fn failed_attempt<D:PathIo>(
        storage:&D, end:&D, name:&CStr, image:Option<Seq<u8>>, failure:StoreError,
    ) -> bool {
        match failure.operation {
            StoreOperation::Create => created(storage,end,name,Err(failure.source)),
            StoreOperation::Write => image matches Some(bytes) && exists|made:D,empty:File,partial:File|
                #[trigger] created(storage,&made,name,Ok(empty))
                && written(empty,partial,bytes,Err(failure.source))
                && #[trigger] closed(&made,end,partial),
            StoreOperation::Duplicate => match image {
                None => exists|made:D,writer:File| #[trigger] created(storage,&made,name,Ok(writer))
                    && copy_then_release(&made,end,writer,Err(failure.source)),
                Some(bytes) => exists|made:D,empty:File,filled:File|
                    #[trigger] created(storage,&made,name,Ok(empty))
                    && written(empty,filled,bytes,Ok(())) && filled.slot()<3
                    && #[trigger] copy_then_release(&made,end,filled,Err(failure.source)),
            },
        }
    }

    // One registration establishes the caller's returned path, the new
    // owner and its entire write and relocation history together.
    pub(super) open spec fn registered<D:PathIo>(
        storage:&D, end:&D, name:&CStr, before:Seq<File>, after:Seq<File>,
        bytes:Seq<u8>, path:Seq<u8>,
    ) -> bool {
        let retained=after.last();
        &&& after == before.push(retained)
        &&& retained.bytes()==bytes && retained.offset()==0 && retained.close_on_exec()
        &&& retained.slot()>=3 && names_slot(path,retained.slot())
        &&& appended(storage,end,retained.slot(),None)
        &&& !table(storage).contains_key(retained.slot())
        &&& table(end)[retained.slot()] == Descriptor {
            description:retained.description(), close_on_exec:true, directory:None }
        &&& exists|made:D, empty:File, filled:File|
            #[trigger] created(storage,&made,name,Ok(empty)) &&
            #[trigger] written(empty,filled,bytes,Ok(())) &&
            if filled.slot() < 3 { copy_then_release(&made,end,filled,Ok(retained)) }
            else { retained == filled && *end == made }
    }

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

    pub(super) open spec fn released<D:PathIo>(files:Seq<File>,before:&D,after:&D) -> bool {
        &&& retains(before,after)
        &&& batch_close(after,files,before.history().len() as int,after.history().len() as int)
        &&& table(after) =~= table(before).remove_keys(owner_slots(files).to_set())
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires file.slot()<=i32::MAX, table(old(storage)).contains_key(file.slot()),
        table(old(storage))[file.slot()].description==file.description(),
    ensures closed(old(storage),final(storage),file),
))]
fn release<#[cfg(verus_keep_ghost)] D: PathIo>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    file: File,
) {
    installed::retire_file(
        file,
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        let prior = old(storage);
        assert(storage.slots_at(prior.history().len() as int)==table(prior));
        response_stage::slot_number(&file);
        crate::command_drop::kept_on_close(prior,storage,file.slot(),file.description());
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires occupied(files.0@,table(old(storage))), owner_slots(files.0@).no_duplicates(),
    ensures released(files.0@,old(storage),final(storage)),
        files.0@.len()==0 ==> *old(storage)==*final(storage),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn retire<#[cfg(verus_keep_ghost)] D: PathIo>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    files: InputFiles,
) {
    proof_decl! { let ghost all = files.0@; }
    proof! {
        assert(all.take(all.len() as int) =~= all);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant iter.iter.obeys_prophetic_iter_laws(), iter.seq() == all,
            occupied(all.skip(iter.index()),table(storage)), iter.index()==0 ==> *storage==*old(storage),
            retains(old(storage),storage),
            batch_close(storage,all.take(iter.index()),old(storage).history().len() as int,storage.history().len() as int),
        ensures all.len()==0 ==> *storage==*old(storage),
    ))]
    for file in files.0 {
        proof_decl! { let ghost i = iter.index(); let ghost before = *storage; }
        proof! { assert(all.skip(i)[0] == file); }
        with_actor!(storage, release(file));
        proof! {
            assert forall|j:int| 0<=j<all.skip(i+1).len() implies {
                let live = #[trigger] all.skip(i+1)[j];
                &&& live.slot() <= i32::MAX
                &&& table(storage).contains_key(live.slot())
                &&& table(storage)[live.slot()].description == live.description()
            } by {
                assert(all.skip(i+1)[j] == all.skip(i)[j+1]);
                assert(owner_slots(all)[i+j+1] != owner_slots(all)[i]);
            }
            assert(all.take(i+1) =~= all.take(i).push(file));
            append_close(&before,storage,all.take(i),file,old(storage).history().len() as int);
            retain(old(storage),&before,storage);
        }
    }
    proof! { batch_result(storage,all,old(storage).history().len() as int,storage.history().len() as int); }
}

verus! {
    pub closed spec fn anonymous<D:PathIo>(
        before:&D, after:&D, name:&CStr, result:std::io::Result<File>,
    ) -> bool {
        created(before,after,name,result)
    }
}

/// Create an empty, seekable file with close-on-exec set. It can be passed
/// to `Command` as standard I/O without inheriting its original descriptor.
///
/// # Errors
/// Returns an error if the kernel cannot create the anonymous file.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures anonymous(old(storage),final(storage),name,r),
))]
pub fn anonymous_file<#[cfg(verus_keep_ghost)] D: PathIo>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    name: &CStr,
) -> std::io::Result<File> {
    let reply = installed::memfd_file(
        name,
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        if let Ok(file) = &reply {
            let prior = table(old(storage));
            let entry = Descriptor { description:file.description(), close_on_exec:true, directory:None };
            assert((1u32 & 1u32) == 1u32) by (bit_vector);
            assert(table(storage) =~= prior.insert(file.slot(),entry));
            assert forall|s:u32| prior.contains_key(s) implies
                (#[trigger] prior[s]).description != file.description() by {
                assert(table(old(storage)).contains_key(s));
            }
        }
    }
    reply
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures retains(old(storage),final(storage)),
        match r {
            Ok(file) => created(old(storage),final(storage),name,Ok(file)),
            Err(StoreError { operation:StoreOperation::Create,source }) =>
                created(old(storage),final(storage),name,Err(source)),
            _ => false,
        },
))]
fn create_input<#[cfg(verus_keep_ghost)] D: PathIo>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    name: &CStr,
) -> Result<File, StoreError> {
    match with_actor!(storage, anonymous_file(name)) {
        Ok(file) => Ok(file),
        Err(source) => Err(StoreError {
            operation: StoreOperation::Create,
            source,
        }),
    }
}

type ReservedInput = Result<(Vec<u8>, File), StoreError>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires file.slot() <= i32::MAX, table(old(storage)).contains_key(file.slot()),
        table(old(storage))[file.slot()].description == file.description(),
    ensures retains(old(storage),final(storage)),
        match r {
            Ok((path, original)) => original == file
                && final(files)@ == old(files)@.push(final(files)@.last())
                && names_slot(path@,final(files)@.last().slot())
                && copied(old(storage),final(storage),&file,Ok(final(files)@.last())),
            Err(StoreError { operation:StoreOperation::Duplicate,source }) =>
                final(files)@ == old(files)@
                && table(final(storage)) == table(old(storage)).remove(file.slot())
                && copy_then_release(old(storage),final(storage),file,Err(source)),
            _ => false,
        },
))]
fn register_duplicate<#[cfg(verus_keep_ghost)] D: PathIo>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    files: &mut Vec<File>,
    file: File,
) -> ReservedInput {
    let reply = installed::duplicate_file(
        &file,
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        response_stage::slot_number(&file);
        assert(copied(old(storage),storage,&file,reply));
    }
    match reply {
        Ok(retained) => Ok((register(files, retained), file)),
        Err(source) => {
            proof! { assert(copied(old(storage),storage,&file,Err(source))); }
            with_actor!(storage, release(file));
            Err(StoreError {
                operation: StoreOperation::Duplicate,
                source,
            })
        }
    }
}

verus! {
    pub open(crate) spec fn staged<D:PathIo>(
        storage:&D, end:&D, name:&CStr, files:InputFiles, out:InputFiles,
        contents:Seq<u8>, r:Result<Vec<u8>,StoreError>,
    ) -> bool {
        match r {
            Ok(path) => registered(storage,end,name,files.0@,out.0@,contents,path@),
            Err(e) => out.0@==files.0@ && store_error(storage,end,name,Some(contents),e),
        }
    }

    pub open(crate) spec fn reserved<D:PathIo>(
        storage:&D, end:&D, name: &CStr, files:InputFiles, out:InputFiles,
        r:ReservedInput,
    ) -> bool {
        let before=files.0@;
        let after=out.0@;
        match r {
            Err(e) => after == before && store_error(storage,end,name,None,e),
            Ok((path, writer)) => {
                let retained = after.last();
                &&& after == before.push(retained)
                &&& appended(storage,end,retained.slot(),Some(writer.slot()))
                &&& !table(storage).contains_key(writer.slot())
                &&& !table(storage).contains_key(retained.slot())
                &&& exists|made:D| #[trigger] created(storage,&made,name,Ok(writer))
                    && copied(&made,end,&writer,Ok(retained))
                &&& names_slot(path@,retained.slot()) && duplicate_of(&writer,&retained)
                &&& writer.close_on_exec() && writer.bytes().len() == 0 && writer.offset() == 0
            },
        }
    }
}

impl InputFiles {
    /// Store the contents and return the inherited file's path as argument bytes.
    ///
    /// # Errors
    /// Identifies the failed create, write or duplicate operation and its original error.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures staged(old(storage),final(storage),name,*old(self),*final(self),contents@,r),
    ))]
    pub fn stage<#[cfg(verus_keep_ghost)] D: PathIo>(
        &mut self,
        #[cfg(verus_keep_ghost)] storage: &mut D,
        name: &CStr,
        contents: &[u8],
    ) -> Result<Vec<u8>, StoreError> {
        let mut file = with_actor!(storage, create_input(name))?;
        proof_decl! { let ghost made = *storage; let ghost empty = file; }
        proof! { assert(created(old(storage),storage,name,Ok(file))); }
        let write = installed::write_at(&mut file, contents, 0);
        proof! {
            let outcome = response_stage::write_result(write);
            crate::artifact_exact_write::fill(&empty,&file,contents@,outcome);
            if let Err(e)=&write {
                crate::artifact_exact_write::pwrite::failed_fill(&empty,&file,contents@,outcome->Err_0);
                assert(response_stage::write_error(outcome->Err_0,*e));
            }
        }
        if let Err(source) = write {
            proof! { assert(written(empty,file,contents@,Err(source))); }
            with_actor!(storage, release(file));
            proof! { assert(table(storage) =~= table(old(storage))); }
            return Err(StoreError {
                operation: StoreOperation::Write,
                source,
            });
        }
        proof! { assert(written(empty,file,contents@,Ok(()))); }
        if file.raw_slot() >= 3 {
            return Ok(register(&mut self.0, file));
        }
        proof_decl! { let ghost filled = file; }
        let registered = with_actor!(storage, register_duplicate(&mut self.0, file));
        proof! { if registered is Err { assert(table(storage) =~= table(old(storage))); } }
        let (path, original) = registered?;
        with_actor!(storage, release(original));
        proof! {
            let kept = self.0@.last();
            assert(copy_then_release(&made,storage,filled,Ok(kept)));
            let end = table(storage);
            assert(end =~= table(old(storage)).insert(kept.slot(),end[kept.slot()]));
            assert(appended(old(storage),storage,kept.slot(),None));
        }
        Ok(path)
    }

    /// Reserve a path now and fill it through the returned handle before launch.
    /// Positioned writes leave the command's file offset at the beginning.
    ///
    /// # Errors
    /// Identifies a failed create or duplicate operation. This method never writes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures reserved(old(storage),final(storage),name,*old(self),*final(self),r),
    ))]
    pub fn reserve<#[cfg(verus_keep_ghost)] D: PathIo>(
        &mut self,
        #[cfg(verus_keep_ghost)] storage: &mut D,
        name: &CStr,
    ) -> Result<(Vec<u8>, File), StoreError> {
        let file = with_actor!(storage, create_input(name))?;
        proof_decl! { let ghost made = *storage; }
        proof! { assert(created(old(storage),storage,name,Ok(file))); }
        let copied = with_actor!(storage, register_duplicate(&mut self.0, file));
        proof! {
            retain(old(storage),&made,storage);
            if copied is Err { assert(table(storage) =~= table(old(storage))); }
        }
        copied
    }
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn accepted_prefix(words:&[Vec<u8>], test:impl Fn(&Vec<u8>)->bool, n:int) -> bool {
        forall|i:int| #![trigger words@[i]] 0 <= i < n ==> test.ensures((&words@[i],), true)
    }

    #[verifier::prophetic]
    pub(super) open spec fn can_stage(words:&[Vec<u8>], test:impl Fn(&Vec<u8>)->bool,
        encode:impl FnOnce(&[Vec<u8>])->Vec<u8>) -> bool {
        &&& forall|i:int| #![trigger words@[i]] 0 <= i < words.len() ==> test.requires((&words@[i],))
        &&& accepted_prefix(words,test,words.len() as int) ==> encode.requires((words,))
    }
}

/// Why a completed child argument list could not be staged.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub enum StageError {
    /// The syntax refused this zero-based argument index before encoding.
    Word(usize),
    /// Creating, writing or retaining the encoded file failed.
    Store(StoreError),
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
