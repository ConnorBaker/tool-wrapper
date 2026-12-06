//! Commit or roll back the resources owned by one argument group.

use std::ops::ControlFlow;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == decision, final(staged)@.len() == 0,
        final(retained)@ == if decision matches Ok(ControlFlow::Continue(Some(_))) {
            old(retained)@ + old(staged)@
        } else {
            old(retained)@
        },
))]
pub(super) fn finish_group<T, R, E>(
    retained: &mut Vec<T>,
    staged: &mut Vec<T>,
    decision: Result<ControlFlow<(), Option<R>>, E>,
) -> Result<ControlFlow<(), Option<R>>, E> {
    if matches!(decision, Ok(ControlFlow::Continue(Some(_)))) {
        retained.append(staged);
    } else {
        staged.clear();
    }
    decision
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const PROC_SELF_FD: &[u8; 14] = b"/proc/self/fd/";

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
        }
        type File: OpenFile;
        type Error;
        fn above_stdio(&self, file: &Self::File) -> (r: Result<Self::File, Self::Error>) {
            ensures self.duplicates(*file,r), r matches Ok(new_file) ==> new_file.slot() >= 3 && new_file.slot() != file.slot()
                && new_file.close_on_exec() && new_file.description() == file.description()
                && new_file.bytes() == file.bytes() && new_file.offset() == file.offset(),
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
                r is Ok ==> final(file).bytes() == contents@
                && final(file).description() == old(file).description() && final(file).slot() == old(file).slot()
                && final(file).offset() == old(file).offset()
                && final(file).close_on_exec() == old(file).close_on_exec(),
        }
    }
}

verus! {
    pub(super) open spec fn store_error<N,D:Storage<N>>(storage:&D, name:N, bytes:Seq<u8>, error:D::Error) -> bool {
        storage.creates(name,Err(error)) || exists|empty:D::File|
            #[trigger] storage.creates(name,Ok(empty)) && (
                storage.writes(empty,bytes,Err(error)) || exists|filled:D::File|
                    #[trigger] storage.writes(empty,bytes,Ok(filled)) && filled.slot() < 3 &&
                        storage.duplicates(filled,Err(error)))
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
        r matches Err(e) ==> store_error(storage,name,contents@,e),
        r is Ok ==> exists|empty:D::File, filled:D::File|
            #[trigger] storage.creates(name, Ok(empty)) &&
            #[trigger] storage.writes(empty, contents@, Ok(filled)) && {
                let retained = *final(files)@.last();
                if filled.slot() < 3 { storage.duplicates(filled, Ok(retained)) } else { retained == filled }
            },
))]
pub(super) fn store<N, D: Storage<N>>(
    storage: &D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
    contents: &[u8],
) -> Result<Vec<u8>, D::Error> {
    let mut file = storage.create(name)?;
    storage.write_at_zero(&mut file, contents)?;
    let file = if file.raw_slot() < 3 {
        storage.above_stdio(&file)?
    } else {
        file
    };
    Ok(register(files, Arc::new(file)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires encode.requires((words,)),
        forall|i: int| 0 <= i < words.len() ==> accepts.requires((&(#[trigger] words@[i]),)),
    ensures match r {
        Ok(None) => final(files)@ == old(files)@ &&
            exists|i: int| 0 <= i < words.len() && accepts.ensures((&(#[trigger] words@[i]),), false),
        Err(_) => final(files)@ == old(files)@,
        Ok(Some(path)) => {
            &&& forall|i: int| 0 <= i < words.len() ==> accepts.ensures((&(#[trigger] words@[i]),), true)
            &&& exists|bytes: Vec<u8>| #[trigger] encode.ensures((words,), bytes) &&
                stored(old(files)@, final(files)@, bytes@, Result::<_, D::Error>::Ok(path))
        },
    },
))]
pub(super) fn encode_store<N, D: Storage<N>>(
    storage: &D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
    words: &[Vec<u8>],
    accepts: impl Fn(&Vec<u8>) -> bool,
    encode: impl FnOnce(&[Vec<u8>]) -> Vec<u8>,
) -> Result<Option<Vec<u8>>, D::Error> {
    if !words.iter().all(accepts) {
        return Ok(None);
    }
    let bytes = encode(words);
    let path = store(storage, files, name, &bytes)?;
    proof! { assert(encode.ensures((words,), bytes)); }
    Ok(Some(path))
}
