//! Compose regular input reads and anonymous file ownership for the public helpers.

#[cfg(verus_keep_ghost)]
use super::staged::OpenFile;
use super::staged::{self, Storage};
use crate::read_budget::{self, RegularFiles};
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Err(e) => final(files)@ == old(files)@ && (old(storage).creates(name,Err(e))
            && final(storage).releases() == old(storage).releases() || exists|file:D::File|
            #[trigger] old(storage).creates(name,Ok(file)) && old(storage).duplicates(file,Err(e)) &&
                final(storage).releases() == old(storage).releases() + staged::released(file)),
        Ok((path, writer)) => {
            let retained = final(files)@.last();
            &&& final(files)@ == old(files)@.push(retained)
            &&& old(storage).creates(name,Ok(writer)) && old(storage).duplicates(writer,Ok(*retained))
            &&& final(storage).releases() == old(storage).releases()
            &&& staged::names_slot(path@,retained.slot()) && retained.slot() >= 3
            &&& retained.slot() != writer.slot() && retained.description() == writer.description()
            &&& retained.close_on_exec() && writer.close_on_exec()
            &&& retained.bytes().len() == 0 && writer.bytes().len() == 0
            &&& retained.offset() == 0 && writer.offset() == 0
        },
    },
))]
pub(super) fn reserve<N, D: Storage<N>>(
    storage: &mut D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
) -> Result<(Vec<u8>, D::File), D::Error> {
    let file = storage.create(name)?;
    let retained = match storage.above_stdio(&file) {
        Ok(retained) => retained,
        Err(error) => {
            storage.release(file);
            return Err(error);
        }
    };
    let path = staged::register(files, Arc::new(retained));
    Ok((path, file))
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn edited<N,D:Storage<N>,C:FnOnce(&[u8])->Result<Option<Vec<u8>>,D::Error>>(
        storage:&D, name:N, releases:Seq<(u32,int)>,
        before:Seq<Arc<D::File>>, after:Seq<Arc<D::File>>, read:Result<Seq<u8>,D::Error>,
        editor:C, result:Result<Option<Vec<u8>>,D::Error>,
    ) -> bool {
        match read {
            Err(e) => result == Err(e) && after == before,
            Ok(bytes) => exists|input:&[u8],decision:Result<Option<Vec<u8>>,D::Error>|
                input@ == bytes && #[trigger] editor.ensures((input,),decision) &&
                match decision {
                    Err(e) => result == Err(e) && after == before,
                    Ok(None) => result == Ok(None) && after == before,
                    Ok(Some(replacement)) => match result {
                        Ok(None) => false,
                        Ok(Some(path)) => staged::stored(before,after,replacement@,Result::<_,D::Error>::Ok(path)),
                        Err(e) => after == before && staged::store_error(storage,name,replacement@,e,releases),
                    }
                },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(reader).events().len() == 0, forall|input:&[u8]| #[trigger] editor.requires((input,)),
    ensures exists|remaining:usize, read:Result<Seq<u8>,I::Error>|
        #[trigger] read_budget::read_result::<I>(final(reader).events(),path@,usize::MAX,remaining,read)
        && edited(old(storage),name,final(storage).releases().skip(old(storage).releases().len() as int),
            old(files)@,final(files)@,read,editor,r),
))]
pub(super) fn rewrite<
    N,
    I: RegularFiles,
    D: Storage<N, Error = I::Error>,
    C: FnOnce(&[u8]) -> Result<Option<Vec<u8>>, I::Error>,
>(
    reader: &mut I,
    storage: &mut D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
    path: &[u8],
    editor: C,
) -> Result<Option<Vec<u8>>, I::Error> {
    let mut remaining = usize::MAX;
    let read = read_budget::regular(reader, path, &mut remaining);
    let bytes = read?;
    let input = bytes.as_slice();
    let decision = editor(input);
    proof_decl! { let ghost initial = *storage; }
    let result = match decision {
        Err(error) => Err(error),
        Ok(None) => Ok(None),
        Ok(Some(replacement)) => Ok(Some(staged::store(storage, files, name, &replacement)?)),
    };
    proof! {
        assert(editor.ensures((input,),decision));
        assert(edited(&initial,name,storage.releases().skip(initial.releases().len() as int),
            old(files)@,files@,Ok(bytes@),editor,result));
    }
    result
}
