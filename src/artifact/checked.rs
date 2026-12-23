//! Lend this file only after admission has confirmed the expected length.

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use {
    super::{Artifact, FileInspection, admission, admission_error},
    std::{fs::File as StdFile, io::Error},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) trait Editor: FnOnce(&mut Artifact<'_>) -> Result<(), Error> {}
#[cfg(not(verus_keep_ghost))]
impl<C: FnOnce(&mut Artifact<'_>) -> Result<(), Error>> Editor for C {}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires abi == installed::abi(),
    ensures crate::native_commit::retains(old(io),final(io)),
        edit_observed(abi,old(io).history(),current_slots(old(io)),final(io),key(file),expected,editor,r),
        retains(old(io),final(io),installed::slot(file)),
))]
pub(crate) fn edit_checked<C: Editor>(
    #[cfg(verus_keep_ghost)] io: &mut C::Io,
    #[cfg(verus_keep_ghost)] abi: Abi,
    file: &StdFile,
    expected: u64,
    editor: C,
) -> Result<Result<(), Error>, Error> {
    #[cfg(not(verus_keep_ghost))]
    let io = &mut FileInspection;
    proof_decl! { let ghost baseline = *io; }
    let observed = admission::admit(io, file, Some(expected));
    proof_decl! { let ghost prepared = *io; }
    let result = match observed {
        Ok(size) => {
            #[cfg(verus_keep_ghost)]
            let reply = editor.invoke(
                io,
                &descriptor(file),
                size,
                verus_exec_expr!(Ghost((abi, baseline))),
            );
            #[cfg(not(verus_keep_ghost))]
            let reply = Artifact::edit_file(file, size, editor);
            Ok(reply)
        }
        Err(error) => {
            #[cfg(verus_keep_ghost)]
            editor.discard(io, Some(&descriptor(file)));
            #[cfg(not(verus_keep_ghost))]
            drop(editor);
            Err(admission_error(error))
        }
    };
    proof! {
        retain_loan(&baseline,&prepared,io,installed::slot(file));
        assert(admitted(&baseline,&prepared,abi,key(file),expected,observed));
        assert(edit_at(abi,baseline.history(),io,key(file),expected,editor,&prepared,result));
    }
    result
}
