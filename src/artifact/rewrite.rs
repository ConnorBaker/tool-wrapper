//! Apply a whole-artifact callback to a fixed buffer or a positioned file snapshot.

#[cfg(not(verus_keep_ghost))]
use super::storage::{FileStorage, Positioned};
#[cfg(verus_keep_ghost)]
use crate::artifact_storage::{FileStorage, Positioned};
#[cfg(verus_keep_ghost)]
use crate::file_bytes::positioned_write;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Decision<E> = Result<Option<Vec<u8>>, E>;

proof_trait! {
    trait FixedSizeError: Sized {
        spec { spec fn length_error() -> Self; }
        fn wrong_length() -> (r: Self) { ensures r == Self::length_error(), }
    }
}

verus! {
    // No receipt means that the mode check or snapshot failed before the call.
    pub(super) type Actual<E> = Option<(Seq<u8>, Decision<E>)>;

    #[verifier::prophetic]
    pub(super) open spec fn callable<E,C:FnOnce(&[u8])->Decision<E>>(edit:C, input:Seq<u8>) -> bool {
        forall|s:&[u8]| s@ == input ==> #[trigger] edit.requires((s,))
    }

    #[verifier::prophetic]
    pub(super) open spec fn returned<E,C:FnOnce(&[u8])->Decision<E>>(edit:C, input:Seq<u8>, reply:Decision<E>) -> bool {
        exists|s:&[u8]| s@ == input && #[trigger] edit.ensures((s,),reply)
    }

    #[verifier::prophetic]
    pub(super) open spec fn fixed<E:FixedSizeError,C:FnOnce(&[u8])->Decision<E>>(
        edit:C, actual:Actual<E>, before:Seq<u8>, after:Seq<u8>, r:Result<(),E>,
    ) -> bool {
        actual matches Some((input,reply)) && input == before && returned(edit,input,reply) && match reply {
            Err(e) => r == Err(e) && after == before,
            Ok(None) => r == Ok(()) && after == before,
            Ok(Some(bytes)) => if bytes.len() == before.len() {
                r == Ok(()) && after == bytes@
            } else { r == Err(E::length_error()) && after == before },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires callable(edit,snapshot@), old(actual)@ is None,
    ensures final(actual)@ == Some((snapshot@,r)), returned(edit,snapshot@,r),
))]
fn call<E, C: FnOnce(&[u8]) -> Decision<E>>(
    edit: C,
    snapshot: &[u8],
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<Actual<E>>,
) -> Decision<E> {
    let reply = edit(snapshot);
    proof! { *actual = Ghost(Some((snapshot@,reply))); }
    reply
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires callable(edit,old(output)@), old(actual)@ is None,
    ensures fixed(edit,final(actual)@,old(output)@,final(output)@,r),
))]
pub(super) fn borrowed<E: FixedSizeError, C: FnOnce(&[u8]) -> Decision<E>>(
    output: &mut [u8],
    edit: C,
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<Actual<E>>,
) -> Result<(), E> {
    if let Some(bytes) = call(
        edit,
        output,
        #[cfg(verus_keep_ghost)]
        actual,
    )? {
        if bytes.len() != output.len() {
            return Err(E::wrong_length());
        }
        output.copy_from_slice(&bytes);
    }
    Ok(())
}

verus! {
    pub(super) open spec fn resized(image: Seq<u8>, size: u64) -> Seq<u8> {
        Seq::new(size as nat, |i: int| if i < image.len() { image[i] } else { 0u8 })
    }
}

#[cfg(verus_keep_ghost)]
proof_trait! {
    trait RetireEditor<F: Positioned, C> {
        spec {
            spec fn ready(&self, loan: &Self::Loan, descriptor: Option<(u32,int,int,bool)>) -> bool;
            spec fn completed(&self, end: &Self, loan: &Self::Loan, file: &F, unused: Option<C>) -> bool;
        }
        type Loan;
        fn discard(&mut self, loan: &Self::Loan, file: &F, edit: C) -> (r: ()) {
            requires old(self).ready(loan,file.descriptor()),
            ensures old(self).completed(final(self), loan, file, Some(edit)),
        }
        fn finish(&mut self, loan: &Self::Loan, file: &F) -> (r: ()) {
            requires old(self).ready(loan,file.descriptor()),
            ensures old(self).completed(final(self), loan, file, None),
        }
    }
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn file_finished<F:Positioned,C:FnOnce(&[u8])->Decision<F::Error>>(
        before:&FileStorage<F>, after:&FileStorage<F>, edit:C, actual:Actual<F::Error>, r:Result<(),F::Error>,
    ) -> bool {
        &&& before.file.descriptor() == after.file.descriptor()
        &&& before.file.buffered() == after.file.buffered()
        &&& before.file.retained(&after.file)
        &&& exists|checked:F,gate:Result<(),F::Error>|
            #[trigger] before.file.mode_checked(&checked,gate) &&
            match gate {
                Err(e) => r == Err(e) && after.file == checked && after.size == before.size && actual is None
                    && after.file.image() == before.file.image(),
                Ok(()) => exists|snap:F,read:Result<Vec<u8>,F::Error>|
                    #[trigger] checked.range_read(&snap,0,before.size,read) &&
                    match read {
                        Err(e) => r == Err(e) && after.file == snap && after.size == before.size && actual is None
                            && after.file.image() == before.file.image(),
                        Ok(bytes) => actual matches Some((input,reply)) && input == bytes@ && input == before.file.image()
                            && returned(edit,input,reply) && match reply {
                                Err(e) => r == Err(e) && after.file == snap && after.size == before.size
                                    && after.file.image() == before.file.image(),
                                Ok(None) => r == Ok(()) && after.file == snap && after.size == before.size
                                    && after.file.image() == before.file.image(),
                                Ok(Some(bytes)) => exists|sized:F,resize:Result<(),F::Error>|
                                    #[trigger] replacement(before,after,&snap,&sized,resize,bytes@,r),
                            },
                    },
            }
    }

    pub(super) open spec fn replacement<F:Positioned>(
        before:&FileStorage<F>, after:&FileStorage<F>, snap:&F, sized:&F,
        resize:Result<(),F::Error>, bytes:Seq<u8>, r:Result<(),F::Error>,
    ) -> bool {
        let wanted = bytes.len() as u64;
        &&& if wanted == before.size { *sized == *snap && resize is Ok }
            else { snap.resize_observed(sized,wanted,resize) }
        &&& match resize {
            Err(e) => r == Err(e) && after.size == before.size && after.file == *sized
                && after.file.image() == before.file.image(),
            Ok(()) => after.size == wanted && sized.range_written(&after.file,0,bytes,r)
                && positioned_write(resized(before.file.image(),wanted),0,bytes,after.file.image(),before.file.buffered(),r),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(open).file.ready(), old(open).size == old(open).file.image().len(), old(actual)@ is None,
        callable(edit,old(open).file.image()), old(on).ready(loan,old(open).file.descriptor()),
    ensures final(open).file.ready(), final(open).size == final(open).file.image().len(),
        file_finished(old(open),final(open),edit,final(actual)@,r),
        old(on).completed(final(on),loan,&final(open).file,if final(actual)@ is None { Some(edit) } else { None }),
))]
pub(super) fn file<
    F: Positioned,
    C: FnOnce(&[u8]) -> Decision<F::Error>,
    #[cfg(verus_keep_ghost)] R: RetireEditor<F, C>,
>(
    open: &mut FileStorage<F>,
    edit: C,
    #[cfg(verus_keep_ghost)] on: &mut R,
    #[cfg(verus_keep_ghost)] loan: &R::Loan,
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<Actual<F::Error>>,
) -> Result<(), F::Error> {
    let gate = open.file.check_mode();
    proof_decl! { let ghost checked = open.file; }
    let snapshot = match gate {
        Ok(()) => open.file.read_owned(0, open.size),
        Err(error) => Err(error),
    };
    proof_decl! { let ghost snap = open.file; }
    let snapshot = match snapshot {
        Ok(bytes) => bytes,
        Err(error) => {
            #[cfg(not(verus_keep_ghost))]
            drop(edit);
            #[cfg(verus_keep_ghost)]
            on.discard(loan, &open.file, edit);
            proof! {
                assert(old(open).file.mode_checked(&checked,gate));
                if gate is Ok {
                    old(open).file.retained_through(&checked,&snap);
                    assert(checked.range_read(&snap,0,old(open).size,Err(error)));
                }
            }
            return Err(error);
        }
    };
    proof! {
        assert(gate is Ok);
        assert(checked.range_read(&snap,0,old(open).size,Ok(snapshot)));
        old(open).file.retained_through(&checked,&snap);
        assert(snapshot@ =~= old(open).file.image());
    }
    let reply = call(
        edit,
        &snapshot,
        #[cfg(verus_keep_ghost)]
        actual,
    );
    drop(snapshot);
    let result = match reply {
        Err(error) => Err(error),
        Ok(None) => Ok(()),
        Ok(Some(bytes)) => {
            let new_size = bytes.len() as u64;
            let resize = if open.size == new_size {
                Ok(())
            } else {
                open.file.resize(new_size)
            };
            proof_decl! { let ghost sized = open.file; }
            let res = match resize {
                Err(error) => Err(error),
                Ok(()) => {
                    open.size = new_size;
                    open.file.write_range(0, &bytes)
                }
            };
            proof! {
                if old(open).size != new_size {
                    old(open).file.retained_through(&snap,&sized);
                }
                if resize is Ok {
                    old(open).file.retained_through(&sized,&open.file);
                    assert(sized.image() =~= resized(old(open).file.image(),new_size));
                }
                assert(replacement(old(open),open,&snap,&sized,resize,bytes@,res));
                assert(file_finished(old(open),open,edit,actual@,res));
            }
            res
        }
    };
    #[cfg(verus_keep_ghost)]
    on.finish(loan, &open.file);
    proof! { assert(old(open).file.mode_checked(&checked, gate)); }
    result
}
