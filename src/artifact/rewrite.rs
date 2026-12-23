//! Apply a whole-artifact callback to a positioned file snapshot.

#[cfg(verus_keep_ghost)]
use crate::file_bytes::positioned_write;
#[cfg(verus_keep_ghost)]
use crate::{
    elf_exact_read::Allocator,
    native_artifact::{Artifact, Backing, EditIo, Error, Kernel, binding, completed, finish},
    native_commit::File,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use {super::Artifact, std::io::Error};

pub(super) type Decision<E> = Result<Option<Vec<u8>>, E>;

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

    pub(super) open spec fn resized(image: Seq<u8>, size: u64) -> Seq<u8> {
        Seq::new(size as nat, |i: int| if i < image.len() { image[i] } else { 0u8 })
    }

    #[verifier::prophetic]
    pub(super) open spec fn file_finished<K:Kernel,A:Allocator,C:FnOnce(&[u8])->Decision<Error>>(
        before:&Artifact<K,A>, after:&Artifact<K,A>, edit:C, actual:Actual<Error>, r:Result<(),Error>,
    ) -> bool {
        &&& before.file.descriptor() == after.file.descriptor()
        &&& before.file.buffered() == after.file.buffered()
        &&& before.file.retained(&after.file)
        &&& exists|checked:Backing<K,A>,gate:Result<(),Error>|
            #[trigger] before.file.mode_checked(&checked,gate) &&
            match gate {
                Err(e) => r == Err(e) && after.file == checked && after.size == before.size && actual is None
                    && after.file.image() == before.file.image(),
                Ok(()) => exists|snap:Backing<K,A>,read:Result<Vec<u8>,Error>|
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
                                Ok(Some(bytes)) => exists|sized:Backing<K,A>,resize:Result<(),Error>|
                                    #[trigger] replacement(before,after,&snap,&sized,resize,bytes@,r),
                            },
                    },
            }
    }

    pub(super) open spec fn replacement<K:Kernel,A:Allocator>(
        before:&Artifact<K,A>, after:&Artifact<K,A>, snap:&Backing<K,A>, sized:&Backing<K,A>,
        resize:Result<(),Error>, bytes:Seq<u8>, r:Result<(),Error>,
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

    impl<K:Kernel,A:Allocator> Artifact<K,A> {
        #[verifier::prophetic]
        pub open(crate) spec fn editable<C:FnOnce(&[u8])->Decision<Error>, R:EditIo<Kernel=K,Allocator=A>>(
            &self, edit:C, on:&R, loan:&File) -> bool {
            callable(edit,self.image()) && binding(on,*loan,self.descriptor())
        }

        #[verifier::prophetic]
        pub open(crate) spec fn rewritten<C:FnOnce(&[u8])->Decision<Error>, R:EditIo<Kernel=K,Allocator=A>>(
            &self, end:&Self, edit:C, on:&R, retired:&R, loan:&File, actual:Actual<Error>, r:Result<(),Error>,
        ) -> bool {
            file_finished(self,end,edit,actual,r) &&
                completed(on,retired,loan,&end.file,if actual is None { Some(edit) } else { None })
        }
    }
}

impl<#[cfg(verus_keep_ghost)] K: Kernel, #[cfg(verus_keep_ghost)] A: Allocator> artifact!() {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
        ensures old(self).file.resize_observed(&final(self).file,size,r),
            final(self).file.ready(), old(self).size == final(self).size,
    ))]
    fn resize(&mut self, size: u64) -> Result<(), Error> {
        proof! {
            reveal(crate::native_artifact::resize_attempt);
            reveal(crate::native_artifact::truncate_effect);
        }
        self.check_edit_mode()?;
        proof_decl! { let ghost checked = self.file.kernel; }
        let r = self.file.set_len(size);
        proof! {
            assert(crate::native_artifact::truncate_effect(checked,self.file.kernel,size,r));
        }
        r
    }

    /// Offer a complete snapshot to the editor. Only a replacement changes the file.
    ///
    /// # Errors
    /// Propagates the first mode, read, editor, resize or write error. A failed
    /// write may leave the file resized and partially written.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(), old(actual)@ is None, old(self).editable(edit,old(on),loan),
        ensures final(self).ready(), old(self).rewritten(final(self),edit,old(on),final(on),loan,final(actual)@,r),
    ))]
    pub fn rewrite<
        C: FnOnce(&[u8]) -> Decision<Error>,
        #[cfg(verus_keep_ghost)] R: EditIo<Kernel = K, Allocator = A>,
    >(
        &mut self,
        edit: C,
        #[cfg(verus_keep_ghost)] on: &mut R,
        #[cfg(verus_keep_ghost)] loan: &File,
        #[cfg(verus_keep_ghost)] actual: &mut Ghost<Actual<Error>>,
    ) -> Result<(), Error> {
        let gate = self.check_edit_mode();
        proof_decl! { let ghost checked = self.file; }
        let snapshot = match gate {
            Ok(()) => self.read(0, self.size),
            Err(error) => Err(error),
        };
        proof_decl! { let ghost snap = self.file; }
        let snapshot = match snapshot {
            Ok(bytes) => bytes,
            Err(error) => {
                #[cfg(not(verus_keep_ghost))]
                drop(edit);
                #[cfg(verus_keep_ghost)]
                finish(on, loan, &self.file, Some(edit));
                proof! {
                    assert(old(self).file.mode_checked(&checked,gate));
                    if gate is Ok {
                        assert(checked.range_read(&snap,0,old(self).size,Err(error)));
                    }
                    assert(file_finished(old(self),self,edit,None,Err(error)));
                }
                return Err(error);
            }
        };
        proof! {
            assert(gate is Ok);
            assert(checked.range_read(&snap,0,old(self).size,Ok(snapshot)));
            assert(snapshot@ =~= old(self).file.image());
        }
        let reply = crate::invoke::one(edit, snapshot.as_slice());
        proof! { *actual = Ghost(Some((snapshot@,reply))); }
        drop(snapshot);
        let result = match reply {
            Err(error) => Err(error),
            Ok(None) => Ok(()),
            Ok(Some(bytes)) => {
                let new_size = bytes.len() as u64;
                let resize = if self.size == new_size {
                    Ok(())
                } else {
                    self.resize(new_size)
                };
                proof_decl! { let ghost sized = self.file; }
                let res = match resize {
                    Err(error) => Err(error),
                    Ok(()) => {
                        self.size = new_size;
                        self.write(0, &bytes)
                    }
                };
                proof! {
                    if resize is Ok {
                        assert(sized.image() =~= resized(old(self).file.image(),new_size));
                    }
                    assert(replacement(old(self),self,&snap,&sized,resize,bytes@,res));
                    assert(file_finished(old(self),self,edit,actual@,res));
                }
                res
            }
        };
        #[cfg(verus_keep_ghost)]
        finish(on, loan, &self.file, None::<C>);
        proof! {
            assert(old(self).file.mode_checked(&checked,gate));
            assert(file_finished(old(self),self,edit,actual@,result));
        }
        result
    }
}
