//! Reopen the leased directory, release our original descriptor, then try the new lock.

#[cfg(not(verus_keep_ghost))]
use super::{open_directory, path_identity};
#[cfg(verus_keep_ghost)]
use super::{release_binding as path_identity, traversal::Branch as fs, *};
#[cfg(verus_keep_ghost)]
use crate::native_unlink::Namespace;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::{self, File as Owner, TryLockError},
    io::Error as Failure,
    mem::drop as close_owned,
    path::Path,
};

#[cfg(verus_keep_ghost)]
type Path = [u8];
#[cfg(verus_keep_ghost)]
type Failure = i32;

/// What happened to the scratch directory when its lease was released.
#[derive(Debug)]
pub enum ScratchRelease<E = std::io::Error> {
    /// Another open file description still holds the directory lock.
    InUse,
    /// The leased directory no longer occupies its original path.
    Detached,
    /// The directory and its descendants were removed.
    Removed,
    /// An observation failed before any removal was attempted.
    Unexamined(E),
    /// Recursive removal failed and may have removed some descendants.
    RemovalFailed(E),
}

#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures error == match *report {
        Some(ScratchRelease::RemovalFailed(e)) => Some(&e),
        _ => None,
    },
))]
pub(crate) fn removal_error<E>(report: &Option<ScratchRelease<E>>) -> Option<&E> {
    match report {
        Some(ScratchRelease::RemovalFailed(error)) => Some(error),
        _ => None,
    }
}

verus! {
    // Every operation starts where the last one finished. On failure
    // we still close both descriptions that we managed to acquire.
    pub(crate) closed spec fn release_attempt<K:ReleaseKernel>(start:&K,end:&K,target:Target,lease:Owner,
        opened:K,reopened:Result<Owner,i32>,relinquished:K,report:ScratchRelease<i32>) -> bool {
        &&& native_commit::retains(start,&opened)
        &&& directory_opened(start,&opened,target,Some(&lease),b"."@,reopened)
        &&& retired(&opened,&relinquished,target,lease)
        &&& match reopened {
            Err(e) => relinquished == *end && report == ScratchRelease::Unexamined(e),
            Ok(file) => {
                &&& file.description() != lease.description()
                &&& crate::file_identity::inode(file.description()) == crate::file_identity::inode(lease.description())
                &&& !live(descriptor_view(end), file)
                &&& exists|done:K| #[trigger] retired(&done,end,target,file) &&
                    cleaned(&relinquished,&done,target,start.frame().scope.root.0,file,report)
            },
        }
    }

    spec fn retired<K:ReleaseKernel>(start:&K,end:&K,target:Target,file:Owner) -> bool {
        &&& native_commit::retains(start,end)
        &&& live(descriptor_view(start),file) && returned_close(start,end,target,file)
        &&& descriptor_view(end) == descriptor_view(start).remove(file.slot())
    }

    pub(crate) open spec fn released<K:ReleaseKernel>(start:&K,end:&K,target:Target,path:Seq<u8>,
        lease:Owner,report:ScratchRelease<i32>) -> bool {
        &&& start.frame().scope.root.0 == path
        &&& native_commit::retains(start,end)
        &&& descriptor_view(end) == descriptor_view(start).remove(lease.slot())
        &&& !live(descriptor_view(end),lease)
        &&& exists|opened,reopened,relinquished| #[trigger] release_attempt(start,end,target,lease,opened,reopened,relinquished,report)
    }

    spec fn cleaned<K:ReleaseKernel>(start:&K,end:&K,target:Target,path:Seq<u8>,file:Owner,report:ScratchRelease<i32>) -> bool {
        &&& live(descriptor_view(start),file) && native_commit::retains(start,end)
        &&& exists|locked:K| #[trigger] status::preserved(start,&locked) &&
            locked.flock_request().0 == acquisition::flock_number(target) &&
            locked.flock_request().1 == file.slot() && locked.flock_request().2 == (LOCK_EX | LOCK_NB) &&
            match locked.flock_request().3 {
                0 => !(locked.blocker() matches Some(other) && other!=file.description()) &&
                    examined(&locked,end,target,path,file,report),
                n if n == -(EWOULDBLOCK as i64) => locked == *end && report == ScratchRelease::InUse
                    && (locked.blocker() matches Some(other) && other!=file.description()),
                n => locked == *end && report == ScratchRelease::Unexamined((-(n as int)) as i32),
            }
    }

    spec fn examined<K:ReleaseKernel>(locked:&K,end:&K,target:Target,path:Seq<u8>,file:Owner,report:ScratchRelease<i32>) -> bool {
        exists|opened:K,identity| #[trigger] inspected(locked,&opened,file,identity) &&
            native_commit::retains(&opened,end) && match identity {
                Err(e) => opened == *end && report == ScratchRelease::Unexamined(e),
                Ok(id) => id == crate::file_identity::inode(file.description()) &&
                    exists|bound:K,stat| #[trigger] sampled(&opened,&bound,target,path,stat) &&
                        status::unchanged(&opened,&bound) && match stat {
                            Err(ENOENT) => bound == *end && report == ScratchRelease::Detached,
                            Err(e) => bound == *end && report == ScratchRelease::Unexamined(e),
                            Ok(s) if (s.dev,s.ino) != id => bound == *end && report == ScratchRelease::Detached,
                            Ok(_) => named_directory(&bound,path,file.slot()) && match report {
                                ScratchRelease::Removed => traversal::removal(&bound,end,path,Ok(()))
                                    && traversal::pruned(&opened,end,Ok::<(),i32>(())),
                                ScratchRelease::RemovalFailed(e) => traversal::removal(&bound,end,path,Err(e))
                                    && traversal::pruned(&opened,end,Err(e)),
                                _ => false,
                            },
                        },
            }
    }
}

#[cfg(not(verus_keep_ghost))]
fn descriptor_identity(file: &Owner) -> std::io::Result<crate::file_identity::FileIdentity> {
    Ok(super::file_identity(&file.metadata()?))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires native_ready(old(io),path@),live(descriptor_view(old(io)),*file),file.slot()<=i32::MAX,
    ensures native_commit::retains(old(io),final(io)), final(io).slots()==old(io).slots(),
        final(io).returning_context(),cleaned(old(io),final(io),target,path@,*file,r),
))]
fn cleanup<#[cfg(verus_keep_ghost)] K: ReleaseKernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &Path,
    file: &Owner,
) -> ScratchRelease<Failure> {
    use ScratchRelease::*;
    #[cfg(verus_keep_ghost)]
    let result = try_lock(file, io, target);
    #[cfg(not(verus_keep_ghost))]
    let result = file.try_lock();
    proof_decl! { let ghost locked = *io; }
    match result {
        Err(TryLockError::Error(e)) => return Unexamined(e),
        Err(TryLockError::WouldBlock) => return InUse,
        Ok(()) => {}
    }
    let identity = with_actor!(io, descriptor_identity(file));
    proof_decl! { let ghost opened = *io; }
    let id = match identity {
        Err(e) => return Unexamined(e),
        Ok(id) => id,
    };
    #[cfg(verus_keep_ghost)]
    let mut witness = verus_exec_expr!(Ghost(Err(0)));
    let binding = with_actor!((io, target, &mut witness), path_identity(path));
    proof_decl! { let ghost bound = *io; }
    let report = match binding {
        Err(e) => Unexamined(e),
        Ok(Some(current)) if current == id => {
            proof! { io.matched_root(&opened,target,path@,*file,witness@->Ok_0); }
            match with_actor!(
                (io, verus_exec_expr!(Ghost(file.slot()))),
                fs::remove_dir_all(path)
            ) {
                Ok(()) => Removed,
                Err(e) => RemovalFailed(e),
            }
        }
        _ => Detached,
    };
    proof! {
        native_commit::retain(&opened,&bound,&*io);
        native_commit::retain(&locked,&opened,&*io);
        native_commit::retain(old(io),&locked,&*io);
        assert(examined(&locked,&*io,target,path@,*file,report));
        assert(cleaned(old(io),&*io,target,path@,*file,report));
    }
    report
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(slot) matches Some(lease) ==> native_ready(old(io),path@) && live(descriptor_view(old(io)),lease),
    ensures *final(slot) is None, native_commit::retains(old(io),final(io)),
        match *old(slot) {
            Some(lease) => r matches Some(report) && released(old(io),final(io),target,path@,lease,report),
            None => r is None && *final(io) == *old(io),
        },
))]
pub(super) fn release_owned<#[cfg(verus_keep_ghost)] K: ReleaseKernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &Path,
    slot: &mut Option<Owner>,
) -> Option<ScratchRelease<Failure>> {
    let lease = slot.take()?;
    let reopened = with_actor!((io, target), open_directory(Some(&lease), b"."));
    proof_decl! { let ghost opened = *io; }
    with_actor!((io, target), close_owned(lease));
    proof_decl! { let ghost relinquished = *io; }
    proof! {
        assert(retired(&opened,&relinquished,target,lease));
        native_commit::retain(old(io),&opened,&relinquished);
    }
    let report = match reopened {
        Err(e) => ScratchRelease::Unexamined(e),
        Ok(file) => {
            let result = with_actor!((io, target), cleanup(path, &file));
            proof_decl! { let ghost done = *io; }
            with_actor!((io, target), close_owned(file));
            proof! {
                assert(retired(&done,&*io,target,file));
                native_commit::retain(&relinquished,&done,&*io);
                native_commit::retain(old(io),&relinquished,&*io);
                assert(descriptor_view(io) =~= descriptor_view(old(io)).remove(lease.slot()));
            }
            result
        }
    };
    proof! { assert(release_attempt(old(io),&*io,target,lease,opened,reopened,relinquished,report)); }
    Some(report)
}
