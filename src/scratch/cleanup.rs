//! Reopen the leased directory, release our original descriptor, then try the new lock.

#[cfg(not(verus_keep_ghost))]
use super::{
    bytes,
    cursor::{binding, directory_status},
    open_directory,
};
#[cfg(verus_keep_ghost)]
use super::{owner::bytes, traversal::Branch as fs, *};
#[cfg(verus_keep_ghost)]
use crate::native_unlink::Namespace;
#[cfg(verus_keep_ghost)]
use crate::std_path::spelling;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::{self, File as Owner, TryLockError},
    mem::drop as close_owned,
};

use crate::file_identity::same_file;
use std::path::Path;

/// What happened to the scratch directory when its lease was released.
#[derive(Debug)]
pub enum ScratchRelease {
    /// Another open file description still holds the directory lock.
    InUse,
    /// The leased directory no longer occupies its original path.
    Detached,
    /// The directory and its descendants were removed.
    Removed,
    /// An observation failed before any removal was attempted.
    Unexamined(std::io::Error),
    /// Recursive removal failed and may have removed some descendants.
    RemovalFailed(std::io::Error),
}

#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures error == match *report {
        Some(ScratchRelease::RemovalFailed(e)) => Some(&e),
        _ => None,
    },
))]
pub(crate) fn removal_error(report: &Option<ScratchRelease>) -> Option<&std::io::Error> {
    match report {
        Some(ScratchRelease::RemovalFailed(error)) => Some(error),
        _ => None,
    }
}

verus! {
    // Every operation starts where the last one finished. On failure
    // we still close both descriptions that we managed to acquire.
    pub(crate) closed spec fn release_attempt<K:ReleaseKernel>(start:&K,end:&K,target:Target,lease:Owner,
        opened:K,reopened:std::io::Result<Owner>,relinquished:K,report:ScratchRelease) -> bool {
        &&& native_commit::retains(start,&opened)
        &&& reopened matches Err(e) ==> io_errno(&e) is Some
        &&& directory_opened(start,&opened,target,Some(&lease),b"."@,io_reply(reopened))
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
        lease:Owner,report:ScratchRelease) -> bool {
        &&& start.frame().scope.root.0 == path
        &&& native_commit::retains(start,end)
        &&& descriptor_view(end) == descriptor_view(start).remove(lease.slot())
        &&& !live(descriptor_view(end),lease)
        &&& exists|opened,reopened,relinquished| #[trigger] release_attempt(start,end,target,lease,opened,reopened,relinquished,report)
    }

    spec fn cleaned<K:ReleaseKernel>(start:&K,end:&K,target:Target,path:Seq<u8>,file:Owner,report:ScratchRelease) -> bool {
        &&& live(descriptor_view(start),file) && native_commit::retains(start,end)
        &&& exists|locked:K| #[trigger] status::preserved(start,&locked) &&
            locked.flock_request().0 == acquisition::flock_number(target) &&
            locked.flock_request().1 == file.slot() && locked.flock_request().2 == (LOCK_EX | LOCK_NB) &&
            match locked.flock_request().3 {
                0 => !(locked.blocker() matches Some(other) && other!=file.description()) &&
                    examined(&locked,end,path,file,report),
                n if n == -(EWOULDBLOCK as i64) => locked == *end && report == ScratchRelease::InUse
                    && (locked.blocker() matches Some(other) && other!=file.description()),
                n => locked == *end && (report matches ScratchRelease::Unexamined(e) && io_errno(&e)==Some((-(n as int)) as i32)),
            }
    }

    spec fn examined<K:ReleaseKernel>(locked:&K,end:&K,path:Seq<u8>,file:Owner,report:ScratchRelease) -> bool {
        exists|opened:K,sample| #[trigger] status_for(locked,&opened,file,sample) &&
            native_commit::retains(&opened,end) && match sample {
                Err(e) => opened == *end && report == ScratchRelease::Unexamined(e),
                Ok(dir) => identity(&dir) == crate::file_identity::inode(file.description()) &&
                    exists|bound:K,entry| #[trigger] binding_observed(&opened,&bound,path,entry) &&
                        match entry {
                            Err(e) => bound == *end && report == ScratchRelease::Unexamined(e),
                            Ok(id) if !(id matches Some(m) && identity(&m)==identity(&dir)) => bound == *end && report == ScratchRelease::Detached,
                            Ok(_) => named_directory(&bound,path,file.slot()) && match report {
                                ScratchRelease::Removed => traversal::removal(&bound,end,path,Ok(()))
                                    && traversal::pruned(&opened,end,Ok::<(),std::io::Error>(())),
                                ScratchRelease::RemovalFailed(e) => traversal::removal(&bound,end,path,Err(e))
                                    && traversal::pruned(&opened,end,Err(e)),
                                _ => false,
                            },
                        },
            }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires native_ready(old(io),spelling(path)),live(descriptor_view(old(io)),*file),file.slot()<=i32::MAX,
    ensures native_commit::retains(old(io),final(io)), native_commit::current_slots(final(io))==native_commit::current_slots(old(io)),
        final(io).returning_context(),cleaned(old(io),final(io),target,spelling(path),*file,r),
))]
fn cleanup<#[cfg(verus_keep_ghost)] K: ReleaseKernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &Path,
    file: &Owner,
) -> ScratchRelease {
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
    let sample = with_actor!(io, directory_status(file));
    proof_decl! { let ghost opened = *io; }
    let directory = match sample {
        Err(e) => return Unexamined(e),
        Ok(dir) => dir,
    };
    let binding = with_actor!(io, binding(bytes(path)));
    proof_decl! { let ghost bound = *io; }
    let report = match binding {
        Err(e) => Unexamined(e),
        Ok(Some(current)) if same_file(&current, &directory) => {
            proof! {
                io.matched_root(&opened,spelling(path),*file,metadata_fields(&current));
            }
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
        assert(examined(&locked,&*io,spelling(path),*file,report));
        assert(cleaned(old(io),&*io,target,spelling(path),*file,report));
    }
    report
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(slot) matches Some(lease) ==> native_ready(old(io),spelling(path)) && live(descriptor_view(old(io)),lease),
    ensures *final(slot) is None, native_commit::retains(old(io),final(io)),
        match *old(slot) {
            Some(lease) => r matches Some(report) && released(old(io),final(io),target,spelling(path),lease,report),
            None => r is None && *final(io) == *old(io),
        },
))]
pub(super) fn release_owned<#[cfg(verus_keep_ghost)] K: ReleaseKernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &Path,
    slot: &mut Option<Owner>,
) -> Option<ScratchRelease> {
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
