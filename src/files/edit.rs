//! Edit the output only while holding its verified descriptor.

use super::*;
use std::fs::File;

/// Observe a direct output path before a tool starts and edit the new version.
///
/// The final path component must be absent or a regular file with one link.
/// Keep the output path and its ancestors stable during editing and cleanup.
/// A relative path requires the working directory to stay the same.
pub struct GeneratedFile {
    pub(super) path: PathBuf,
    pub(super) before: Option<Version>,
}

/// The pathname of a failed direct edit and the observations made for that path.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct DirectEditError {
    /// The output path used for this invocation.
    pub path: PathBuf,
    /// The original cause and any cleanup result.
    pub cause: DirectEditCause<FileError>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl DirectEditError {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match self.cause {
            DirectEditCause::BeforeEdit(e) | DirectEditCause::CloseFailed(e)
            | DirectEditCause::EditFailed { error: e, .. } => r matches Some(error) && *error == e,
            _ => r is None,
        },
    ))]
    pub(crate) fn primary(&self) -> Option<&FileError> {
        use DirectEditCause::*;
        match &self.cause {
            BeforeEdit(error) | EditFailed { error, .. } | CloseFailed(error) => Some(error),
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl GeneratedFile {
    /// Record the initial state so an unchanged output can be recognized.
    ///
    /// # Errors
    ///
    /// Returns an error for an existing nonregular or multiply linked entry
    /// or a failed metadata lookup other than a missing path.
    #[cfg(not(verus_keep_ghost))]
    pub fn new(path: PathBuf) -> Result<Self, DirectEditError> {
        Self::capture(path)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires target.abi()==installed::abi(),
        ensures exists|seen:Sample| #[trigger] sampled(target,old(actor),final(actor),path@,seen)
            && captured(path,seen,r),
    ))]
    pub(super) fn capture<#[cfg(verus_keep_ghost)] K: PathIo>(
        #[cfg(verus_keep_ghost)] actor: &mut K,
        #[cfg(verus_keep_ghost)] target: Target,
        path: PathBuf,
    ) -> Result<Self, DirectEditError> {
        #[cfg(verus_keep_ghost)]
        let name = path.as_slice();
        #[cfg(not(verus_keep_ghost))]
        let name = path.as_path();
        let seen = with_actor!((actor, target), output_metadata(name));
        match direct::observe(seen) {
            Ok(before) => Ok(Self { path, before }),
            Err(cause) => Err(DirectEditError { path, cause }),
        }
    }
}

// A refusal retires only the unused editor and preserves the whole report.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.abi()==installed::abi(),
    ensures retains(old(actor),final(actor)),
        after_producer(target,old(actor),final(actor),tracked.path@,tracked.before,report,editor,r),
))]
pub(super) fn edit_produced<C: Editor>(
    #[cfg(verus_keep_ghost)] actor: &mut C::Io,
    #[cfg(verus_keep_ghost)] target: Target,
    tracked: GeneratedFile,
    report: RunReport,
    editor: C,
) -> Result<DirectEditOutcome<RunReport>, DirectEditError> {
    if !report.authorizes_edit() {
        with_actor!(actor, discard_editor(editor));
        return Ok(DirectEditOutcome::ProducerReturned(report));
    }
    drop(report);
    with_actor!((actor, target), edit_fresh(tracked, editor))?;
    Ok(DirectEditOutcome::Edited)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.abi()==installed::abi(),
    ensures r matches Err(e) ==> e.path == tracked.path,
        finished(target,old(actor),final(actor),tracked.path@,tracked.before,editor,inner(r)),
))]
pub(super) fn edit_fresh<C: Editor>(
    #[cfg(verus_keep_ghost)] actor: &mut C::Io,
    #[cfg(verus_keep_ghost)] target: Target,
    tracked: GeneratedFile,
    editor: C,
) -> Result<(), DirectEditError> {
    #[cfg(verus_keep_ghost)]
    let path = tracked.path.as_slice();
    #[cfg(not(verus_keep_ghost))]
    let path = tracked.path.as_path();
    let seen = with_actor!((actor, target), output_metadata(path));
    proof_decl! { let ghost at = *actor; }
    let change = match direct::observe(seen) {
        Ok(Some(v)) if !matches!(tracked.before, Some(old) if direct::same_version(old, v)) => {
            let answer = with_actor!((actor, target), open_generated(path));
            proof_decl! { let ghost opened = *actor; }
            let change = match answer {
                Ok((file, entry))
                    if entry.regular
                        && entry.links == 1
                        && direct::same_version(v, entry.version) =>
                {
                    with_actor!((actor, target), edit_opened(path, file, entry, editor))
                }
                Ok((file, _)) => {
                    with_actor!(actor, retire_file(file));
                    proof_decl! { let ghost closed = *actor; }
                    with_actor!(actor, discard_editor(editor));
                    proof! { retain(&opened,&closed,actor); assert(abandoned(target,&opened,&closed,file)); }
                    Err(DirectEditCause::ChangedBeforeOpen)
                }
                Err(error) => {
                    with_actor!(actor, discard_editor(editor));
                    Err(DirectEditCause::BeforeEdit(error))
                }
            };
            proof! {
                retain(&at,&opened,actor);
                assert(files::opened(target.abi(),path@,&at,&opened,answer));
            }
            change
        }
        other => {
            with_actor!(actor, discard_editor(editor));
            Err(match other {
                Ok(_) => DirectEditCause::MissingOrUnchanged,
                Err(cause) => cause,
            })
        }
    };
    proof! {
        retain(old(actor),&at,actor);
        assert(sampled(target,old(actor),&at,path@,seen));
        assert(finished(target,old(actor),actor,path@,tracked.before,editor,change));
    }
    match change {
        Ok(()) => Ok(()),
        Err(cause) => Err(DirectEditError {
            path: tracked.path,
            cause,
        }),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.abi()==installed::abi(),
        describes(current_slots(old(actor)),slot(&file),entry.version.identity),
    ensures on_file(target,old(actor),final(actor),path@,file,entry,editor,r),
))]
pub(super) fn edit_opened<C: Editor>(
    #[cfg(verus_keep_ghost)] actor: &mut C::Io,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &Path,
    file: File,
    entry: Entry,
    editor: C,
) -> Result<(), DirectEditCause<FileError>> {
    let reply = with_actor!(
        (actor, target.architecture()),
        edit_checked(&file, entry.version.size, editor)
    );
    proof_decl! { let ghost edited = *actor; }
    let result = match reply {
        Err(error) => {
            with_actor!(actor, retire_file(file));
            Err(DirectEditCause::BeforeEdit(error))
        }
        Ok(Ok(())) => match with_actor!((actor, target), close_output(file)) {
            Ok(()) => Ok(()),
            Err(error) => Err(DirectEditCause::CloseFailed(error)),
        },
        Ok(Err(error)) => {
            let seen = with_actor!((actor, target), output_metadata(path));
            proof_decl! { let ghost at = *actor; }
            let cleanup = match seen {
                Err(error) => DirectCleanup::LookupFailed(error),
                Ok(None) => DirectCleanup::Absent,
                Ok(Some(e))
                    if e.regular
                        && e.links == 1
                        && same_identity(e.version.identity, entry.version.identity) =>
                {
                    match with_actor!((actor, target), unlink_output(path, &file)) {
                        Ok(()) => DirectCleanup::Unlinked,
                        Err(error) => DirectCleanup::UnlinkFailed(error),
                    }
                }
                Ok(Some(_)) => DirectCleanup::Skipped,
            };
            proof_decl! { let ghost last = *actor; }
            with_actor!(actor, retire_file(file));
            proof! {
                retain(&edited,&at,&last);
                retain(&edited,&last,actor);
                native_publication_io::retain_loan(old(actor),&edited,&at,slot(&file));
                native_publication_io::retain_loan(old(actor),&at,&last,slot(&file));
                assert(cleaned(target,&edited,&last,path@,entry,cleanup));
            }
            Err(DirectEditCause::EditFailed { error, cleanup })
        }
    };
    proof! {
        retain(old(actor),&edited,actor);
        if let Ok(r) = reply {
            if let Ok(value) = r { assert(value == ()); }
            native_publication_io::report_invocation(target.abi(),old(actor).history(),current_slots(old(actor)),
                &edited,actor,editor,key(&file),entry.version,r);
        }
    }
    result
}
