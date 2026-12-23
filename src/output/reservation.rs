//! Preflight a destination, then retain the private directory that will hold its staged basename.

use super::publication::{
    self, PublicationError, PublicationOperation::*, PublicationReport, PublishOutcome, RenameMode,
    Staged, UnpublishedCause,
};
use crate::unix_path::{directory_prefix, file_name, parent};
#[cfg(verus_keep_ghost)]
use crate::{
    installed_tempdir::{cleanup_enabled, owner_path},
    native_artifact::Error,
    native_commit,
    native_delivery::ProcessId,
    native_direct_output::PathIo,
    native_fcntl::Target,
    native_mkdir::History,
    native_pipes::{Command, native_parent::run_public as run_command},
    native_publication_io::{Editor, initial},
    native_reservation::{Create, create, reserved, resolve},
    native_stdio_guard::Bounds,
    native_wait::Error as WaitError,
    path_coordinates::{named_parent, spelled_parts},
    producer,
    public_files::{Cwd, CwdKernel, cwd_effect},
    public_publication::{
        self as law, Attempt, BuilderWorld, Caller, CompletedStage, ProducerEditor, StagedEditor,
        close,
    },
    publication_commit,
    unix_path::prefix,
};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use tempfile::TempDir;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use {
    super::{RunReport, close_stage as close, create, initial, run_command},
    crate::{
        artifact::{Editor as StagedEditor, Editor as ProducerEditor},
        unix_path::absolute_bytes as resolve,
    },
    std::{io::Error, process::Command},
};

pub(super) struct Reserved {
    pub staged: Staged,
    pub mode: RenameMode,
    pub directory: TempDir,
}

// The two directory prefixes are "..tool-wrapper-" and its suffix ".tool-wrapper-".
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::byte_char_slices,
    reason = "Verus needs the individual bytes to prove the leading-dot counts"
)]
pub(super) const DOUBLE_DOT_PREFIX: [u8; 15] = [
    b'.', b'.', b't', b'o', b'o', b'l', b'-', b'w', b'r', b'a', b'p', b'p', b'e', b'r', b'-',
];

verus! {
    pub(super) open spec fn begins(name: Seq<u8>, stem: Seq<u8>) -> bool {
        name.len() >= stem.len() && name.take(stem.len() as int) == stem
    }

    pub(super) open spec fn one_dot(name: Seq<u8>) -> bool {
        name.len() > 0 && name[0] == b'.' && (name.len() == 1 || name[1] != b'.')
    }

    pub(super) open spec fn chosen(name: Seq<u8>) -> Seq<u8> {
        if one_dot(name) { DOUBLE_DOT_PREFIX@ } else { DOUBLE_DOT_PREFIX@.skip(1) }
    }

    pub(super) proof fn fixed_dots(stem: Seq<u8>, child: Seq<u8>)
        requires begins(child, stem), stem.len() >= 2,
        ensures one_dot(stem) == one_dot(child),
    {}

    pub(super) open spec fn child_named(directory: Seq<u8>, parent: Seq<u8>, stem: Seq<u8>) -> bool {
        let base = prefix(parent);
        let child = directory.skip(base.len() as int);
        &&& directory == base + child && child.len() > 0 && !child.contains(b'/')
        &&& begins(child,stem)
    }
}

verus! {
    pub(super) open spec fn ends(path: Seq<u8>, suffix: Seq<u8>) -> bool {
        &&& suffix.len() <= path.len()
        &&& forall|i: int| #![auto]
            0 <= i < suffix.len() ==> suffix[i] == path[path.len() - suffix.len() + i]
    }

    pub(super) open spec fn directory_spelling(path: Seq<u8>) -> bool {
        ends(path, b"/"@) || ends(path, b"/."@) || ends(path, b"/.."@)
            || path == b"."@ || path == b".."@
    }
}

// POSIX gives these spellings directory semantics even when the final entry
// does not exist. Reject them before `absolute` or `file_name` can erase them.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == directory_spelling(path@),))]
pub(super) fn directory_target(path: &[u8]) -> bool {
    path.ends_with(b"/")
        || path.ends_with(b"/.")
        || path.ends_with(b"/..")
        || crate::bytes::equal(path, b".")
        || crate::bytes::equal(path, b"..")
}

// Distinct leading-dot counts prevent a random suffix from reserving the destination.
#[cfg_attr(verus_keep_ghost, verus_spec(stem =>
    ensures stem@ == chosen(name@), stem.len() >= 2, one_dot(stem@) != one_dot(name@),
        !stem@.contains(0), !stem@.contains(b'/'),
))]
pub(super) fn staging_prefix(name: &[u8]) -> &'static [u8] {
    if !name.is_empty() && name[0] == b'.' && (name.len() == 1 || name[1] != b'.') {
        &DOUBLE_DOT_PREFIX
    } else {
        &DOUBLE_DOT_PREFIX[1..]
    }
}

// Only the proof needs the working-directory, lookup and mkdir observations.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(cwd).observations().len() == 0, old(stat).history().len() == 0,
        old(actor).mkdirs().len() == 0, old(actor).native_target().abi() == crate::installed_open::abi(),
    ensures reserved(input@,old(actor).native_target(),final(cwd).observations(),final(stat).history(),final(actor).mkdirs(),r),
        native_commit::unchanged_history(old(actor),final(actor)), cwd_effect(*old(cwd),*final(cwd)),
        r is Ok ==> crate::native_mkdir::at_latest(final(actor)),
        r matches Err(e) ==> e is NotPublished,
))]
pub(super) fn reserve<
    #[cfg(verus_keep_ghost)] D: CwdKernel,
    #[cfg(verus_keep_ghost)] F: PathIo,
    #[cfg(verus_keep_ghost)] K: Create,
>(
    #[cfg(verus_keep_ghost)] cwd: &mut Cwd<D>,
    #[cfg(verus_keep_ghost)] stat: &mut F,
    #[cfg(verus_keep_ghost)] actor: &mut K,
    input: &[u8],
) -> Result<Reserved, PublicationError<Error>> {
    proof! { reveal(reserved); }
    if directory_target(input) {
        return Err(PublicationError::NotPublished(
            UnpublishedCause::InvalidPath,
        ));
    }
    let destination = publication::io(ResolveDestination, with_actor!(cwd, resolve(input)))?;
    proof! {
        spelled_parts(input@,destination@);
        assert(stat.history() =~= Seq::empty());
    }
    let path = destination.as_slice();
    let invalid = PublicationError::NotPublished(UnpublishedCause::InvalidPath);
    let basename = file_name(path).ok_or(invalid)?;
    let parent = parent(path).ok_or(PublicationError::NotPublished(
        UnpublishedCause::InvalidPath,
    ))?;
    let mode =
        publication::check_destination(InspectDestination, with_actor!(stat, initial(path)))?;
    proof! { named_parent(path@); }
    let stem = staging_prefix(basename);
    let directory = publication::io(
        CreateStagingDirectory,
        with_actor!(actor, create(parent, stem, 0o700)),
    )?;
    let mut staged = directory_prefix(directory.path().as_os_str().as_bytes());
    let name_start = staged.len();
    staged.extend_from_slice(basename);
    proof! {
        let child = owner_path(&directory).skip(prefix(parent@).len() as int);
        fixed_dots(stem@,child);
        crate::path_coordinates::reserved_child(parent@,owner_path(&directory),child);
        assert(owner_path(&directory) != path@);
        assert(staged@ =~= prefix(owner_path(&directory)) + basename@);
        assert(prefix(owner_path(&directory)).len() == name_start);
        assert(staged@.take(parent.len() as int) =~= parent@);
        assert(staged@.skip(name_start as int) =~= basename@);
    }
    Ok(Reserved {
        staged: Staged::new(staged, parent.len(), name_start),
        mode,
        directory,
    })
}

#[cfg(verus_keep_ghost)]
type RunReport = producer::Report<WaitError>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Reserved {
    // Both public entry points retire the editor before removing the directory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires cleanup_enabled(&self.directory), !owner_path(&self.directory).contains(0u8),
            target.abi()==crate::installed_open::abi(),
        ensures law::attempted(old(actor),final(actor),target,self,edit,r.outcome,final(evidence)@),
            r.cleanup == publication::StagingCleanup::Attempted(crate::native_reservation::cleanup_result(final(evidence)@.3)),
            native_commit::retains(old(actor),final(actor)),
            law::edited(final(actor),edit,law::editor_result(r.outcome)),
    ))]
    pub(super) fn publish<C: StagedEditor>(
        self,
        #[cfg(verus_keep_ghost)] actor: &mut C::Io,
        #[cfg(verus_keep_ghost)] target: Target,
        #[cfg(verus_keep_ghost)] evidence: &mut Ghost<CompletedStage<C::Io, C>>,
        edit: C,
    ) -> PublicationReport<(), Error> {
        let (outcome, unused) =
            with_actor!(actor, publication::publish(&self.staged, self.mode, edit));
        proof_decl! { let ghost closed = *actor; }
        #[cfg(verus_keep_ghost)]
        if let Some(unused) = unused {
            unused.discard(actor, None);
        }
        #[cfg(not(verus_keep_ghost))]
        drop(unused);
        proof_decl! { let ghost at = *actor; }
        #[cfg(verus_keep_ghost)]
        let mut removal = verus_exec_expr!(Ghost(arbitrary()));
        let cleanup = with_actor!((actor, target, &mut removal), close(self.directory));
        proof! {
            native_commit::retain(&closed,&at,actor);
            native_commit::retain(old(actor),&closed,actor);
            publication_commit::archive(&closed,actor,edit,law::editor_result(outcome));
            *evidence = Ghost((closed,unused,at,removal@));
        }
        publication::remove_attempt(outcome, cleanup)
    }
}

// A refused command returns its complete report and closes the directory
// before discarding the editor. Only a restored zero exit can enter publish.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.abi() == crate::installed_open::abi(), old(cwd).unused(), old(cwd).observations().len() == 0,
        old(stat).history().len() == 0, actor.mkdirs().len() == 0, target == D::libc(), target == actor.native_target(),
        old(signals).native is Some, crate::native_task::matches_target::<C::Io>(target,MUSL),
        law::builder_domain::<D,F,C::Io,B>(input@,target,build),
    ensures law::produced(input@,target,final(cwd),final(stat),build,editor,&actor,old(signals),final(signals),r,final(evidence)@),
        cwd_effect(*old(cwd),*final(cwd)), final(cwd).first_capture(),
))]
pub(super) fn produce<
    #[cfg(verus_keep_ghost)] D: CwdKernel,
    #[cfg(verus_keep_ghost)] F: PathIo,
    #[cfg(verus_keep_ghost)] P: ProcessId<Task = <C::Io as crate::native_task::Participant>::Task>,
    C: ProducerEditor,
    B: FnOnce(&Path) -> Result<Command, Error>,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
>(
    #[cfg(verus_keep_ghost)] mut actor: C::Io,
    #[cfg(verus_keep_ghost)] cwd: &mut Cwd<D>,
    #[cfg(verus_keep_ghost)] stat: &mut F,
    #[cfg(verus_keep_ghost)] signals: &mut Caller<C, MUSL>,
    #[cfg(verus_keep_ghost)] process: &mut P,
    #[cfg(verus_keep_ghost)] target: Target,
    #[cfg(verus_keep_ghost)] evidence: &mut Ghost<(C::Io, Attempt<C::Io, Caller<C, MUSL>, C>)>,
    input: &[u8],
    build: B,
    editor: C,
) -> PublicationReport<PublishOutcome<RunReport>, Error> {
    proof! { reveal(law::produced); }
    proof_decl! { let ghost prior = actor; }
    let reservation = with_actor!((cwd, stat, &mut actor), reserve(input));
    proof! { Cwd::<D>::first_effect(*old(cwd),*cwd); }
    proof_decl! { let ghost ready = actor; }
    let reserved = match reservation {
        Ok(owner) => owner,
        Err(error) => {
            let result = publication::unreserved(error);
            #[cfg(verus_keep_ghost)]
            {
                editor.discard(&mut actor, None);
                proof_decl! { let ghost discarded = actor; }
                actor.drop_unused_builder(build);
                proof! {
                    native_commit::retain(&ready,&discarded,&actor);
                    native_commit::retain(&prior,&ready,&actor);
                    *evidence = Ghost((actor,Attempt::Unreserved(ready,discarded)));
                }
            }
            return result;
        }
    };
    proof! { crate::native_reservation::reserved_owner(input@,target,cwd.observations(),stat.history(),ready.mkdirs(),reserved); }
    let path = reserved.staged.path();
    let reply = build(path);
    #[cfg(verus_keep_ghost)]
    actor.observe_builder_return(path.as_os_str().as_bytes(), &reply);
    proof_decl! { let ghost returned = actor; }
    proof! {
        native_commit::retain(&prior,&ready,&returned);
        assert(law::built(input@,target,cwd,stat,build,&prior,&ready,reserved,&returned,reply));
    }
    #[cfg(verus_keep_ghost)]
    let mut removal = verus_exec_expr!(Ghost(arbitrary()));
    let command = match reply {
        Ok(command) => command,
        Err(error) => {
            let outcome = publication::io(BuildProducerCommand, Err(error));
            let cleanup = with_actor!(
                (&mut actor, target, &mut removal),
                close(reserved.directory)
            );
            let result = publication::remove_attempt(outcome, cleanup);
            #[cfg(verus_keep_ghost)]
            {
                proof_decl! { let ghost removed = actor; }
                editor.discard(&mut actor, None);
                proof! {
                    native_commit::retain(&prior,&returned,&removed);
                    native_commit::retain(&prior,&removed,&actor);
                    *evidence = Ghost((actor,Attempt::Unbuilt(ready,reserved,returned,error,removed,removal@)));
                }
            }
            return result;
        }
    };
    proof! { actor.descriptor_cut(); }
    let run = run_command(
        #[cfg(verus_keep_ghost)]
        actor,
        command,
        None,
        #[cfg(verus_keep_ghost)]
        signals,
        #[cfg(verus_keep_ghost)]
        process,
        #[cfg(verus_keep_ghost)]
        target,
    );
    #[cfg(verus_keep_ghost)]
    let (report, release, mut actor) = run;
    #[cfg(not(verus_keep_ghost))]
    let report = run;
    proof! { actor.descriptor_cut(); }
    proof_decl! { let ghost scope = actor; }
    #[cfg(verus_keep_ghost)]
    let mut finished = verus_exec_expr!(Ghost(arbitrary()));
    let result = if report.authorizes_edit() {
        drop(report);
        let published = reserved.publish(
            #[cfg(verus_keep_ghost)]
            &mut actor,
            #[cfg(verus_keep_ghost)]
            target,
            #[cfg(verus_keep_ghost)]
            &mut finished,
            editor,
        );
        proof! { if let Ok(value) = published.outcome { assert(value == ()); } }
        PublicationReport {
            outcome: publication::reported(published.outcome),
            cleanup: published.cleanup,
        }
    } else {
        // Keep the staged path alive until the unused editor has retired, even on unwind.
        let staged = reserved.staged;
        let unused = editor;
        let cleanup = with_actor!(
            (&mut actor, target, &mut removal),
            close(reserved.directory)
        );
        proof_decl! { let ghost removed = actor; }
        #[cfg(verus_keep_ghost)]
        unused.discard(&mut actor, None);
        #[cfg(not(verus_keep_ghost))]
        drop(unused);
        drop(staged);
        proof! {
            native_commit::retain(&scope,&removed,&actor);
            *finished.borrow_mut() = (scope,Some(editor),removed,removal@);
        }
        publication::remove_attempt(Ok(PublishOutcome::ProducerReturned(report)), cleanup)
    };
    proof! {
        native_commit::retain(&returned,&scope,&actor);
        native_commit::retain(&release@.retiring,&scope,&actor);
        native_commit::retain(&prior,&returned,&actor);
        *evidence = Ghost((actor,Attempt::Ran(ready,reserved,returned,command,report,release@,scope,finished@)));
    }
    result
}
