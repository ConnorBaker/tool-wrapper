//! Preflight a destination, then retain the private directory that will hold its staged basename.

#[cfg(verus_keep_ghost)]
use super::publication::StagingCleanup;
use super::publication::{
    self, Lookup, PublicationError, PublicationOperation::*, PublicationPath, PublicationReport,
    PublishOutcome, RenameMode, Staged, UnpublishedCause,
};
#[cfg(not(verus_keep_ghost))]
use crate::process::producer;
use crate::unix_path::directory_prefix;
#[cfg(verus_keep_ghost)]
use crate::{
    child::{Outcome, WaitStatus},
    producer,
    trace::{end, event, start, then},
    unix_path::prefix,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) struct Reserved<P: PublicationPath, D> {
    pub staged: Staged<P>,
    pub mode: RenameMode,
    pub _directory: D,
}

impl<P: PublicationPath, D> Reserved<P, D> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(fs).active(), old(fs).events().len() == 0,
        ensures publication::finished(final(fs).events(),*self.staged.path_value(),self.staged.destination(),self.mode,editor,r.0),
            r.1 == publication::unused_editor(final(fs).events(),editor),
            publication::owner_operands(final(fs).events()),
            final(fs).releases() == publication::released(final(fs).events()).map_values(|owner:H| I::owner_key(&owner)),
            final(fs).retired(), final(fs).scope() == old(fs).scope(),
    ))]
    pub(super) fn publish<H, C, E, I: publication::Publication<P, H, C, E>>(
        &self,
        fs: &mut I,
        editor: C,
    ) -> (Result<(), PublicationError<E>>, Option<C>) {
        publication::publish(fs, &self.staged, self.mode, editor)
    }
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
    pub(super) enum Event<P,D,E> {
        Resolve(Seq<u8>, Result<P,E>),
        Lookup(P, Lookup<bool,E>),
        Create(Seq<u8>, Seq<u8>, u32, Result<D,E>),
    }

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
    {
        assert(stem[0] == child[0] && stem[1] == child[1]);
    }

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

proof_trait! {
    trait Reservation {
        spec {
            spec fn events(&self) -> Seq<Event<Self::Path,Self::Directory,Self::Error>>;
            spec fn owned(directory: Self::Directory) -> Seq<u8>;
            spec fn recorded(&self) -> bool;
            type Origin;
            spec fn origin(&self) -> Self::Origin;
        }
        type Path: PublicationPath;
        type Directory;
        type Error;

        fn resolve(&mut self, input: &[u8]) -> (r: Result<Self::Path,Self::Error>) {
            requires old(self).recorded(), old(self).events().len() == 0, !directory_spelling(input@),
            ensures final(self).recorded(),
                final(self).origin() == old(self).origin(),
                final(self).events() == old(self).events().push(Event::Resolve(input@,r)),
                r matches Ok(p) ==> p.bytes().len() > 0 && p.bytes()[0] == b'/',
        }
        fn lookup(&mut self, path: &Self::Path) -> (r: Lookup<bool,Self::Error>) {
            requires old(self).recorded(), old(self).events().len() == 1,
                old(self).events()[0] matches Event::Resolve(_,Ok(value)) && value == *path,
            ensures final(self).recorded(),
                final(self).origin() == old(self).origin(),
                final(self).events() == old(self).events().push(Event::Lookup(*path,r)),
        }
        fn create(&mut self, parent: &[u8], stem: &[u8], mode: u32) -> (r: Result<Self::Directory,Self::Error>) {
            requires old(self).recorded(), old(self).events().len() == 2, parent.len() > 0 && parent@[0] == b'/',
                stem@ == DOUBLE_DOT_PREFIX@.skip(1) || stem@ == DOUBLE_DOT_PREFIX@,
            ensures final(self).recorded(),
                final(self).origin() == old(self).origin(),
                final(self).events() == old(self).events().push(Event::Create(parent@,stem@,mode,r)),
                r matches Ok(d) ==> (stem@ == DOUBLE_DOT_PREFIX@.skip(1) || stem@ == DOUBLE_DOT_PREFIX@ ==> {
                    let name = Self::owned(d).skip(prefix(parent@).len() as int);
                    &&& child_named(Self::owned(d),parent@,stem@)
                    &&& Self::Path::parts(Self::owned(d)) matches Some((_, last)) && last == name
                }),
        }
        fn directory_path(directory: &Self::Directory) -> (r: &[u8]) {
            ensures r@ == Self::owned(*directory),
        }
        fn from_bytes(bytes: Vec<u8>) -> (r: Self::Path) {
            ensures r.bytes() == bytes@,
        }
    }
}

verus! {
    pub(super) open spec fn finished<R: Reservation>(log: Seq<Event<R::Path,R::Directory,R::Error>>,
        input: Seq<u8>, result: Result<Reserved<R::Path,R::Directory>,PublicationError<R::Error>>) -> bool {
        let t = start(log,result);
        if directory_spelling(input) {
            end(t,Err(PublicationError::NotPublished(UnpublishedCause::InvalidPath)))
        } else { event(t) matches Event::Resolve(arg,reply) && arg == input && then(t,publication::io_result(ResolveDestination,reply), |t,destination: R::Path| {
            let path = destination.bytes();
            &&& path.len() > 0 && path[0] == b'/'
            &&& match R::Path::parts(path) {
                None => end(t,Err(PublicationError::NotPublished(UnpublishedCause::InvalidPath))),
                Some((parent,name)) => parent.len() > 0 && parent[0] == b'/' && publication::component(name) &&
                    (event(t) matches Event::Lookup(p,seen) && p == destination && then(t,publication::destination_ok(InspectDestination,seen), |t,rename_mode|
                    event(t) matches Event::Create(at,stem,mode,reply) && at == parent && stem == chosen(name) &&
                    one_dot(stem) != one_dot(name) && mode == 0o700 && then(t,publication::io_result(CreateStagingDirectory,reply), |t,d| {
                        let directory = R::owned(d);
                        let child = directory.skip(prefix(parent).len() as int);
                        &&& child_named(directory,parent,stem) && directory != path
                        &&& one_dot(child) != one_dot(name) && child != name
                        &&& result matches Ok(reserved) && reserved.staged.destination() == (parent,name) && reserved.mode == rename_mode &&
                            reserved._directory == d && reserved.staged.path_value().bytes() == prefix(directory) + name
                        &&& end(t,result)
                    }))),
            }
        }) }
    }
}

pub(super) type ReservationResult<P, D, E> = Result<Reserved<P, D>, PublicationError<E>>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).recorded(), old(fs).events().len() == 0,
    ensures finished::<R>(final(fs).events(),input@,r),
        final(fs).recorded(), final(fs).origin() == old(fs).origin(),
        r matches Err(e) ==> e is NotPublished,
))]
pub(super) fn reserve<R: Reservation>(
    fs: &mut R,
    input: &[u8],
) -> ReservationResult<R::Path, R::Directory, R::Error> {
    if directory_target(input) {
        return Err(PublicationError::NotPublished(
            UnpublishedCause::InvalidPath,
        ));
    }
    let destination = publication::io(ResolveDestination, fs.resolve(input))?;
    let (parent, basename) = destination.split().ok_or(PublicationError::NotPublished(
        UnpublishedCause::InvalidPath,
    ))?;
    let mode = publication::check_destination(InspectDestination, fs.lookup(&destination))?;
    let stem = staging_prefix(basename);
    let directory = publication::io(CreateStagingDirectory, fs.create(parent, stem, 0o700))?;
    let mut staged = directory_prefix(R::directory_path(&directory));
    let name_start = staged.len();
    staged.extend_from_slice(basename);
    proof! {
        let child = R::owned(directory).skip(prefix(parent@).len() as int);
        fixed_dots(stem@,child);
        assert(staged@ =~= prefix(R::owned(directory)) + basename@);
        assert(prefix(R::owned(directory)).len() == name_start);
        assert(staged@.take(parent.len() as int) =~= parent@);
        assert(staged@.skip(name_start as int) =~= basename@);
    }
    Ok(Reserved {
        staged: Staged::new(R::from_bytes(staged), parent.len(), name_start),
        mode,
        _directory: directory,
    })
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn reports_cleanup<P:PublicationPath,D,E,F:FnOnce(D)->Result<(),E>>(
        target:ReservationResult<P,D,E>, close:F, cleanup:StagingCleanup<E>,
    ) -> bool {
        match target {
            Err(_) => cleanup is NoOwner,
            Ok(reserved) => cleanup matches StagingCleanup::Attempted(reply) && close.ensures((reserved._directory,),reply),
        }
    }

    pub(super) open spec fn after_supervision<P:PublicationPath,D,C,H,E,W>(
        reserved:Reserved<P,D>, editor:C, report:producer::Report<W>,
        log:Seq<publication::Event<P,H,C,E>>,
        outcome:Result<PublishOutcome<producer::Report<W>>,PublicationError<E>>,
    ) -> bool {
        if report.authorized() {
            &&& !(outcome matches Ok(PublishOutcome::ProducerReturned(_)))
            &&& publication::finished(log,*reserved.staged.path_value(),reserved.staged.destination(),
                reserved.mode,editor,match outcome { Err(e) => Err(e), _ => Ok(()) })
        } else {
            log.len() == 0 && outcome == Ok(PublishOutcome::ProducerReturned(report))
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn performed<P:PublicationPath,D,Cmd,C,H,E,B:FnOnce(&P)->Result<Cmd,E>>(
        target: ReservationResult<P,D,E>, build: B, editor: C,
        run: Option<(Cmd,producer::Report<E>)>,
        log: Seq<publication::Event<P,H,C,E>>,
        result: Result<PublishOutcome<producer::Report<E>>,PublicationError<E>>,
    ) -> bool {
        let idle = run is None && log.len() == 0;
        match target {
            Err(e) => idle && e is NotPublished && result == Err(e),
            Ok(reserved) => match run {
                None => idle && (result matches Err(PublicationError::NotPublished(UnpublishedCause::Io(BuildProducerCommand,e)))
                    && build.ensures((reserved.staged.path_value(),),Err(e))),
                Some((command,report)) => build.ensures((reserved.staged.path_value(),),Ok(command))
                    && after_supervision(reserved,editor,report,log,result),
            },
        }
    }
}

verus! {
    /// The knowledge carried by the public producer result includes failures before an editor is called.
    pub(super) proof fn producer_knowledge<P:PublicationPath,D,Cmd,C,H,E,B:FnOnce(&P)->Result<Cmd,E>>(
        target:ReservationResult<P,D,E>, build:B, editor:C, run:Option<(Cmd,producer::Report<E>)>,
        log:Seq<publication::Event<P,H,C,E>>,
        result:Result<PublishOutcome<producer::Report<E>>,PublicationError<E>>, world:publication::ArtifactState)
        requires performed(target,build,editor,run,log,result),
        ensures publication::observations(log,world) == match result {
            Ok(PublishOutcome::ProducerReturned(_)) => world is Uninstalled,
            Ok(PublishOutcome::PublishedDurably) => world is Durable,
            Err(e) => publication::permits(Err(e),world),
        },
    {
        if let Ok(reserved) = target {
            if log.len() > 0 {
            let published = match result { Err(e) => Err(e), _ => Ok(()) };
            publication::publication_knowledge(log,*reserved.staged.path_value(),reserved.staged.destination(),reserved.mode,editor,published,world);
            }
        }
    }
}

// The reservation owns the private directory throughout supervision.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(reservation).recorded(), old(reservation).events().len() == 0, old(fs).events().len() == 0, old(fs).active(),
        forall|path:&A::Path| build.requires((path,)),
        forall|cmd:Cmd| run.requires((cmd,None)),
        forall|directory:A::Directory| close.requires((directory,)),
    ensures exists|target: ReservationResult<A::Path, A::Directory, A::Error>, reply:Option<(Cmd,producer::Report<A::Error>)>|
        finished::<A>(final(reservation).events(), input@, target) &&
        #[trigger] performed(target,build,editor,reply,final(fs).events(),r.outcome) &&
        (reply matches Some((command,report)) ==> run.ensures((command,None),report)) &&
        (final(fs).events().len() > 0 ==> (reply matches Some((_,report)) && report.result() == Ok(Outcome::Exited(WaitStatus(0))))) &&
        reports_cleanup(target,close,r.cleanup),
        publication::owner_operands(final(fs).events()),
        final(fs).events().len() > 0 ==> final(fs).retired(),
        final(fs).events().len() > 0 ==> final(fs).releases() == publication::released(final(fs).events()).map_values(|owner:H| P::owner_key(&owner)),
))]
pub(super) fn produce<A, P, Cmd, B, Editor, H, Lease>(
    reservation: &mut A,
    fs: &mut P,
    run: impl FnOnce(Cmd, Option<&Lease>) -> producer::Report<A::Error> + Copy,
    input: &[u8],
    build: B,
    editor: Editor,
    close: impl FnOnce(A::Directory) -> Result<(), A::Error>,
) -> PublicationReport<PublishOutcome<producer::Report<A::Error>>, A::Error>
where
    A: Reservation,
    P: publication::Publication<A::Path, H, Editor, A::Error>,
    B: FnOnce(&A::Path) -> Result<Cmd, A::Error>,
{
    let target = reserve(reservation, input);
    proof_decl! { let ghost mut reply: Option<(Cmd,producer::Report<A::Error>)> = None; }
    let report = match target {
        Err(e) => publication::unreserved(e),
        Ok(reserved) => match build(reserved.staged.path()) {
            Err(e) => publication::remove_attempt(
                Err(PublicationError::NotPublished(UnpublishedCause::Io(
                    BuildProducerCommand,
                    e,
                ))),
                close(reserved._directory),
            ),
            Ok(command) => {
                let report = run(command, None);
                proof! { reply = Some((command,report)); }
                if report.authorizes_edit() {
                    drop(report);
                    let (published, unused) = reserved.publish(fs, editor);
                    drop(unused);
                    let cleanup = close(reserved._directory);
                    publication::remove_attempt(publication::reported(published), cleanup)
                } else {
                    // Retire the editor before the staged path even if close unwinds.
                    let staged = reserved.staged;
                    let unused = editor;
                    let cleanup = close(reserved._directory);
                    drop(unused);
                    drop(staged);
                    publication::remove_attempt(
                        Ok(PublishOutcome::ProducerReturned(report)),
                        cleanup,
                    )
                }
            }
        },
    };
    proof! {
        assert(performed(target,build,editor,reply,fs.events(),report.outcome));
        assert(reports_cleanup(target,close,report.cleanup));
    }
    report
}
