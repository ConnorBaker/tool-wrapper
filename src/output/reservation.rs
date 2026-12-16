//! Preflight a destination, then retain the private directory that will hold its staged basename.

#[cfg(verus_keep_ghost)]
use super::publication::StagingCleanup;
use super::publication::{
    self, Lookup, PublicationError, PublicationOperation::*, PublicationPath, PublicationReport,
    PublishOutcome, RenameMode, Staged, UnpublishedCause,
};
#[cfg(not(verus_keep_ghost))]
use crate::process::{completion, producer};
use crate::unix_path::directory_prefix;
#[cfg(verus_keep_ghost)]
use crate::{
    child::{Outcome, WaitStatus},
    completion, producer,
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
        ensures publication::finished(final(fs).events(),*self.staged.path_value(),self.staged.destination(),self.mode,editor,r),
            publication::commit_operands(final(fs).events(),*self.staged.path_value(),self.staged.destination(),self.mode),
            publication::owner_operands(final(fs).events()),
            final(fs).retired(), final(fs).scope() == old(fs).scope(),
    ))]
    pub(super) fn publish<H, C, E, I: publication::Publication<P, H, C, E>>(
        &self,
        fs: &mut I,
        editor: C,
    ) -> Result<(), PublicationError<E>> {
        publication::publish(fs, &self.staged, self.mode, editor)
    }
}

proof_trait! {
    pub(super) trait Retire<P:PublicationPath,D,C,E>: completion::Resources<(Reserved<P,D>,C),Error=E,Discarded=Result<(),E>> {
        spec {
            spec fn closed(directory:D, result:Result<(),E>) -> bool;
            proof fn discarded_stage(capture:(Reserved<P,D>,C), result:Result<(),E>)
                requires Self::discarded(capture,result),
                ensures Self::closed(capture.0._directory,result);
        }
        fn retire(&mut self, directory:D) -> (result:Result<(),E>) {
            ensures final(self).state() == old(self).state(), Self::closed(directory,result),
        }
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
        path.len() >= suffix.len() && path.skip(path.len() - suffix.len()) == suffix
    }

    pub(super) open spec fn directory_spelling(path: Seq<u8>) -> bool {
        ends(path, seq![b'/']) || ends(path, seq![b'/', b'.']) || ends(path, seq![b'/', b'.', b'.'])
            || path == seq![b'.'] || path == seq![b'.', b'.']
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == ends(path@, suffix@),))]
fn ends_with(path: &[u8], suffix: &[u8]) -> bool {
    path.len() >= suffix.len() && crate::bytes::equal(&path[path.len() - suffix.len()..], suffix)
}

// POSIX gives these spellings directory semantics even when the final entry
// does not exist. Reject them before `absolute` or `file_name` can erase them.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == directory_spelling(path@),))]
#[expect(
    clippy::byte_char_slices,
    reason = "Verus verifies the individual suffix bytes"
)]
pub(super) fn directory_target(path: &[u8]) -> bool {
    let slash = [b'/'];
    let dot = [b'.'];
    let dot_dot = [b'.', b'.'];
    let slash_dot = [b'/', b'.'];
    let slash_dot_dot = [b'/', b'.', b'.'];
    proof! {
        assert(slash@ =~= seq![b'/']);
        assert(dot@ =~= seq![b'.']);
        assert(dot_dot@ =~= seq![b'.', b'.']);
        assert(slash_dot@ =~= seq![b'/', b'.']);
        assert(slash_dot_dot@ =~= seq![b'/', b'.', b'.']);
    }
    ends_with(path, slash.as_slice())
        || ends_with(path, slash_dot.as_slice())
        || ends_with(path, slash_dot_dot.as_slice())
        || crate::bytes::equal(path, dot.as_slice())
        || crate::bytes::equal(path, dot_dot.as_slice())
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
    pub(super) open spec fn reports_cleanup<P:PublicationPath,D,C,E,G:Retire<P,D,C,E>>(
        target:ReservationResult<P,D,E>, cleanup:StagingCleanup<E>,
    ) -> bool {
        match target {
            Err(_) => cleanup is NoOwner,
            Ok(reserved) => cleanup matches StagingCleanup::Attempted(reply) && G::closed(reserved._directory,reply),
        }
    }

    pub(super) open spec fn after_supervision<P:PublicationPath,D,C,H,E,W>(
        reserved:Reserved<P,D>, editor:C, report:producer::RunResult<W>,
        log:Seq<publication::Event<P,H,C,E>>,
        outcome:Result<PublishOutcome<producer::RunResult<W>>,PublicationError<E>>,
    ) -> bool {
        if report.result() == Ok(Outcome::Exited(WaitStatus(0))) {
            match outcome {
                Ok(PublishOutcome::PublishedDurably) => publication::finished(log,*reserved.staged.path_value(),reserved.staged.destination(),reserved.mode,editor,Ok(())),
                Err(e) => publication::finished(log,*reserved.staged.path_value(),reserved.staged.destination(),reserved.mode,editor,Err(e)),
                _ => false,
            }
        } else {
            log.len() == 0 && outcome == Ok(PublishOutcome::ProducerReturned(report))
        }
    }

    pub(super) open spec fn performed<P:PublicationPath,D,Cmd,S,C,H,E,B:producer::Builder<P,Command=Cmd,Error=E>>(
        target: ReservationResult<P,D,E>, build: B, scratch: S, editor: C,
        run: Option<(Cmd,S,producer::RunResult<E>)>, state: completion::CompletionState<(Reserved<P,D>,C),E>,
        log: Seq<publication::Event<P,H,C,E>>,
        result: Result<PublishOutcome<producer::RunResult<E>>,PublicationError<E>>,
    ) -> bool {
        let idle = run is None && state is Pending && log.len() == 0;
        match target {
            Err(e) => idle && e is NotPublished && result == Err(e),
            Ok(reserved) => match build.prepared(*reserved.staged.path_value()) {
                Err(e) => idle && result == Err(PublicationError::NotPublished(UnpublishedCause::Io(BuildProducerCommand,e))),
                Ok(command) => match run {
                    Some((c,lease,outcome)) => {
                        &&& c == command && lease == scratch
                        &&& after_supervision(reserved,editor,outcome,log,result)
                        &&& match outcome.result() {
                            Ok(Outcome::Exited(WaitStatus(0))) => state is ScratchReleased,
                            Err(_) => state == completion::CompletionState::ReleasedOnError((reserved,editor)),
                            _ => state == completion::CompletionState::Discarded((reserved,editor)),
                        }
                    },
                    None => false,
                },
            },
        }
    }
}

verus! {
    /// The knowledge carried by the public producer result includes failures before an editor is called.
    pub(super) proof fn producer_knowledge<P:PublicationPath,D,Cmd,S,C,H,E,B:producer::Builder<P,Command=Cmd,Error=E>>(
        target:ReservationResult<P,D,E>, build:B, scratch:S, editor:C, run:Option<(Cmd,S,producer::RunResult<E>)>,
        state:completion::CompletionState<(Reserved<P,D>,C),E>, log:Seq<publication::Event<P,H,C,E>>,
        result:Result<PublishOutcome<producer::RunResult<E>>,PublicationError<E>>, world:publication::ArtifactState)
        requires performed(target,build,scratch,editor,run,state,log,result),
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

// Keep the reserved directory owner with the editor across supervision, including
// the branch that discards the editor before returning the producer report.
#[expect(
    clippy::too_many_arguments,
    reason = "each mutable argument records a distinct ordered protocol"
)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(reservation).recorded(), old(reservation).events().len() == 0, old(fs).events().len() == 0, old(fs).active(),
        old(runner).run() is None, old(resources).state() is Pending,
    ensures exists|target: ReservationResult<A::Path, A::Directory, A::Error>|
        finished::<A>(final(reservation).events(), input@, target) &&
        #[trigger] performed(target,build,scratch,editor,final(runner).run(),final(resources).state(),
            final(fs).events(),r.outcome) &&
        reports_cleanup::<A::Path,A::Directory,Editor,A::Error,G>(target,r.cleanup),
        publication::owner_operands(final(fs).events()),
        final(fs).events().len() > 0 ==> final(fs).retired(),
        final(fs).events().len() > 0 ==> (final(runner).run() matches Some((_,_,report)) && report.result() == Ok(Outcome::Exited(WaitStatus(0)))),
))]
pub(super) fn produce<A, P, R, G, B, Editor, H>(
    reservation: &mut A,
    fs: &mut P,
    runner: &mut R,
    resources: &mut G,
    input: &[u8],
    build: B,
    scratch: R::Scratch,
    editor: Editor,
) -> PublicationReport<PublishOutcome<producer::RunResult<A::Error>>, A::Error>
where
    A: Reservation,
    P: publication::Publication<A::Path, H, Editor, A::Error>,
    R: producer::Runner<Error = A::Error>,
    G: Retire<A::Path, A::Directory, Editor, A::Error, Scratch = R::Scratch>,
    B: producer::Builder<A::Path, Command = R::Command, Error = A::Error>,
{
    let target = reserve(reservation, input);
    let report = match target {
        Err(e) => publication::unreserved(e),
        Ok(reserved) => match build.command(reserved.staged.path()) {
            Err(e) => publication::remove_attempt(
                Err(PublicationError::NotPublished(UnpublishedCause::Io(
                    BuildProducerCommand,
                    e,
                ))),
                resources.retire(reserved._directory),
            ),
            Ok(command) => {
                proof_decl! { let ghost captured = (reserved,editor); }
                match producer::gate(
                    runner,
                    resources,
                    command,
                    scratch,
                    (reserved, editor),
                    false,
                ) {
                    Err((report, reply)) => {
                        proof! { G::discarded_stage(captured,reply); }
                        publication::remove_attempt(
                            Ok(PublishOutcome::ProducerReturned(report)),
                            reply,
                        )
                    }
                    Ok((reserved, editor)) => {
                        let published = reserved.publish(fs, editor);
                        let cleanup = resources.retire(reserved._directory);
                        publication::remove_attempt(publication::reported(published), cleanup)
                    }
                }
            }
        },
    };
    proof! {
        assert(performed(target,build,scratch,editor,runner.run(),resources.state(),fs.events(),report.outcome));
        assert(reports_cleanup::<A::Path,A::Directory,Editor,A::Error,G>(target,report.cleanup));
    }
    report
}
