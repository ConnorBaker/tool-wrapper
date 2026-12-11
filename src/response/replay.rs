//! Depth-first traversal of response groups, file lists and decoded child frames.

#[cfg(verus_keep_ghost)]
use super::model::{self, Plan, Role, Trace, Words};
use super::{
    option::{Group, Kind},
    paths,
};
use crate::staged::{OpenFile, Owners};
use core::ops::ControlFlow;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug)]
pub(super) enum Failure<E> {
    Io(E),
    Stopped,
}

pub(super) enum Rejection<'a, F> {
    Depth(&'a [u8]),
    InvalidPath,
    InvalidSpan(&'a F),
    InvalidFrame(&'a F),
}

verus! {
    pub(super) open spec fn callback_outcome<R,E>(
        decision: Result<ControlFlow<(),Option<R>>,E>,
    ) -> Result<Option<R>,Failure<E>> {
        match decision {
            Ok(ControlFlow::Continue(word)) => Ok(word),
            Ok(ControlFlow::Break(())) => Err(Failure::Stopped),
            Err(e) => Err(Failure::Io(e)),
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn callback_observed<T,W,R,E,F:FnMut(W,&mut Owners<T>)->Result<ControlFlow<(),Option<R>>,E>>(
        before:F, after:F, word:W, proposed: Seq<T>, decision: Result<ControlFlow<(),Option<R>>,E>,
    ) -> bool {
        exists|call:&mut F, scope:&mut Owners<T>| scope.0@.len() == 0 && final(scope).0@ == proposed
            && *call == before && *final(call) == after && #[trigger] call.ensures((word,scope),decision)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|call:&mut F, scope:&mut Owners<T>| *call == *old(edit) && scope.0@.len() == 0 ==>
        #[trigger] call.requires((word,scope)),
    ensures exists|proposed:Seq<T>, decision:Result<ControlFlow<(),Option<R>>,E>|
        #[trigger] callback_observed(*old(edit),*final(edit),word,proposed,decision) &&
        r == callback_outcome(decision) &&
        final(retained).0@ == if decision matches Ok(ControlFlow::Continue(Some(_))) {
            old(retained).0@ + proposed
        } else { old(retained).0@ },
))]
pub(super) fn apply<
    T,
    W,
    R,
    E,
    F: FnMut(W, &mut Owners<T>) -> Result<ControlFlow<(), Option<R>>, E>,
>(
    retained: &mut Owners<T>,
    word: W,
    edit: &mut F,
) -> Result<Option<R>, Failure<E>> {
    let mut staged = Owners(Vec::new());
    let decision = (*edit)(word, &mut staged);
    proof! {
        assert(callback_observed(*old(edit),*edit,word,staged.0@,decision));
    }
    match decision {
        Ok(ControlFlow::Continue(Some(word))) => {
            retained.0.append(&mut staged.0);
            Ok(Some(word))
        }
        Ok(ControlFlow::Continue(None)) => Ok(None),
        Ok(ControlFlow::Break(())) => Err(Failure::Stopped),
        Err(error) => Err(Failure::Io(error)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match result {
        Ok(Some(args)) => Ok(ControlFlow::Continue(Some((args, files)))),
        Ok(None) => Ok(ControlFlow::Continue(None)),
        Err(Failure::Stopped) => Ok(ControlFlow::Break(())),
        Err(Failure::Io(e)) => Err(e),
    },
))]
pub(super) fn finish<T, K, E>(
    result: Result<Option<T>, Failure<E>>,
    files: K,
) -> SessionResult<T, K, E> {
    match result {
        Ok(Some(args)) => Ok(ControlFlow::Continue(Some((args, files)))),
        Ok(None) => Ok(ControlFlow::Continue(None)),
        Err(Failure::Stopped) => Ok(ControlFlow::Break(())),
        Err(Failure::Io(e)) => Err(e),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match result {
        Ok(ControlFlow::Break(())) => r == Ok(ControlFlow::Break(())),
        Ok(ControlFlow::Continue(_)) => r == Ok(ControlFlow::Continue(())),
        Err(error) => r == Err(error),
    },
))]
pub(super) fn visited<T, E>(result: Result<ControlFlow<(), T>, E>) -> Result<ControlFlow<()>, E> {
    Ok(match result? {
        ControlFlow::Break(()) => ControlFlow::Break(()),
        ControlFlow::Continue(_) => ControlFlow::Continue(()),
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match result {
        Ok(ControlFlow::Break(())) => r == Ok(None),
        Ok(ControlFlow::Continue(out)) => r == Ok(out),
        Err(error) => r == Err(error),
    },
))]
pub(super) fn rewritten<T, E>(
    result: Result<ControlFlow<(), Option<T>>, E>,
) -> Result<Option<T>, E> {
    Ok(match result? {
        ControlFlow::Break(()) => None,
        ControlFlow::Continue(out) => out,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        None => group.words == 0 || index as int + group.words as int > len as int,
        Some((next, original)) => original == group && index < next <= len && next as int == index as int + group.words,
    },
))]
pub(super) fn group_step<W>(
    index: usize,
    len: usize,
    group: Group<'_, W>,
) -> Option<(usize, Group<'_, W>)> {
    let next = index.checked_add(group.words)?;
    if group.words == 0 || next > len {
        return None;
    }
    Some((next, group))
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires index < old(words)@.len(),
    ensures final(words)@ == old(words)@.update(index as int, word),
))]
pub(super) fn replace_word(words: &mut [Vec<u8>], index: usize, word: Vec<u8>) {
    words[index] = word;
}

verus! {
    pub(super) open spec fn prefix<T>(a: Seq<T>, b: Seq<T>) -> bool {
        a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
    }

    pub(super) struct Progress<E,F> {
        pub visits: Trace,
        pub bytes_left: usize,
        pub registrations: model::Registrations,
        pub owners: Seq<Arc<F>>,
        pub fault: Option<E>,
    }

    // Each reply ends at one point in the same history. The first failure is
    // meaningful together with that history and carries no second copy of it.
    pub(super) open spec fn observed<T,E,F>(before: Progress<E,F>, after: Progress<E,F>, events: Trace, reply: Result<T,E>) -> bool {
        &&& after.visits == before.visits + events
        &&& after.fault == match reply { Ok(_) => None, Err(e) => Some(e) }
    }

    pub(super) open spec fn local<T,E,F>(before: Progress<E,F>, after: Progress<E,F>, events: Trace, reply: Result<T,E>) -> bool {
        &&& observed(before, after, events, reply)
        &&& after.bytes_left == before.bytes_left
        &&& after.registrations == before.registrations
        &&& after.owners == before.owners
    }

    pub(super) open spec fn keeps_owners<E,F:OpenFile>(before: Progress<E,F>, after: Progress<E,F>) -> bool {
        model::backed(before.registrations,before.owners) ==> model::backed(after.registrations,after.owners)
    }
}

proof_trait! {
    trait Traversal<F> {
        spec {
            spec fn progress(&self) -> Progress<Self::Error,Self::File>;
            spec fn file_relative() -> bool;
            spec fn source_path(frame: &F) -> Option<Seq<u8>>;
            spec fn observe(word: &Self::Word<'_>) -> Words;
            spec fn argv(frame: &F) -> Words;
            spec fn plan(frame: &F) -> Plan;
        }
        type Error;
        type File: OpenFile;
        type Word<'a>;
        fn len(&self, frame: &F) -> (len: usize) { ensures len == Self::argv(frame).len(), }

        fn group<'a>(&mut self, frame: &'a F, index: usize) -> (r: Result<(usize, Group<'a, Self::Word<'a>>), Self::Error>) {
            requires old(self).progress().fault is None, index < Self::argv(frame).len(),
                Self::argv(frame).skip(index as int) == Self::plan(frame).source().argv.skip(index as int),
            ensures local(old(self).progress(), final(self).progress(), Seq::empty(), r),
                r matches Ok((next, group)) ==> index < next <= Self::argv(frame).len() && next == index + group.words && {
                    (Self::plan(frame).source().group)(index as int) matches Some(site) &&
                        site.end == next && site.prefix == group.prefix@ && match group.kind {
                        Kind::Word(word) => site.role matches Role::Word(event) && event.word == Self::observe(&word),
                        Kind::Files { paths, separator, .. } => site.role matches Role::Files(list) && list.describes(paths@, separator),
                    }
                },
        }
        fn apply(&mut self, frame: &F, index: usize, word: Self::Word<'_>) -> (r: Result<Option<Vec<u8>>, Self::Error>) {
            requires old(self).progress().fault is None, Self::plan(frame).group(index as int).role matches Role::Word(event) &&
                event.word == Self::observe(&word),
            ensures {
                let event = Self::plan(frame).group(index as int).role->Word_0;
                &&& observed(old(self).progress(), final(self).progress(), seq![model::Event::Word(event)], r)
                &&& final(self).progress().bytes_left == old(self).progress().bytes_left
                &&& final(self).progress().registrations == old(self).progress().registrations
                &&& prefix(old(self).progress().owners,final(self).progress().owners)
                &&& match r {
                    Ok(replacement) => event.replacement == match replacement { Some(word) => Some(word@), None => None },
                    Err(_) => event.replacement is None,
                }
            },
        }
        fn validate(&mut self, frame: &F, word: &[u8]) -> (r: Result<(), Self::Error>) {
            requires old(self).progress().fault is None,
            ensures local(old(self).progress(), final(self).progress(), Seq::empty(), r),
                r is Ok ==> !word@.contains(0) && (Self::plan(frame).source().ordinary)(word@),
        }
        fn replace(&self, frame: &mut F, index: usize, word: Vec<u8>) -> (r:()) {
            requires self.progress().fault is None, index < Self::argv(old(frame)).len(),
            ensures Self::argv(final(frame)) == Self::argv(old(frame)).update(index as int, word@),
                Self::plan(final(frame)) == Self::plan(old(frame)),
        }
        fn base(frame: &F) -> (r: Option<&[u8]>) {
            ensures Self::plan(frame).source().base == match r { Some(base) => Some(base@), None => None },
        }
        fn replaying(&self, frame: &F) -> (r: bool) { ensures r == Self::plan(frame).replay, }
        fn load(&mut self, parent: &F, group: usize, start: usize, path: &[u8]) -> (r: Result<F, Self::Error>) {
            requires old(self).progress().fault is None, paths::names_field(Self::plan(parent), group as int, start as int, path@),
            ensures observed(old(self).progress(), final(self).progress(), seq![model::Event::Read(Self::plan(parent).child(group as int,start as int).address,path@)], r),
                final(self).progress().bytes_left <= old(self).progress().bytes_left, final(self).progress().registrations == old(self).progress().registrations,
                final(self).progress().owners == old(self).progress().owners,
                r matches Ok(child) ==> Self::plan(&child) == Self::plan(parent).child(group as int, start as int)
                    && Self::argv(&child) == Self::plan(&child).source().argv
                    && (Self::plan(&child).source().input matches Some(input) && Self::source_path(&child) == Some(input.source)
                        && super::load::child_input(input, Self::file_relative(), path@, input.source,
                            Self::argv(&child), old(self).progress().bytes_left, final(self).progress().bytes_left)),
        }
        fn stage(&mut self, child: F, depth: u8) -> (r: Result<Vec<u8>, Self::Error>) {
            requires old(self).progress().fault is None, Self::plan(&child).remaining(depth as nat, 0).expansion.changed,
                model::complete(old(self).progress().registrations, Self::plan(&child), depth as nat, Self::argv(&child)),
            ensures observed(old(self).progress(), final(self).progress(), Seq::empty(), r),
                final(self).progress().bytes_left == old(self).progress().bytes_left, final(self).progress().registrations == match r {
                    Ok(_) => old(self).progress().registrations.insert((Self::plan(&child), depth as nat)),
                    Err(_) => old(self).progress().registrations,
                },
                match r {
                    Ok(path) => {
                        let image = Self::plan(&child).source().image;
                        let owner = final(self).progress().owners.last();
                        &&& path@ == image.path && Self::argv(&child) == image.words
                        &&& model::valid_image(Self::plan(&child).source())
                        &&& final(self).progress().owners == old(self).progress().owners.push(owner)
                        &&& model::backs(owner,image)
                    },
                    Err(_) => final(self).progress().owners == old(self).progress().owners,
                },
        }
        fn next_file(&mut self, frame: &F, group:usize, input:&[u8], separator:Option<u8>, cursor:usize) -> (r: Result<Option<super::bounds::IncludeField>,Self::Error>) {
            requires old(self).progress().fault is None, cursor <= input.len(), Self::plan(frame).has_list(group as int, input@, separator),
            ensures local(old(self).progress(), final(self).progress(), seq![model::Event::NextField(Self::plan(frame).address,group as int,cursor as int)], r),
                (Self::plan(frame).list(group as int).field)(cursor as int) == match r { Ok(f) => Ok(f), Err(_) => Err(()) },
        }
        fn encode_file(&self, frame:&F, group:usize, path:Vec<u8>, separator:Option<u8>) -> (r:Option<Vec<u8>>) {
            requires Self::plan(frame).has_list(group as int, Self::plan(frame).list(group as int).input, separator),
            ensures (Self::plan(frame).list(group as int).encode)(path@) == match r { Some(b) => Some(b@), None => None },
        }
        fn reject(&mut self, reason: Rejection<'_, F>) -> (e: Self::Error) {
            requires old(self).progress().fault is None,
            ensures local::<(),_,_>(old(self).progress(), final(self).progress(), Seq::empty(), Err(e)),
        }
    }
}

verus! {
    // A walk stays within its byte budget and extends the ordered callback
    // prefix. A successful walk visits the entire expansion.
    pub(super) open spec fn traversal_result<T,E,F:OpenFile>(before: Progress<E,F>, after: Progress<E,F>, expansion: Trace, result: Result<T,E>) -> bool {
        let expected = before.visits + expansion;
        &&& after.bytes_left <= before.bytes_left
        &&& model::registrations_grow(before.registrations, after.registrations)
        &&& keeps_owners(before,after)
        &&& after.fault == match result {Err(e) => Some(e), Ok(_) => None}
        &&& prefix(before.visits, after.visits)
        &&& match result { Err(_) => prefix(after.visits, expected), Ok(_) => after.visits == expected }
    }
}

proof_trait! {
    trait Session<F, E>: Traversal<F, Error = Failure<E>> {
        spec {}

        fn into_argv(frame: F) -> (args: Vec<Vec<u8>>) {
            ensures crate::quoting::word_bytes(args@) == Self::argv(&frame),
        }

        fn into_files(self) -> (files: Owners<Arc<Self::File>>) {
            ensures files.0@ == self.progress().owners,
        }
    }
}

type SessionResult<T, K, E> = Result<ControlFlow<(), Option<(T, K)>>, E>;
type ReplayResult<F, E> = SessionResult<Vec<Vec<u8>>, Owners<Arc<F>>, E>;

verus! {
    pub(super) open spec fn returned<I: Session<F,E>,F,E>(root: Plan, depth: nat, before: I, after: I,
        output: ReplayResult<I::File,E>) -> bool {
        let run = root.remaining(depth,0);
        let progress = after.progress();
        &&& traversal_result(before.progress(),progress,run.expansion.trace,
            match progress.fault { None => Ok(()), Some(e) => Err(e) })
        &&& match progress.fault {
            Some(Failure::Io(e)) => output == Err(e),
            Some(Failure::Stopped) => output == Ok(ControlFlow::Break(())),
            None if run.expansion.changed => output matches Ok(ControlFlow::Continue(Some((args,files))))
                && files.0@ == progress.owners && model::complete(progress.registrations,root,depth,crate::quoting::word_bytes(args@))
                && model::backed(run.owners,files.0@),
            None => output == Ok(ControlFlow::Continue(None)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(output =>
    requires io.progress().fault is None, I::argv(&frame) == I::plan(&frame).source().argv,
        model::backed(io.progress().registrations,io.progress().owners),
    ensures exists|after:I| #[trigger] returned(I::plan(&frame),depth as nat,io,after,output),
))]
pub(super) fn session<F, E, I: Session<F, E>>(
    mut io: I,
    mut frame: F,
    depth: u8,
) -> ReplayResult<I::File, E> {
    proof_decl! { let ghost initial = io; let ghost root = I::plan(&frame); }
    let traversed = walk(&mut io, &mut frame, depth);
    proof_decl! { let ghost after = io; }
    let words = match traversed {
        Ok(true) => Ok(Some(I::into_argv(frame))),
        Ok(false) => Ok(None),
        Err(error) => Err(error),
    };
    let output = finish(words, io.into_files());
    proof! { assert(returned(root,depth as nat,initial,after,output)); }
    output
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).progress().fault is None,
        I::argv(old(frame)) == I::plan(old(frame)).source().argv,
    ensures {
        let plan = I::plan(old(frame));
        let expansion = plan.remaining(depth as nat, 0).expansion;
        &&& traversal_result(old(io).progress(), final(io).progress(), expansion.trace, r)
        &&& I::plan(final(frame)) == plan
        &&& r matches Ok(edited) ==> edited == expansion.changed && (!edited || !expansion.missed_rebase)
            && model::complete(final(io).progress().registrations, plan, depth as nat, I::argv(final(frame)))
    },
    decreases depth, 2int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
pub(super) fn walk<F, I: Traversal<F>>(
    io: &mut I,
    frame: &mut F,
    depth: u8,
) -> Result<bool, I::Error> {
    proof_decl! {
        let ghost plan = I::plan(frame);
        let ghost suffix = |i: int| plan.remaining(depth as nat, i);
        let ghost full = suffix(0);
    }
    let len = io.len(frame);
    let mut index = 0;
    let mut did_edit = false;
    let mut invalid_rebase = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant model::registrations_grow(old(io).progress().registrations, io.progress().registrations),
            keeps_owners(old(io).progress(),io.progress()),
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            I::plan(frame) == plan, plan == I::plan(old(frame)), I::argv(frame).len() == plan.source().argv.len() == len, index <= len,
            I::argv(frame).skip(index as int) == plan.source().argv.skip(index as int),
            suffix == (|i: int| plan.remaining(depth as nat, i)), full == suffix(0),
            io.progress().visits + suffix(index as int).expansion.trace == old(io).progress().visits + full.expansion.trace,
            prefix(old(io).progress().visits, io.progress().visits),
            (did_edit || suffix(index as int).expansion.changed) == full.expansion.changed,
            (invalid_rebase || suffix(index as int).expansion.missed_rebase) == full.expansion.missed_rebase,
            I::argv(frame).take(index as int) + suffix(index as int).out == full.out,
            full.admitted == suffix(index as int).admitted,
            full.owners.subset_of(io.progress().registrations.union(suffix(index as int).owners)),
        decreases len-index,
    ))]
    while index < len {
        proof_decl! {
            let ghost start_kept = io.progress().registrations;
            let ghost start = index as int;
            let ghost before_group = I::argv(frame);
        }
        let (next, replacement) = {
            let (next, Group { prefix, kind, .. }) = io.group(frame, index)?;
            proof! { assert(suffix(start) == plan.emit(depth as nat, start).then(suffix(next as int))); }
            let replacement = match kind {
                Kind::Word(word) => {
                    proof_decl! { let ghost before = io.progress(); }
                    let decision = io.apply(frame, index, word);
                    proof! {
                        if model::backed(before.registrations,before.owners) {
                            model::keep_owners(before.registrations,before.owners,io.progress().owners);
                        }
                    }
                    match decision? {
                        Some(value) => {
                            let word = prefixed(prefix, value);
                            io.validate(frame, &word)?;
                            Some((word, true))
                        }
                        None => None,
                    }
                }
                Kind::Files { paths, separator } => {
                    let selection = paths::walk(io, frame, index, paths, separator, depth);
                    proof! { model::join_registrations(old(io).progress().registrations, start_kept, io.progress().registrations); }
                    let (selection, missed_here) = selection?;
                    invalid_rebase |= missed_here;
                    let edited = matches!(selection, paths::PathEdit::Stage(_));
                    match selection {
                        paths::PathEdit::Keep => None,
                        paths::PathEdit::Stage(word) | paths::PathEdit::Rebase(word) => {
                            Some((prefixed(prefix, word), edited))
                        }
                    }
                }
            };
            (next, replacement)
        };
        proof_decl! {
            let ghost head = plan.emit(depth as nat, start);
            let ghost rest = suffix(next as int);
        }
        proof! {
            let output = match &replacement { Some((word, _)) => word@, None => plan.source().argv[next-1] };
            assert(head.admitted && head.owners.subset_of(io.progress().registrations));
            assert(head.out == plan.source().argv.subrange(start, next-1).push(output));
        }
        index = next;
        if let Some((word, edited)) = replacement {
            io.replace(frame, index - 1, word);
            did_edit |= edited;
        }
        proof! {
            let after = I::argv(frame);
            let orig = plan.source().argv;
            let end = index as int;
            assert(after.take(end) =~= before_group.take(start) + head.out) by {
                assert forall|i: int| 0 <= i < end implies
                    after[i] == (before_group.take(start) + head.out)[i] by {
                    if i >= start { assert(before_group.skip(start)[i-start] == orig[i]); }
                }
            }
            assert(after.skip(end) =~= orig.skip(end)) by {
                assert forall|i: int| end <= i < len implies after[i] == orig[i] by {
                    assert(before_group.skip(start)[i-start] == orig[i]);
                }
            }
            assert(after.take(end) + rest.out =~= before_group.take(start) + suffix(start).out);
        }
    }
    if did_edit && invalid_rebase {
        return Err(io.reject(Rejection::InvalidFrame(frame)));
    }
    proof! {
        assert(I::argv(frame).take(index as int) =~= I::argv(frame));
        assert(suffix(index as int) == model::Run::empty(Seq::empty(),true));
    }
    Ok(did_edit)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == prefix@ + value@,))]
fn prefixed(prefix: &[u8], value: Vec<u8>) -> Vec<u8> {
    if prefix.is_empty() {
        return value;
    }
    let mut word = Vec::new();
    word.extend_from_slice(prefix);
    word.extend_from_slice(&value);
    word
}
