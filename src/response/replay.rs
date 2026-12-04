//! Depth-first traversal of response groups, file lists and decoded child frames.

#[cfg(verus_keep_ghost)]
use super::model::{self, Plan, Role, Trace, Words, changes, changes_join};
use super::{
    option::{Group, Kind},
    paths,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug)]
pub(super) enum Failure<E> {
    Io(E),
    Stopped,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match decision {
        Ok(core::ops::ControlFlow::Continue(word)) => Ok(word),
        Ok(core::ops::ControlFlow::Break(())) => Err(Failure::Stopped),
        Err(e) => Err(Failure::Io(e)),
    },
))]
pub(super) fn callback_result<R, E>(
    decision: Result<core::ops::ControlFlow<(), Option<R>>, E>,
) -> Result<Option<R>, Failure<E>> {
    match decision {
        Ok(core::ops::ControlFlow::Continue(word)) => Ok(word),
        Ok(core::ops::ControlFlow::Break(())) => Err(Failure::Stopped),
        Err(e) => Err(Failure::Io(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match result {
        Ok(Some(args)) => Ok(Some((args, files))),
        Ok(None) | Err(Failure::Stopped) => Ok(None),
        Err(Failure::Io(e)) => Err(e),
    },
))]
pub(super) fn rewrite_result<T, K, E>(
    result: Result<Option<T>, Failure<E>>,
    files: K,
) -> Result<Option<(T, K)>, E> {
    match result {
        Ok(Some(args)) => Ok(Some((args, files))),
        Ok(None) | Err(Failure::Stopped) => Ok(None),
        Err(Failure::Io(error)) => Err(error),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match result {
        Ok(_) => Ok(core::ops::ControlFlow::Continue(())),
        Err(Failure::Stopped) => Ok(core::ops::ControlFlow::Break(())),
        Err(Failure::Io(e)) => Err(e),
    },
))]
pub(super) fn visit_result<T, E>(
    result: Result<T, Failure<E>>,
) -> Result<core::ops::ControlFlow<()>, E> {
    match result {
        Ok(_) => Ok(core::ops::ControlFlow::Continue(())),
        Err(Failure::Stopped) => Ok(core::ops::ControlFlow::Break(())),
        Err(Failure::Io(error)) => Err(error),
    }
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
}

proof_trait! {
    trait Traversal<F> {
        spec {
            spec fn visits(&self) -> Trace;
            spec fn bytes_left(&self) -> usize;
            spec fn file_relative() -> bool;
            spec fn source_path(frame: &F) -> Option<Seq<u8>>;
            spec fn registrations(&self) -> model::Registrations;
            spec fn fault(&self) -> Option<(Self::Error, Trace)>;
            spec fn observe(word: &Self::Word<'_>) -> Words;
            spec fn argv(frame: &F) -> Words;
            spec fn plan(frame: &F) -> Plan;
        }
        type Error;
        type Word<'a>;
        fn into_words(frame: F) -> (words: Vec<Vec<u8>>) {
            ensures crate::quoting::word_bytes(words@) == Self::argv(&frame),
        }
        fn len(&self, frame: &F) -> (len: usize) { ensures len == Self::argv(frame).len(), }

        fn group<'a>(&mut self, frame: &'a F, index: usize) -> (r: Result<(usize, Group<'a, Self::Word<'a>>), Self::Error>) {
            requires old(self).fault() is None, index < Self::argv(frame).len(),
                Self::argv(frame).skip(index as int) == Self::plan(frame).source().argv.skip(index as int),
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits(),
                final(self).fault() == match r {Err(e) => Some((e, old(self).visits())), Ok(_) => None},
                r matches Ok((next, group)) ==> index < next <= Self::argv(frame).len() && next == index + group.words && {
                    let plan = Self::plan(frame);
                    &&& (plan.source().prefix)(index as int) == group.prefix@
                    &&& (plan.source().group)(index as int) matches Some((end, role)) &&
                            end == next && match group.kind {
                        Kind::Word(word) => role matches Role::Word(event) && event.word == Self::observe(&word),
                        Kind::Files { paths, separator, .. } => role == Role::Files(paths@, separator),
                    }
                },
        }
        fn apply(&mut self, frame: &F, index: usize, word: Self::Word<'_>) -> (r: Result<Option<Vec<u8>>, Self::Error>) {
            requires old(self).fault() is None, (Self::plan(frame).source().group)(index as int) matches Some((_, Role::Word(event))) &&
                event.word == Self::observe(&word),
            ensures {
                let event = (Self::plan(frame).source().group)(index as int)->Some_0.1->Word_0;
                &&& final(self).bytes_left() == old(self).bytes_left()
                &&& final(self).registrations() == old(self).registrations()
                &&& final(self).visits() == old(self).visits().push(model::Event::Word(event))
                &&& match r {
                    Ok(replacement) => event.replacement == match replacement { Some(word) => Some(word@), None => None },
                    Err(_) => event.replacement is None,
                }
                &&& final(self).fault() == match r {Err(e) => Some((e, final(self).visits())), Ok(_) => None}
            },
        }
        fn validate(&mut self, frame: &F, word: &[u8]) -> (r: Result<(), Self::Error>) {
            requires old(self).fault() is None,
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits(),
                r is Ok ==> !word@.contains(0) && (Self::plan(frame).source().ordinary)(word@),
                final(self).fault() == match r {Err(e) => Some((e, final(self).visits())), Ok(()) => None},
        }
        fn replace(&self, frame: &mut F, index: usize, word: Vec<u8>) -> (r:()) {
            requires self.fault() is None, index < Self::argv(old(frame)).len(),
            ensures Self::argv(final(frame)) == Self::argv(old(frame)).update(index as int, word@),
                Self::plan(final(frame)) == Self::plan(old(frame)),
        }
        fn base(frame: &F) -> (r: Option<&[u8]>) {
            ensures Self::plan(frame).source().base == match r { Some(base) => Some(base@), None => None },
        }
        fn replaying(&self, frame: &F) -> (r: bool) { ensures r == Self::plan(frame).replay, }
        fn load(&mut self, parent: &F, group: usize, start: usize, path: &[u8]) -> (r: Result<F, Self::Error>) {
            requires old(self).fault() is None, paths::names_field(Self::plan(parent), group as int, start as int, path@),
            ensures final(self).bytes_left() <= old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits().push(model::Event::Read(Self::plan(parent).child(group as int,start as int).address,path@)),
                final(self).fault() == match r {Err(e) => Some((e, final(self).visits())), Ok(_) => None},
                r matches Ok(child) ==> Self::plan(&child) == Self::plan(parent).child(group as int, start as int)
                    && Self::argv(&child) == Self::plan(&child).source().argv
                    && (Self::plan(&child).source().input matches Some(input) && Self::source_path(&child) == Some(input.source)
                        && super::load::child_input(input, Self::file_relative(), path@, input.source,
                            Self::argv(&child), old(self).bytes_left(), final(self).bytes_left())),
        }
        fn stage(&mut self, child: F, depth: u8) -> (r: Result<Vec<u8>, Self::Error>) {
            requires old(self).fault() is None, changes(Self::plan(&child).remaining(depth as nat, 0)),
                model::complete(old(self).registrations(), Self::plan(&child), depth as nat, Self::argv(&child)),
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == match r {
                    Ok(_) => old(self).registrations().insert((Self::plan(&child), depth as nat)),
                    Err(_) => old(self).registrations(),
                }, final(self).visits() == old(self).visits(),
                r matches Ok(path) ==> {
                    let image = Self::plan(&child).source().image;
                    &&& path@ == image.path && Self::argv(&child) == image.words
                    &&& model::valid_image(Self::plan(&child).source())
                },
                final(self).fault() == match r {Err(e) => Some((e, final(self).visits())), Ok(_) => None},
        }
        fn next_file(&mut self, frame: &F, group:usize, input:&[u8], separator:Option<u8>, cursor:usize) -> (r: Result<Option<super::bounds::IncludeField>,Self::Error>) {
            requires old(self).fault() is None, cursor <= input.len(), Self::plan(frame).list(group as int) == Some((input@, separator)),
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits().push(model::Event::NextField(Self::plan(frame).address,group as int,cursor as int)),
                final(self).fault() == match r {Err(e) => Some((e, final(self).visits())), Ok(_) => None},
                ((Self::plan(frame).source().fields)(group as int))(cursor as int) == match r { Ok(f) => Ok(f), Err(_) => Err(()) },
        }
        fn encode_file(&self, frame:&F, group:usize, path:Vec<u8>, separator:Option<u8>) -> (r:Option<Vec<u8>>) {
            requires Self::plan(frame).list(group as int) matches Some((_, sep)) && sep == separator,
            ensures ((Self::plan(frame).source().encode_file)(group as int))(path@) == match r { Some(b) => Some(b@), None => None },
        }
        fn depth_error(&mut self, path: &[u8]) -> (e: Self::Error) {
            requires old(self).fault() is None,
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits(), final(self).fault() == Some((e, final(self).visits())),
        }
        fn invalid_path(&mut self) -> (e: Self::Error) {
            requires old(self).fault() is None,
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits(), final(self).fault() == Some((e, final(self).visits())),
        }
        fn invalid_frame(&mut self, frame: &F) -> (e: Self::Error) {
            requires old(self).fault() is None,
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits(), final(self).fault() == Some((e, final(self).visits())),
        }
        fn invalid_span(&mut self, frame: &F) -> (e: Self::Error) {
            requires old(self).fault() is None,
            ensures final(self).bytes_left() == old(self).bytes_left(), final(self).registrations() == old(self).registrations(), final(self).visits() == old(self).visits(), final(self).fault() == Some((e, final(self).visits())),
        }
    }
}

verus! {
    // A walk stays within its byte budget and extends the ordered callback
    // prefix. A successful walk visits the entire expansion.
    pub(super) open spec fn traversal_result<F, I: Traversal<F>, T>(before: &I, after: &I,
        expansion: Trace, result: Result<T,I::Error>) -> bool {
        let expected = before.visits() + expansion;
        &&& after.bytes_left() <= before.bytes_left()
        &&& model::registrations_grow(before.registrations(), after.registrations())
        &&& after.fault() == match result {Err(e) => Some((e, after.visits())), Ok(_) => None}
        &&& prefix(before.visits(), after.visits())
        &&& match result { Err(_) => prefix(after.visits(), expected), Ok(_) => after.visits() == expected }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).fault() is None, I::argv(&frame) == I::plan(&frame).source().argv,
    ensures {
        let plan = I::plan(&frame);
        let trace = plan.remaining(depth as nat, 0);
        &&& traversal_result::<F,I,_>(old(io), final(io), trace, r)
        &&& r matches Ok(selection) ==> match selection {
            Some(argv) => changes(trace) && model::complete(final(io).registrations(), plan, depth as nat,
                crate::quoting::word_bytes(argv@)),
            None => !changes(trace),
        }
    },
))]
pub(super) fn rewrite_frame<F, I: Traversal<F>>(
    io: &mut I,
    mut frame: F,
    depth: u8,
) -> Result<Option<Vec<Vec<u8>>>, I::Error> {
    if walk(io, &mut frame, depth)? {
        Ok(Some(I::into_words(frame)))
    } else {
        Ok(None)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).fault() is None,
        I::argv(old(frame)) == I::plan(old(frame)).source().argv,
    ensures {
        let expansion = I::plan(old(frame)).remaining(depth as nat, 0);
        &&& traversal_result::<F,I,_>(old(io), final(io), expansion, r)
        &&& I::plan(final(frame)) == I::plan(old(frame))
        &&& r matches Ok(did_edit) ==> did_edit == changes(expansion) &&
            model::complete(final(io).registrations(), I::plan(final(frame)), depth as nat, I::argv(final(frame)))
    },
    decreases depth, 2int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
pub(super) fn walk<F, I: Traversal<F>>(
    io: &mut I,
    frame: &mut F,
    depth: u8,
) -> Result<bool, I::Error> {
    let len = io.len(frame);
    let mut index = 0;
    let mut did_edit = false;
    let mut invalid_rebase = false;
    proof! { reveal(model::assembled); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant model::assembled(io.registrations(), I::plan(frame), depth as nat, I::argv(frame).take(index as int)),
            model::registrations_grow(old(io).registrations(), io.registrations()),
            io.bytes_left() <= old(io).bytes_left(), io.fault() is None, index <= len, I::argv(frame).len() == len,
            I::plan(frame) == I::plan(old(frame)),
            I::plan(frame).source().argv.len() == len,
            I::argv(frame).skip(index as int) == I::plan(frame).source().argv.skip(index as int),
            io.visits()+I::plan(frame).remaining(depth as nat, index as int) == old(io).visits()+I::plan(old(frame)).remaining(depth as nat, 0),
            prefix(old(io).visits(), io.visits()),
            (did_edit || changes(I::plan(frame).remaining(depth as nat, index as int))) ==
                changes(I::plan(frame).remaining(depth as nat, 0)),
        decreases len-index,
    ))]
    while index < len {
        proof_decl! {
            let ghost start_kept = io.registrations();
            let ghost start = index as int;
            let ghost before_group = I::argv(frame);
            let ghost plan = I::plan(frame);
        }
        let (next, replacement) = {
            let (next, Group { prefix, kind, .. }) = io.group(frame, index)?;
            proof! {
                let role = (plan.source().group)(index as int)->Some_0.1;
                let head = match role {
                    Role::Word(event) => seq![model::Event::Word(event)],
                    Role::Files(input, _) => paths::field_words((plan.address,index as int),(plan.source().fields)(index as int), input, 0, plan.children(depth as nat, index as int)),
                };
                changes_join(head, plan.remaining(depth as nat, next as int));
                if let Role::Word(event) = role {
                    reveal_with_fuel(Seq::filter, 2);
                    assert(head.drop_last() =~= Seq::empty());
                    assert(changes(head) == (event.replacement is Some));
                }
            }
            let replacement = match kind {
                Kind::Word(word) => match io.apply(frame, index, word)? {
                    Some(value) => {
                        let word = prefixed(prefix, value);
                        io.validate(frame, &word)?;
                        Some((word, true))
                    }
                    None => None,
                },
                Kind::Files { paths, separator } => {
                    let selection = paths::walk(
                        io,
                        frame,
                        index,
                        paths,
                        separator,
                        depth,
                        &mut invalid_rebase,
                    );
                    proof! { model::join_registrations(old(io).registrations(), start_kept, io.registrations()); }
                    let selection = selection?;
                    let edited = matches!(selection, paths::PathEdit::Stage(_));
                    match selection {
                        paths::PathEdit::Keep => None,
                        paths::PathEdit::Stage(word) | paths::PathEdit::Rebase(word) => {
                            Some((prefixed(prefix, word), edited))
                        }
                    }
                }
            };
            proof! {
                let original = plan.source().argv[next-1];
                let output = match &replacement { Some((word, _)) => word@, None => original };
                assert(model::last_word(io.registrations(), plan, depth as nat, start, next as int, output)) by {
                    reveal(model::last_word);
                }
            }
            (next, replacement)
        };
        proof_decl! { let ghost output = match &replacement {
            Some((word, _)) => word@, None => plan.source().argv[next-1],
        }; }
        index = next;
        if let Some((word, edited)) = replacement {
            io.replace(frame, index - 1, word);
            proof! { assert(I::argv(frame).skip(index as int) =~= before_group.skip(index as int)); }
            did_edit |= edited;
        }
        proof! {
            let after = I::argv(frame);
            let orig = plan.source().argv;
            let end = next as int;
            assert(after.take(start) =~= before_group.take(start));
            assert(before_group.skip(start).skip(end-start) =~= before_group.skip(end));
            assert(orig.skip(start).skip(end-start) =~= orig.skip(end));
            assert(after.subrange(start,end).drop_last() =~= orig.subrange(start,end-1));
            assert(before_group.skip(start)[end-start-1] == before_group[end-1]);
            assert(orig.skip(start)[end-start-1] == orig[end-1]);
            assert(after[end-1] == output);
            assert(model::group_output(io.registrations(), plan, depth as nat, start, end, after.subrange(start,end))) by {
                reveal(model::group_output);
            }
            assert(after.take(end).take(start) =~= before_group.take(start));
            assert(after.take(end).skip(start) =~= after.subrange(start,end));
            model::append_group(start_kept, io.registrations(), plan, depth as nat, after.take(end), start);
        }
    }
    if did_edit && invalid_rebase {
        return Err(io.invalid_frame(frame));
    }
    proof! {
        assert(I::argv(frame).take(index as int) =~= I::argv(frame));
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
