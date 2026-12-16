//! Depth-first traversal of response groups, file lists and decoded child frames.

#[cfg(verus_keep_ghost)]
use super::{
    chronology::{self as order, ArgEnd},
    model::{self, Address, Trace, Words},
    observations::{self as obs, History, Reply, Shape},
    render,
};
use super::{
    issue::{Cause, Contextual, GrammarError, contextual},
    option::{Group, Kind},
    paths,
};
use crate::staged::{OpenFile, Owners};
#[cfg(verus_keep_ghost)]
use crate::{
    native_commit::{Observations, current_slots, restored_slots, retains},
    native_directory::descriptors,
};
use core::ops::ControlFlow;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug)]
pub enum Failure<E> {
    Error(E),
    Stopped,
}

pub(super) type Halt<C, L, I, W> = Failure<Cause<C, L, I, W>>;

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.0 == 15, r.1 == 67_108_864,))]
pub(super) const fn default_limits() -> (u8, usize) {
    (15, 64 * 1024 * 1024)
}

pub(super) enum Rejection<'a, F> {
    Depth(&'a [u8]),
    InvalidPath,
    InvalidSpan(&'a F),
    InvalidFrame(&'a F),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match flow {
        ControlFlow::Break(()) => Ok(ControlFlow::Break(())),
        ControlFlow::Continue(()) => Ok(ControlFlow::Continue(None)),
    },
))]
pub(super) fn observe_word<E, W>(flow: ControlFlow<()>) -> Result<ControlFlow<(), Option<W>>, E> {
    Ok(match flow {
        ControlFlow::Break(()) => ControlFlow::Break(()),
        ControlFlow::Continue(()) => ControlFlow::Continue(None),
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match change {
        Ok(word) => Ok(ControlFlow::Continue(word)),
        Err(cause) => Err(cause),
    },
))]
pub(super) fn proposed<E, W>(
    change: Result<Option<W>, E>,
) -> Result<ControlFlow<(), Option<W>>, E> {
    Ok(ControlFlow::Continue(change?))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match reason {
        Rejection::Depth(path) => r.0 matches Some(bytes) && bytes@ == path@ && r.1 == GrammarError::Depth,
        Rejection::InvalidPath => r == (None,GrammarError::InvalidPath),
        Rejection::InvalidSpan(frame) => match source {
            Some(path) => r.0 matches Some(bytes) && bytes@ == path@ && r.1 == GrammarError::InvalidSpan,
            None => r == (None,GrammarError::InvalidSpan),
        },
        Rejection::InvalidFrame(frame) => match source {
            Some(path) => r.0 matches Some(bytes) && bytes@ == path@ && r.1 == GrammarError::InvalidRebase,
            None => r == (None,GrammarError::InvalidRebase),
        },
    },
))]
pub(super) fn rejection<E, F>(reason: Rejection<'_, F>, source: Option<&[u8]>) -> Contextual<E> {
    match reason {
        Rejection::Depth(path) => contextual(Some(path), GrammarError::Depth),
        Rejection::InvalidPath => (None, GrammarError::InvalidPath),
        Rejection::InvalidSpan(_) => contextual(source, GrammarError::InvalidSpan),
        Rejection::InvalidFrame(_) => contextual(source, GrammarError::InvalidRebase),
    }
}

verus! {
    // A replacement transfers the entire proposal. Every other reply
    // leaves it in this invocation's scope for immediate destruction.
    pub(super) open spec fn commit<T,R,E,O,I,W>(
        prior:Seq<T>, offered:Seq<T>, kept:Seq<T>, unused:Seq<T>,
        decision:Result<ControlFlow<(),Option<R>>,E>, r:Result<Option<R>,Halt<E,O,I,W>>,
    ) -> bool {
        &&& r == match decision {
            Ok(ControlFlow::Continue(word)) => Ok(word),
            Ok(ControlFlow::Break(())) => Err(Failure::Stopped),
            Err(e) => Err(Failure::Error(Cause::Callback(e))),
        }
        &&& if r matches Ok(Some(_)) { kept == prior + offered && unused.len()==0 }
            else { kept == prior && unused == offered }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures commit(old(retained).0@,old(staged).0@,final(retained).0@,final(staged).0@,decision,r),
))]
pub(super) fn apply<T, R, E, O, I, W>(
    retained: &mut Owners<T>,
    staged: &mut Owners<T>,
    decision: Result<ControlFlow<(), Option<R>>, E>,
) -> Result<Option<R>, Halt<E, O, I, W>> {
    match decision {
        Err(error) => Err(Failure::Error(Cause::Callback(error))),
        Ok(ControlFlow::Continue(replacement)) => {
            if replacement.is_some() {
                retained.0.append(&mut staged.0);
            }
            Ok(replacement)
        }
        Ok(ControlFlow::Break(())) => Err(Failure::Stopped),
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

verus! {
    // Only a completed change yields a prepared command. A callback stop
    // and an unchanged traversal share one public report.
    pub(super) open spec fn rewrite_report<T,E>(outcome:Result<ControlFlow<(),Option<T>>,E>, report:Result<Option<T>,E>) -> bool {
        match report {
            Ok(Some(value)) => outcome == Ok(ControlFlow::Continue(Some(value))),
            Ok(None) => (outcome matches Ok(ControlFlow::Break(_))) || outcome == Ok(ControlFlow::Continue(None)),
            Err(error) => outcome == Err(error),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures rewrite_report(result,r),))]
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

    #[verifier::reject_recursive_types(E)]
    pub(super) struct Progress<E,F,K:Observations,O> {
        pub history: History,
        pub root_words: Words,
        pub bytes_left: usize,
        pub owners: Seq<Arc<F>>,
        pub storage: K,
        // A certified prefix identifies its initial actor, limit and callback.
        pub input_origin: Option<O>,
        pub pending: bool,
        pub fault: Option<E>,
        pub fault_at: spec_fn(History,Words,E) -> bool,
    }

    impl<E,F:OpenFile,K:Observations,O> Progress<E,F,K,O> {
        pub(super) open spec fn ready(self) -> bool {
            self.fault is None && !self.pending
        }
        pub(super) open spec fn reports<T>(self,result:Result<T,E>) -> bool {
            match result {
                Ok(_) => self.fault is None,
                Err(e) => self.fault == Some(e) && (self.fault_at)(self.history,self.root_words,e),
            }
        }
        pub(super) open spec fn visits(self) -> Trace { obs::effects(self.history) }
        pub(super) open spec fn registrations(self) -> model::Registrations { obs::registrations(self.history) }
        pub(super) open spec fn holds_stages(self) -> bool {
            &&& model::backed(self.registrations(),self.owners)
            &&& registered(self.registrations(),descriptors(current_slots(&self.storage)))
        }
    }

    // Only internally staged files have registrations. An editor can
    // contribute additional owners under its own descriptor contract.
    pub(super) open spec fn registered(regs:model::Registrations, table:crate::inheritance::DescriptorTable) -> bool {
        forall|reg:model::Registration| #[trigger] regs.contains(reg) ==> {
            let image = reg.image;
            &&& image.slot >= 3 && table.contains_key(image.slot)
            &&& table[image.slot] == (crate::inheritance::Descriptor { description:image.description, close_on_exec:true })
        }
    }

    // Each reply ends at one point in the same history. The first failure is
    // meaningful together with that history and carries no second copy of it.
    pub(super) open spec fn observed<T,E,F:OpenFile,K:Observations,O>(before: Progress<E,F,K,O>, after: Progress<E,F,K,O>, events: Trace, reply: Result<T,E>) -> bool {
        &&& after.root_words == before.root_words
        &&& after.visits() == before.visits() + events
        &&& before.holds_stages() ==> after.holds_stages()
        &&& retains(&before.storage,&after.storage)
        &&& before.input_origin is Some ==> after.input_origin == before.input_origin
        &&& after.reports(reply)
    }

    pub(super) open spec fn local<T,E,F:OpenFile,K:Observations,O>(gnu:bool, before: Progress<E,F,K,O>, after: Progress<E,F,K,O>, events: Trace, reply: Result<T,E>) -> bool {
        &&& observed(before, after, events, reply) && !after.pending
        &&& gnu ==> after.storage == before.storage
        &&& after.bytes_left == before.bytes_left
        &&& after.registrations() == before.registrations()
        &&& after.owners == before.owners
    }

    // next_in may inspect every word remaining in this occurrence, even on
    // rejection. Earlier replacements cannot change the request.
    pub(super) open spec fn group_input(log:History,root:Words,at:Address,index:int,tail:Words,path:Option<Seq<u8>>) -> bool {
        &&& path == obs::origin(log,at)
        &&& obs::source(log,root,at) matches Some(args) && 0 <= index < args.len() && tail == args.skip(index)
    }

    pub(super) open spec fn group_reply<W,E>(address:Address,index:int,result:Result<(usize,Group<'_,W>),E>) -> Reply {
        Reply::Group(address,index,match result {
            Ok((next,group)) => Some((next as int,group.prefix@,match group.kind {
                Kind::Word(_) => Shape::Word,
                Kind::Files { paths, separator, .. } => Shape::Fields(paths@,separator),
            })),
            Err(_) => None,
        })
    }

    // Validation concerns the final spelling, including an inline prefix.
    pub(super) open spec fn replacement(log:History) -> Option<(Option<Seq<u8>>,Seq<u8>)> {
        match (log[log.len()-2],log.last()) {
            (Reply::Group(at,i,Some((_,prefix,obs::Shape::Word))),Reply::Word(place,index,call))
                if log.len() >= 2 && at == place && i == index && call.replacement is Some =>
                Some((obs::origin(log,at),prefix+call.replacement->Some_0)),
            _ => None,
        }
    }

    pub(super) open spec fn invalid_stage_path(log:History) -> bool {
        log.len() >= 2 && (log.last() matches Reply::Encode(at,i,start,path,None) &&
            (log[log.len()-2] matches Reply::Stage(r) && r.address==at.push((i,start)) && r.image.path==path))
    }

    // A refused optional rebase matters only at the end of a changed frame.
    pub(super) open spec fn group_end(log:History,at:Address) -> bool {
        &&& log.len()>0 && log.last().key().0 == at
        &&& log.last() is Word || (log.last() matches Reply::Field(_,_,_,Ok(None)))
    }

    #[verifier::opaque]
    pub(super) open spec fn invalid_frame(log:History,root:Words,at:Address) -> bool {
        let source = obs::source(log,root,at);
        &&& group_end(log,at)
        &&& source is Some
        &&& exists|scope:(order::Frame,nat,bool,bool)| #[trigger] refused_rebase(log,at,source->Some_0,scope)
    }

    pub(super) open spec fn refused_rebase(log:History,at:Address,words:Words,scope:(order::Frame,nat,bool,bool)) -> bool {
        let (tree,depth,cwd,replaying) = scope;
        let trace = order::frame_trace(tree);
        let start = log.len() as int - trace.len() as int;
        let outcome = render::frame(tree,words);
        &&& 0 <= start <= log.len()
        &&& obs::grows(log.take(start),log,obs::group_suffix(at,0))
        &&& trace == log.skip(start)
        &&& order::frame_valid(tree,at,words.len(),depth,cwd,replaying,0,ArgEnd::At(words.len() as int))
        &&& outcome.lawful && outcome.next == words.len()
        &&& outcome.changed && outcome.missed
    }

    proof fn invalid_frame_observed(log:History,prior:History,root:Words,at:Address,words:Words,
        tree:order::Frame,depth:nat,cwd:bool,replaying:bool,
    )
        requires group_end(log,at), obs::source(log,root,at) == Some(words),
            order::frame_valid(tree,at,words.len(),depth,cwd,replaying,0,ArgEnd::At(words.len() as int)),
            order::frame_trace(tree) == log.skip(prior.len() as int), obs::grows(prior,log,obs::group_suffix(at,0)),
            render::frame(tree,words).lawful, render::frame(tree,words).next == words.len(),
            render::frame(tree,words).changed, render::frame(tree,words).missed,
        ensures invalid_frame(log,root,at),
    {
        reveal(invalid_frame);
        assert(log.take(prior.len() as int) =~= prior);
        assert(refused_rebase(log,at,words,(tree,depth,cwd,replaying)));
        let source = obs::source(log,root,at);
        assert(source is Some && source->Some_0 == words);
        assert(exists|scope:(order::Frame,nat,bool,bool)| #[trigger] refused_rebase(log,at,source->Some_0,scope));
        assert(invalid_frame(log,root,at));
    }

    pub(super) open spec fn invalid_span(log:History,source:Option<Seq<u8>>) -> bool {
        log.len()>0 && (log.last() matches Reply::Field(at,id,cursor,Ok(Some(field))) &&
            obs::origin(log,at)==source &&
            (paths::operand(log,at,id) matches Some((input,_)) && !field.valid(cursor,input.len())))
    }

    pub(super) open spec fn word_reply<E>(address:Address,index:int,word:Words,result:Result<Option<Vec<u8>>,E>) -> Reply {
        Reply::Word(address,index,model::Observation {
            word, replacement: match result { Ok(Some(word)) => Some(word@), _ => None },
        })
    }

    pub(super) open spec fn keeps_owners<E,F:OpenFile,K:Observations,O>(before: Progress<E,F,K,O>, after: Progress<E,F,K,O>) -> bool {
        &&& prefix(before.owners,after.owners)
        &&& retains(&before.storage,&after.storage)
        &&& before.input_origin is Some && after.input_origin == before.input_origin && !after.pending
        &&& before.holds_stages() ==> after.holds_stages()
        &&& model::backed(before.registrations(),before.owners) ==> model::backed(after.registrations(),after.owners)
    }
}

proof_trait! {
    trait Traversal<F> {
        spec {
            spec fn history(&self) -> History;
            spec fn chosen(&self,frame:&F,index:usize,word:Self::Word<'_>) -> bool;
            #[verifier::prophetic]
            spec fn delivered(&self, word: Self::Word<'_>, after: &Self, r: Result<Option<Vec<u8>>, Self::Error>) -> bool;
            spec fn staged(&self, child:&F, after:&Self, r:Result<Vec<u8>,Self::Error>) -> bool;
            type Native: Observations;
            type Origin;
            #[verifier::prophetic]
            spec fn progress(&self) -> Progress<Self::Error,Self::File,Self::Native,Self::Origin>;
            spec fn file_relative() -> bool;
            spec fn gnu() -> bool;
            spec fn source_path(frame: &F) -> Option<Seq<u8>>;
            spec fn observe(word: &Self::Word<'_>) -> Words;
            spec fn argv(frame: &F) -> Words;
            spec fn address(frame: &F) -> Address;
            spec fn input(frame: &F) -> Option<super::load::Input>;
            spec fn base_path(frame: &F) -> Option<Seq<u8>>;
            spec fn replay_mode(frame: &F) -> bool;
            spec fn encoding() -> spec_fn(Words,Seq<u8>) -> bool;
            spec fn ordinary(word: Seq<u8>) -> bool;
        }
        type Error;
        type File: OpenFile;
        type Word<'a>;
        fn len(&self, frame: &F) -> (len: usize) { ensures len == Self::argv(frame).len(), }
        fn group<'a>(&mut self, frame: &'a F, index: usize) -> (r: Result<(usize, Group<'a, Self::Word<'a>>), Self::Error>) {
            requires old(self).progress().ready(), index < Self::argv(frame).len(),
                group_input(old(self).progress().history,old(self).progress().root_words,Self::address(frame),
                    index as int,Self::argv(frame).skip(index as int),Self::source_path(frame)),
            ensures final(self).history() == final(self).progress().history,
                local(Self::gnu(), old(self).progress(), final(self).progress(), Seq::empty(), r),
                final(self).progress().history == old(self).progress().history.push(group_reply(Self::address(frame),index as int,r)),
                r matches Ok((next, group)) ==> index < next <= Self::argv(frame).len() && next == index + group.words,
                r matches Ok((_,Group { kind:Kind::Word(word), .. })) ==> final(self).chosen(frame,index,word),
                Self::gnu() ==> match r {
                    Ok((_,Group { prefix, kind:Kind::Word(word), .. })) =>
                        prefix@.len() == 0 && !obs::gnu_include(Self::argv(frame)[index as int])
                            && Self::observe(&word) == seq![Self::argv(frame)[index as int]],
                    Ok((_,Group { kind:Kind::Files { paths, separator }, .. })) =>
                        obs::gnu_include(Self::argv(frame)[index as int]) && paths@ == Self::argv(frame)[index as int].skip(1)
                            && separator is None && paths.len() > 0,
                    Err(_) => true,
                },
        }
        fn apply(&mut self, frame: &F, index: usize, word: Self::Word<'_>) -> (r: Result<Option<Vec<u8>>, Self::Error>) {
            requires old(self).progress().ready(), old(self).progress().input_origin is Some,
                old(self).chosen(frame,index,word),
                Self::gnu() ==> (obs::original(old(self).progress().history,old(self).progress().root_words,Self::address(frame),index as int)
                    matches Some(raw) && !obs::gnu_include(raw) && Self::observe(&word) == seq![raw]),
            ensures {
                let reply = word_reply(Self::address(frame),index as int,Self::observe(&word),r);
                &&& final(self).history() == final(self).progress().history
                &&& observed(old(self).progress(), final(self).progress(), seq![reply.effect()->Some_0], r)
                &&& final(self).progress().history == old(self).progress().history.push(reply)
                &&& final(self).progress().bytes_left == old(self).progress().bytes_left
                &&& final(self).progress().registrations() == old(self).progress().registrations()
                &&& prefix(old(self).progress().owners,final(self).progress().owners)
                &&& old(self).delivered(word,final(self),r)
                &&& final(self).progress().pending == (r matches Ok(Some(_)))
            },
        }
        fn validate(&mut self, frame: &F, word: &[u8]) -> (r: Result<(), Self::Error>) {
            requires old(self).progress().fault is None, old(self).progress().input_origin is Some,
                old(self).progress().pending, replacement(old(self).progress().history) == Some((Self::source_path(frame),word@)),
            ensures local(Self::gnu(), old(self).progress(), final(self).progress(), Seq::empty(), r),
                final(self).progress().history == old(self).progress().history,
                r is Ok ==> !word@.contains(0) && Self::ordinary(word@),
        }
        fn replace(&self, frame: &mut F, index: usize, word: Vec<u8>) -> (r:()) {
            requires self.progress().ready(), index < Self::argv(old(frame)).len(),
            ensures Self::argv(final(frame)) == Self::argv(old(frame)).update(index as int, word@),
                Self::address(final(frame)) == Self::address(old(frame)),
                Self::replay_mode(final(frame)) == Self::replay_mode(old(frame)),
                Self::source_path(final(frame)) == Self::source_path(old(frame)),
                Self::base_path(final(frame)) == Self::base_path(old(frame)),
                Self::input(final(frame)) == Self::input(old(frame)),
        }
        fn base(frame: &F) -> (r: Option<&[u8]>) {
            requires Self::file_relative() ==> (Self::source_path(frame) matches Some(path) ==> super::load::absolute_path(path)),
            ensures Self::base_path(frame) == match r { Some(base) => Some(base@), None => None },
                Self::base_path(frame) == paths::directory(Self::file_relative(),Self::source_path(frame)),
                !Self::file_relative() ==> r is None,
                Self::gnu() ==> !Self::file_relative(),
        }
        fn replaying(&self, frame: &F) -> (r: bool) { ensures r == Self::replay_mode(frame), }
        fn load(&mut self, parent: &F, group: usize, start: usize, path: &[u8]) -> (r: Result<F, Self::Error>) {
            requires old(self).progress().ready(),
                paths::request(old(self).progress().history,Self::file_relative()) ==
                    Some((Self::address(parent).push((group as int,start as int)),path@)),
            ensures final(self).history() == final(self).progress().history, !final(self).progress().pending, observed(old(self).progress(), final(self).progress(), seq![model::Event::Read(Self::address(parent).push((group as int,start as int)),path@)], r),
                Self::gnu() ==> restored_slots(&old(self).progress().storage,&final(self).progress().storage),
                final(self).progress().history == old(self).progress().history.push(Reply::Read(
                    Self::address(parent).push((group as int,start as int)),path@,
                    match r { Ok(child) => Self::input(&child), Err(_) => None })),
                final(self).progress().bytes_left <= old(self).progress().bytes_left, final(self).progress().registrations() == old(self).progress().registrations(),
                final(self).progress().owners == old(self).progress().owners,
                r matches Ok(child) ==> Self::address(&child) == Self::address(parent).push((group as int,start as int))
                    && Self::replay_mode(&child) == Self::replay_mode(parent)
                    && (Self::input(&child) matches Some(input) && Self::source_path(&child) == Some(input.source)
                        && super::load::child_input(input, Self::file_relative(), path@, input.source,
                            Self::argv(&child), old(self).progress().bytes_left, final(self).progress().bytes_left)),
        }
        fn stage(&mut self, child: F, depth: u8, #[cfg(verus_keep_ghost)] entered: Ghost<(int, order::Frame)>) -> (r: Result<Vec<u8>, Self::Error>) {
            requires
                old(self).progress().ready() && Self::source_path(&child) is Some,
                obs::keys(old(self).progress().history).no_duplicates(),
                {
                    let log = old(self).progress().history;
                    let (start, traversed) = entered@;
                    let input = log[start - 1]->Read_2->Some_0;
                    &&& 0 < start <= log.len()
                    &&& order::frame_trace(traversed) == log.skip(start)
                    &&& obs::grows(log.take(start), log, obs::group_suffix(Self::address(&child),0))
                    &&& changed_child(log[start - 1], traversed, Self::address(&child),
                        Self::source_path(&child)->Some_0, Self::argv(&child))
                    &&& order::frame_valid(traversed, Self::address(&child), input.prepared.len(), depth as nat,
                        !Self::file_relative(), Self::replay_mode(&child), 0, ArgEnd::At(input.prepared.len() as int))
                },
            ensures final(self).history() == final(self).progress().history,
                !final(self).progress().pending, observed(old(self).progress(), final(self).progress(), Seq::empty(), r),
                old(self).staged(&child,final(self),r),
                final(self).progress().history == old(self).progress().history.push(match r {
                    Ok(path) => Reply::Stage(obs::owned_stage(Self::address(&child),depth as nat,
                        path@,Self::argv(&child),final(self).progress().owners.last())),
                    Err(_) => Reply::FailedStage(Self::address(&child)),
                }),
                final(self).progress().bytes_left == old(self).progress().bytes_left,
                match r {
                    Ok(path) => {
                        let owner = final(self).progress().owners.last();
                        &&& final(self).progress().owners == old(self).progress().owners.push(owner)
                        &&& owner.slot() >= 3 && crate::staged::names_slot(path@, owner.slot())
                        &&& (Self::encoding())(Self::argv(&child), owner.bytes())
                    },
                    Err(_) => final(self).progress().owners == old(self).progress().owners,
                },
        }
        fn next_file(&mut self, frame: &F, group:usize, input:&[u8], separator:Option<u8>, cursor:usize) -> (r: Result<Option<super::bounds::IncludeField>,Self::Error>) {
            requires old(self).progress().ready(), cursor <= input.len(),
                Self::source_path(frame) == obs::origin(old(self).progress().history,Self::address(frame)),
                obs::source(old(self).progress().history,old(self).progress().root_words,Self::address(frame)) is Some,
                paths::operand(old(self).progress().history,Self::address(frame),group as int) == Some((input@,separator)),
                Self::gnu() ==> (obs::original(old(self).progress().history,old(self).progress().root_words,Self::address(frame),group as int)
                    matches Some(raw) && obs::gnu_include(raw) && raw.skip(1) == input@ && separator is None),
            ensures final(self).history() == final(self).progress().history,
                local(Self::gnu(), old(self).progress(), final(self).progress(), seq![model::Event::NextField(Self::address(frame),group as int,cursor as int)], r),
                Self::gnu() ==> (r matches Ok(Some(field)) ==> field.valid(cursor as int,input@.len())),
                final(self).progress().history == old(self).progress().history.push(Reply::Field(
                    Self::address(frame),group as int,cursor as int,match r { Ok(f) => Ok(f), Err(_) => Err(()) })),
        }
        fn encode_file(&mut self, frame:&F, group:usize, start:usize, path:Vec<u8>, separator:Option<u8>) -> (r:Option<Vec<u8>>) {
            requires old(self).progress().ready(),
                paths::operand(old(self).progress().history,Self::address(frame),group as int) matches Some((_,sep)) && sep==separator,
                Self::gnu() ==> separator is None && path.len() > 0,
            ensures final(self).history() == final(self).progress().history,
                local::<(),_,_,_,_>(Self::gnu(), old(self).progress(), final(self).progress(), Seq::empty(), Ok(())),
                Self::gnu() ==> r == Some(path),
                final(self).progress().history == old(self).progress().history.push(Reply::Encode(
                    Self::address(frame),group as int,start as int,path@,match r { Some(b) => Some(b@), None => None })),
        }
        fn reject(&mut self, reason: Rejection<'_, F>) -> (e: Self::Error) {
            requires old(self).progress().ready(), old(self).progress().input_origin is Some,
                reason matches Rejection::InvalidSpan(frame) ==> invalid_span(old(self).progress().history,Self::source_path(frame)),
                reason is InvalidPath ==> invalid_stage_path(old(self).progress().history),
                reason matches Rejection::InvalidFrame(frame) ==>
                    Self::source_path(frame)==obs::origin(old(self).progress().history,Self::address(frame)) &&
                    invalid_frame(old(self).progress().history,old(self).progress().root_words,Self::address(frame)),
                reason matches Rejection::Depth(path) ==> (paths::request(old(self).progress().history,Self::file_relative())
                    matches Some((_,name)) && name == path@),
                Self::gnu() ==> (reason matches Rejection::Depth(path) &&
                    obs::pending_include(old(self).progress().history,old(self).progress().root_words,path@)),
            ensures local::<(),_,_,_,_>(Self::gnu(), old(self).progress(), final(self).progress(), Seq::empty(), Err(e)),
                final(self).progress().history == old(self).progress().history,
        }
    }
}

verus! {
    // The fixed initial state and each recorded primitive reply determine the
    // observed prefix. The budget and registrations remain monotone even if the
    // last observation returns an error.
    pub(super) open spec fn traversal_result<T,E,F:OpenFile,K:Observations,O>(before: Progress<E,F,K,O>, after: Progress<E,F,K,O>, result: Result<T,E>) -> bool {
        &&& after.root_words == before.root_words
        &&& after.bytes_left <= before.bytes_left
        &&& before.registrations().subset_of(after.registrations())
        &&& keeps_owners(before,after)
        &&& after.reports(result)
        &&& prefix(before.visits(), after.visits())
    }

}

proof_trait! {
    trait Session<F, E>: Traversal<F, Error = Failure<E>> {
        spec {
            spec fn certified(&self) -> bool;
            type End;
            spec fn finished(&self, keep:bool, end:Self::End) -> bool;
        }

        fn discard(self, #[cfg(verus_keep_ghost)] end:&mut Ghost<Self::End>) -> (r: ()) {
            ensures self.certified(), self.finished(false,final(end)@),
        }

        fn into_argv(frame: F) -> (args: Vec<Vec<u8>>) {
            ensures crate::quoting::word_bytes(args@) == Self::argv(&frame),
        }

        fn into_files(self, #[cfg(verus_keep_ghost)] end:&mut Ghost<Self::End>) -> (files: Owners<Arc<Self::File>>) {
            ensures files.0@ == self.progress().owners, self.certified(), self.finished(true,final(end)@),
        }
    }
}

type SessionResult<T, K, E> = Result<ControlFlow<(), Option<(T, K)>>, E>;
pub(super) type ReplayResult<F, E> = SessionResult<Vec<Vec<u8>>, Owners<Arc<F>>, E>;

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn returned<I: Session<F,E>,F,E>(root: &F, depth:nat, before: I, after: I,
        tree: order::Frame, output: ReplayResult<I::File,E>) -> bool {
        let progress = after.progress();
        let argv = render::frame(tree,I::argv(root));
        &&& after.certified()
        &&& order::frame_trace(tree) == progress.history.skip(before.progress().history.len() as int)
        &&& order::frame_valid(tree,I::address(root),I::argv(root).len(),
            depth,!I::file_relative(),I::replay_mode(root),0,if progress.fault is None { ArgEnd::At(I::argv(root).len() as int) } else { ArgEnd::Cut })
        &&& obs::keys(progress.history).no_duplicates()
        &&& obs::grows(before.progress().history,progress.history,obs::group_suffix(I::address(root),0))
        &&& traversal_result(before.progress(),progress,match progress.fault { None => Ok(()), Some(e) => Err(e) })
        &&& (progress.fault is None ==> obs::admissible(progress.history,before.progress().history.len() as int,|word:Seq<u8>| I::ordinary(word)))
        &&& (progress.fault is None ==> argv.lawful && argv.next == I::argv(root).len()
            && (argv.changed == obs::edited(progress.history.skip(before.progress().history.len() as int))))
        &&& match progress.fault {
            Some(Failure::Error(e)) => output == Err(e),
            Some(Failure::Stopped) => output == Ok(ControlFlow::Break(())),
            None if argv.changed => output matches Ok(ControlFlow::Continue(Some((args,files))))
                && crate::quoting::word_bytes(args@) == argv.words && !argv.missed
                && files.0@ == progress.owners && model::backed(progress.registrations(),files.0@),
            None => output == Ok(ControlFlow::Continue(None)),
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn concluded<I:Session<F,E>,F,E>(root:&F,depth:nat,before:I,
        actual:(I,I::End,order::Frame), output:ReplayResult<I::File,E>) -> bool {
        returned(root,depth,before,actual.0,actual.2,output)
            && actual.0.finished(output matches Ok(ControlFlow::Continue(Some(_))),actual.1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(output =>
    requires io.progress().ready(), io.progress().input_origin is Some,
        model::backed(io.progress().registrations(),io.progress().owners),
        obs::keys(io.progress().history).no_duplicates(),
        obs::fresh(io.progress().history,obs::group_suffix(I::address(&frame),0)),
        I::file_relative() ==> (I::source_path(&frame) matches Some(path) ==> super::load::absolute_path(path)),
        obs::source(io.progress().history,io.progress().root_words,I::address(&frame)) == Some(I::argv(&frame)),
        I::source_path(&frame) == obs::origin(io.progress().history,I::address(&frame)),
    ensures concluded(&frame,depth as nat,io,final(actual)@,output),
))]
pub(super) fn session<F, E, I: Session<F, E>>(
    mut io: I,
    mut frame: F,
    depth: u8,
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<(I, I::End, order::Frame)>,
) -> ReplayResult<I::File, E> {
    proof_decl! { let ghost initial = io; let ghost root = frame; }
    #[cfg(verus_keep_ghost)]
    let mut tree = verus_exec_expr!(Ghost(order::empty_frame()));
    let traversed = walk(
        &mut io,
        &mut frame,
        depth,
        #[cfg(verus_keep_ghost)]
        &mut tree,
    );
    proof_decl! { let ghost after = io; }
    #[cfg(verus_keep_ghost)]
    let mut end = verus_exec_expr!(Ghost(actual@.1));
    let output = match traversed {
        Ok(true) => {
            let args = I::into_argv(frame);
            let files = io.into_files(
                #[cfg(verus_keep_ghost)]
                &mut end,
            );
            let output = Ok(ControlFlow::Continue(Some((args, files))));
            proof! { *actual = Ghost((after,end@,tree@)); assert(concluded(&root,depth as nat,initial,actual@,output)); }
            return output;
        }
        Ok(false) => Ok(ControlFlow::Continue(None)),
        Err(Failure::Stopped) => Ok(ControlFlow::Break(())),
        Err(Failure::Error(error)) => Err(error),
    };
    io.discard(
        #[cfg(verus_keep_ghost)]
        &mut end,
    );
    proof! { *actual = Ghost((after,end@,tree@)); assert(concluded(&root,depth as nat,initial,actual@,output)); }
    output
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).progress().ready(), old(io).progress().input_origin is Some,
        obs::keys(old(io).progress().history).no_duplicates(),
        I::file_relative() ==> (I::source_path(old(frame)) matches Some(path) ==> super::load::absolute_path(path)),
        obs::fresh(old(io).progress().history,obs::group_suffix(I::address(old(frame)),0)),
        obs::source(old(io).progress().history,old(io).progress().root_words,I::address(old(frame))) == Some(I::argv(old(frame))),
        I::source_path(old(frame)) == obs::origin(old(io).progress().history,I::address(old(frame))),
    ensures {
        let at = I::address(old(frame));
        &&& traversal_result(old(io).progress(), final(io).progress(), r)
        &&& order::frame_trace(final(tree)@) == final(io).progress().history.skip(old(io).progress().history.len() as int)
        &&& order::frame_valid(final(tree)@,at,I::argv(old(frame)).len(),
            depth as nat,!I::file_relative(),I::replay_mode(old(frame)),0,if r is Ok { ArgEnd::At(I::argv(old(frame)).len() as int) } else { ArgEnd::Cut })
        &&& I::address(final(frame)) == at && I::input(final(frame)) == I::input(old(frame))
        &&& I::source_path(final(frame)) == I::source_path(old(frame))
        &&& I::replay_mode(final(frame)) == I::replay_mode(old(frame))
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history,final(io).progress().history,obs::group_suffix(at,0))
        &&& r matches Ok(edited) ==> {
            let observed = render::frame(final(tree)@,I::argv(old(frame)));
            obs::admissible(final(io).progress().history,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
                && observed.lawful && observed.next == I::argv(old(frame)).len()
                && I::argv(final(frame)) == observed.words && edited == observed.changed && (!edited || !observed.missed)
                && (edited == obs::edited(final(io).progress().history.skip(old(io).progress().history.len() as int)))
        }
    },
    decreases depth, 2int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
pub(super) fn walk<F, I: Traversal<F>>(
    io: &mut I,
    frame: &mut F,
    depth: u8,
    #[cfg(verus_keep_ghost)] tree: &mut Ghost<order::Frame>,
) -> Result<bool, I::Error> {
    proof_decl! {
        let ghost at = I::address(frame);
        let ghost child_input = I::input(frame);
        let ghost region = obs::group_suffix(at,0);
        let ghost original = I::argv(frame);
        let ghost base = io.progress().history.len() as int;
    }
    let len = io.len(frame);
    let mut index = 0;
    let mut did_edit = false;
    let mut invalid_rebase = false;
    proof! {
        reveal(order::frame_trace);
        reveal(order::frame_valid);
        reveal(render::frame);
        *tree = Ghost(order::empty_frame());
        assert(io.progress().history.skip(base) =~= Seq::<Reply>::empty());
        assert(order::frame_trace(tree@) == io.progress().history.skip(base));
        assert(order::frame_valid(tree@,at,len as nat,depth as nat,!I::file_relative(),I::replay_mode(frame),0,ArgEnd::At(0)));
        assert(render::frame(tree@,original) == render::Arguments::initial(original));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant old(io).progress().registrations().subset_of(io.progress().registrations()),
            keeps_owners(old(io).progress(),io.progress()),
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            I::address(frame) == at, at == I::address(old(frame)), I::argv(frame).len() == len, len == original.len(),
            I::input(frame) == child_input, child_input == I::input(old(frame)), index <= len,
            I::source_path(frame) == I::source_path(old(frame)),
            I::replay_mode(frame) == I::replay_mode(old(frame)),
            index>0 ==> group_end(io.progress().history,at),
            did_edit ==> index > 0,
            I::gnu() ==> !invalid_rebase,
            did_edit == obs::edited(io.progress().history.skip(base)),
            obs::keys(io.progress().history).no_duplicates(),
            I::file_relative() ==> (I::source_path(frame) matches Some(path) ==> super::load::absolute_path(path)),
            region == obs::group_suffix(at,0), base == old(io).progress().history.len(),
            order::frame_trace(tree@) == io.progress().history.skip(base),
            order::frame_valid(tree@,at,len as nat,depth as nat,!I::file_relative(),I::replay_mode(frame),0,ArgEnd::At(index as int)),
            tree@.cut is None,
            obs::grows(old(io).progress().history,io.progress().history,region),
            obs::fresh(io.progress().history,obs::group_suffix(at,index as int)),
            render::frame(tree@,original).lawful,
            render::frame(tree@,original).next == index,
            render::frame(tree@,original).changed == did_edit,
            render::frame(tree@,original).words == I::argv(frame),
            render::frame(tree@,original).missed == invalid_rebase,
            original == I::argv(old(frame)),
            io.progress().root_words == old(io).progress().root_words,
            obs::source(io.progress().history,io.progress().root_words,at) == Some(original),
            I::source_path(frame) == obs::origin(io.progress().history,at),
            obs::admissible(io.progress().history,base,|word:Seq<u8>| I::ordinary(word)),
            prefix(old(io).progress().visits(), io.progress().visits()),
        decreases len-index,
    ))]
    while index < len {
        proof_decl! {
            let ghost start = index as int;
            let ghost prior = io.progress().history;
            let ghost untouched = obs::group_suffix(at,start);
            let ghost group_key = (at,obs::Site::Group(start));
            let ghost word_key = (at,obs::Site::Word(start));
            let ghost fields = obs::field_suffix(at,start,0);
            let ghost root_words = io.progress().root_words;
            let ghost was_edited = did_edit;
        }
        proof! {
            render::frame_tail(tree@,original,start);
            assert(I::argv(frame).skip(start)[0] == original.skip(start)[0]);
            assert(I::argv(frame)[start] == original[start]);
        }
        let (next, replacement) = {
            let grouped = io.group(frame, index);
            proof_decl! {
                let ghost begun = io.progress().history;
                let ghost entry = io.history().last();
                let ghost beginning = |k:obs::Key| k == group_key;
            }
            proof! {
                obs::fresh_subset(prior,untouched,beginning);
                obs::recorded(prior,begun,group_key,beginning);
                assert(begun.skip(prior.len() as int) =~= seq![begun.last()]);
                obs::preserve_source(prior,begun,root_words,at);
                obs::widen(prior,begun,beginning,region);
                obs::combine(old(io).progress().history,prior,begun,region);
                obs::fresh_subset(prior,untouched,fields);
                obs::preserve_fresh(prior,begun,beginning,fields);
                obs::fresh_subset(prior,untouched,|k:obs::Key| k == word_key);
                obs::preserve_fresh(prior,begun,beginning,|k:obs::Key| k == word_key);
                if grouped is Err {
                    order::step_suffix(prior,prior,begun,base);
                    let item = order::Group::Rejected(entry);
                    order::frame_append(tree@,item,at,len as nat,depth as nat,!I::file_relative(),I::replay_mode(frame),0,start,false);
                    *tree = Ghost(order::frame_record(tree@,item,false));
                }
            }
            let (next, Group { prefix, kind, .. }) = grouped?;
            proof_decl! { let ghost selected_group = begun.last(); let ghost later = obs::group_suffix(at,next as int); }
            proof! {
                obs::edited_reply(selected_group);
                assert(!obs::edited(seq![selected_group]));
                assert(obs::original(begun,io.progress().root_words,at,start) == Some(original[start]));
                obs::join_admissible(prior,begun,base,|word:Seq<u8>| I::ordinary(word));
                obs::fresh_subset(prior,untouched,later);
                obs::preserve_fresh(prior,begun,beginning,later);
            }
            let replacement = match kind {
                Kind::Word(word) => {
                    proof_decl! {
                        let ghost before = io.progress();
                        let ghost selected = *io;
                        let ghost prior_tree = tree@;
                        let ghost observed = I::observe(&word);
                    }
                    proof! {
                        assert(I::gnu() ==> !obs::gnu_include(original[start]) && observed == seq![original[start]]);
                    }
                    let decision = io.apply(frame, index, word);
                    proof_decl! { let ghost item = order::Group::Word(entry,Some(io.history().last())); }
                    proof! {
                        // The typed value may carry more information than its byte projection.
                        assert(grouped matches Ok((_,Group { kind:Kind::Word(value), .. })) &&
                            selected.delivered(value,io,decision));
                        let progress = io.progress().history;
                        assert(progress.last() == word_reply(at,start,observed,decision));
                        let word = |k:obs::Key| k == word_key;
                        obs::recorded(begun,progress,word_key,word);
                        obs::preserve_source(begun,progress,root_words,at);
                        obs::widen(begun,progress,word,untouched);
                        obs::widen(prior,begun,beginning,untouched);
                        obs::combine(prior,begun,progress,untouched);
                        let body = progress.skip(begun.len() as int);
                        assert(body =~= seq![progress.last()]);
                        obs::edited_reply(progress.last());
                        assert(obs::edited(body) == (decision matches Ok(Some(_))));
                        order::frame_append(prior_tree,item,at,len as nat,depth as nat,!I::file_relative(),I::replay_mode(frame),0,start,false);
                        *tree = Ghost(order::frame_record(prior_tree,item,false));
                        order::step_suffix(prior,begun,progress,base);
                        obs::edited_join(seq![selected_group],body);
                        obs::edited_join(prior.skip(base),seq![selected_group]+body);

                        obs::widen(begun,progress,word,region);
                        obs::combine(old(io).progress().history,begun,progress,region);
                        obs::preserve_fresh(begun,progress,word,later);
                        if model::backed(before.registrations(),before.owners) {
                            model::keep_owners(before.registrations(),before.owners,io.progress().owners);
                        }
                    }
                    let replacement = match decision? {
                        Some(value) => {
                            let word = prefixed(prefix, value);
                            io.validate(frame, &word)?;
                            Some((word, true))
                        }
                        None => None,
                    };
                    proof! {
                        order::frame_append(prior_tree,item,at,len as nat,depth as nat,!I::file_relative(),I::replay_mode(frame),0,start,true);
                        render::append_group_edit(prior_tree,original,item);
                        *tree = Ghost(order::frame_record(prior_tree,item,true));
                        obs::join_admissible(begun,io.progress().history,base,|word:Seq<u8>| I::ordinary(word));
                        assert(obs::edited(io.progress().history.skip(base)) == (was_edited || replacement is Some));
                    }
                    replacement
                }
                Kind::Files { paths, separator } => {
                    proof! {
                        obs::lookup_observed(begun,begun.len()-1);
                        assert(I::gnu() ==> obs::gnu_include(original[start]) && paths@ == original[start].skip(1) && separator is None);
                        assert(entry == Reply::Group(at,start,Some((next as int,prefix@,Shape::Fields(paths@,separator)))));
                    }
                    #[cfg(verus_keep_ghost)]
                    let mut fields_tree = verus_exec_expr!(Ghost(order::empty_fields()));
                    let selection = paths::walk(
                        io,
                        frame,
                        index,
                        paths,
                        separator,
                        depth,
                        #[cfg(verus_keep_ghost)]
                        &mut fields_tree,
                    );
                    proof! {
                        let progress = io.progress().history;
                        obs::widen(begun,progress,fields,region);
                        obs::widen(begun,progress,fields,untouched);
                        obs::widen(prior,begun,beginning,untouched);
                        obs::combine(prior,begun,progress,untouched);
                        let body = progress.skip(begun.len() as int);
                        let item = order::Group::Paths(entry,fields_tree@);
                        let complete = selection is Ok;
                        assert(0 <= start < next <= len);
                        assert(order::group_entry(item) == entry);
                        assert(order::fields_valid(fields_tree@,at,depth as nat,!I::file_relative(),I::replay_mode(frame),
                            start,paths@,0,if complete { order::ListEnd::Done } else { order::ListEnd::Cut }));
                        if complete {
                            order::fields_done(fields_tree@,at,depth as nat,!I::file_relative(),I::replay_mode(frame),start,paths@,0);
                        }
                        order::valid_path_group(entry,fields_tree@,at,len as nat,depth as nat,!I::file_relative(),
                            I::replay_mode(frame),start,complete,begun,progress);
                        order::frame_append(tree@,item,at,len as nat,depth as nat,!I::file_relative(),I::replay_mode(frame),0,start,complete);
                        if complete { render::append_group_edit(tree@,original,item); }
                        *tree = Ghost(order::frame_record(tree@,item,complete));
                        order::step_suffix(prior,begun,progress,base);
                        obs::edited_join(seq![selected_group],body);
                        obs::edited_join(prior.skip(base),seq![selected_group]+body);
                        obs::combine(old(io).progress().history,begun,progress,region);
                        obs::preserve_fresh(begun,progress,fields,later);
                        assert(old(io).progress().registrations().subset_of(io.progress().registrations()));
                    }
                    let (selection, missed_here) = selection?;
                    proof! {
                        obs::join_admissible(begun,io.progress().history,base,|word:Seq<u8>| I::ordinary(word));
                        assert(obs::edited(io.progress().history.skip(base)) == (was_edited || selection is Stage));
                    }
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
        proof! {
            obs::preserve_source(prior,io.progress().history,root_words,at);
            assert(obs::edited(io.progress().history.skip(base)) == (was_edited || replacement matches Some((_,true))));
        }
        index = next;
        if let Some((word, edited)) = replacement {
            io.replace(frame, index - 1, word);
            did_edit |= edited;
        }
    }
    if did_edit && invalid_rebase {
        proof! {
            invalid_frame_observed(io.progress().history,old(io).progress().history,io.progress().root_words,
                at,original,tree@,depth as nat,!I::file_relative(),I::replay_mode(frame));
            order::frame_complete(tree@,at,len as nat,depth as nat,!I::file_relative(),I::replay_mode(frame),0,index as int);
        }
        return Err(io.reject(Rejection::InvalidFrame(frame)));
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

verus! {
    // Entry follows the successful read of this occurrence. Only its complete
    // changed replay may supply the words for a staging attempt.
    #[verifier::opaque]
    pub(super) open spec fn changed_child(read: Reply, traversed: order::Frame, at: Address, source: Seq<u8>, words: Words) -> bool {
        read matches Reply::Read(address, _, Some(loaded)) && address == at && loaded.source == source && {
            let edited = render::frame(traversed, loaded.prepared);
            &&& obs::edited(order::frame_trace(traversed))
            &&& edited.lawful && edited.next == loaded.prepared.len() && traversed.cut is None
            &&& edited.changed && !edited.missed && edited.words == words
        }
    }
}
