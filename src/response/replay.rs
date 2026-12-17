//! Depth-first traversal of response groups, file lists and decoded child frames.

#[cfg(verus_keep_ghost)]
use super::model::gnu_expansion as gnu_visit;
#[cfg(verus_keep_ghost)]
use super::{
    chronology::{self as order, FrameEnd},
    model::{self, Address, Words},
    observations::{self as obs, History, Reply, Shape},
    render,
};
use super::{
    issue::{Cause, Contextual, GrammarError, contextual},
    option::{Group, Kind},
    paths,
};
use crate::staged::{self, OpenFile, Owners, Storage};
#[cfg(verus_keep_ghost)]
use crate::{
    native_commit::{Observations, current_slots, restored_slots, retains},
    native_directory::descriptors,
};
use core::ops::ControlFlow;
use std::borrow::Cow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug)]
pub enum Failure<E> {
    Error(E),
    Stopped,
}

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

/// The decision for one effective argument.
pub enum Edit {
    /// Keep the argument and continue.
    Keep,
    /// Use the replacement and continue.
    Replace(Vec<u8>),
    /// Stop traversal and discard the pending edits.
    Stop,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match flow {
        ControlFlow::Break(()) => Ok(Edit::Stop),
        ControlFlow::Continue(()) => Ok(Edit::Keep),
    },
))]
pub(super) fn observe_word<E>(flow: ControlFlow<()>) -> Result<Edit, E> {
    Ok(match flow {
        ControlFlow::Break(()) => Edit::Stop,
        ControlFlow::Continue(()) => Edit::Keep,
    })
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
    pub(super) open spec fn project_proposal<E,O,I,W>(
        decision:Result<Edit,E>,
    ) -> Result<Option<Vec<u8>>,Failure<Cause<E,O,I,W>>> {
        match decision {
            Ok(Edit::Replace(word)) => Ok(Some(word)),
            Ok(Edit::Keep) => Ok(None),
            Ok(Edit::Stop) => Err(Failure::Stopped),
            Err(e) => Err(Failure::Error(Cause::Callback(e))),
        }
    }

    // A replacement transfers the entire proposal. Every other reply
    // leaves it in this invocation's scope for immediate destruction.
    pub(super) open spec fn commit<T,E>(prior:Seq<T>,offered:Seq<T>,kept:Seq<T>,decision:Result<Edit,E>) -> bool {
        kept == if decision matches Ok(Edit::Replace(_)) { prior + offered } else { prior }
    }

    #[verifier::prophetic]
    pub(super) open spec fn proposed<T,W,E>(
        edit:impl FnOnce(W,&mut Owners<T>) -> Result<Edit,E>, word:W, offered:Seq<T>, decision:Result<Edit,E>,
    ) -> bool {
        exists|scope:&mut Owners<T>| scope.0@.len()==0 && final(scope).0@==offered
            && #[trigger] edit.ensures((word,scope),decision)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|scope:&mut Owners<T>| scope.0@.len()==0 ==> #[trigger] edit.requires((word,scope)),
    ensures proposed(edit,word,r.0.0@,r.1),
))]
pub(super) fn propose<T, W, E>(
    edit: impl FnOnce(W, &mut Owners<T>) -> Result<Edit, E>,
    word: W,
) -> (Owners<T>, Result<Edit, E>) {
    let mut scope = Owners(Vec::new());
    proof_decl! { let ghost callback = edit; }
    let reply = crate::invoke::two(edit, (word, &mut scope));
    proof! { assert(proposed(callback,word,scope.0@,reply)); }
    (scope, reply)
}

pub(super) trait WordFamily {
    type Word<'a>;
}

type EditResult<E> = Result<Edit, E>;

#[derive(Clone, Copy)]
pub(super) enum Route {
    Visit,
    Rewrite,
}

verus! {
    impl Route {
        pub(super) open spec fn rewrites(self) -> bool { self is Rewrite }
    }
}

proof_trait! {
    trait Editor<T,E,S:WordFamily>: Sized {
        spec {
            spec fn route() -> Route;
            #[verifier::prophetic]
            spec fn ready(&self,word:S::Word<'_>) -> bool;
            #[verifier::prophetic]
            spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool;
        }
        fn mode(&self) -> (r:Route) { ensures r == Self::route(), }
        fn invoke(&mut self,word:S::Word<'_>) -> (r:(Owners<T>,EditResult<E>)) {
            requires old(self).ready(word),
            ensures old(self).called(final(self),word,r.0.0@,r.1),
                !Self::route().rewrites() ==> r.0.0@.len()==0 && (r.1 == Ok(Edit::Keep) || r.1 == Ok(Edit::Stop)),
        }
    }
}

pub(super) struct Rewrite<F>(pub(super) F);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, E, S: WordFamily, F: FnMut(S::Word<'_>, &mut Owners<T>) -> EditResult<E>> Editor<T, E, S>
    for Rewrite<F>
{
    #[cfg(verus_keep_ghost)]
    verus_trait_impl! {
        open spec fn route() -> Route { Route::Rewrite }
        #[verifier::prophetic]
        open spec fn ready(&self,word:S::Word<'_>) -> bool {
            forall|call:&mut F,scope:&mut Owners<T>|
                *call == self.0 && scope.0@.len()==0 ==> #[trigger] call.requires((word,scope))
        }

        #[verifier::prophetic]
        open spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool {
            exists|call:&mut F| *call == self.0 && *final(call) == next.0
                && #[trigger] proposed(call,word,offered,r)
        }
    }

    fn mode(&self) -> Route {
        Route::Rewrite
    }

    fn invoke(&mut self, word: S::Word<'_>) -> (Owners<T>, EditResult<E>) {
        propose(&mut self.0, word)
    }
}

pub(super) struct Visit<V>(pub(super) V);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, E, S: WordFamily, V: FnMut(S::Word<'_>) -> ControlFlow<()>> Editor<T, E, S> for Visit<V> {
    #[cfg(verus_keep_ghost)]
    verus_trait_impl! {
        open spec fn route() -> Route { Route::Visit }
        #[verifier::prophetic]
        open spec fn ready(&self,word:S::Word<'_>) -> bool {
            forall|call:&mut V| *call == self.0 ==> #[trigger] call.requires((word,))
        }
        #[verifier::prophetic]
        open spec fn called(&self,next:&Self,word:S::Word<'_>,offered:Seq<T>,r:EditResult<E>) -> bool {
            offered.len()==0 && exists|call:&mut V, d:ControlFlow<()>|
                *call == self.0 && *final(call) == next.0 && #[trigger] call.ensures((word,),d) &&
                r == match d {
                    ControlFlow::Break(()) => Ok(Edit::Stop),
                    ControlFlow::Continue(()) => Ok(Edit::Keep),
                }
        }
    }

    fn mode(&self) -> Route {
        Route::Visit
    }

    fn invoke(&mut self, word: S::Word<'_>) -> (Owners<T>, EditResult<E>) {
        (
            Owners(Vec::new()),
            observe_word(crate::invoke::one(&mut self.0, word)),
        )
    }
}

type EditOutcome<C, E, I> = Result<Option<Vec<u8>>, Failure<Cause<C, E, I, E>>>;

verus! {
    pub(super) open spec fn declined<T,C>(offered:Seq<T>,decision:Result<Edit,C>) -> Seq<T> {
        if decision matches Ok(Edit::Replace(_)) { Seq::empty() } else { offered }
    }

    #[verifier::prophetic]
    pub(super) open spec fn checked<I>(word:Seq<u8>, source:Option<&[u8]>,
        validate:impl FnOnce(&[u8])->Result<(),I>, result:Result<(),Contextual<I>>,
    ) -> bool {
        let at = |path:Option<Vec<u8>>| match (path,source) {
            (Some(bytes),Some(name)) => bytes@ == name@,
            (None,None) => true,
            _ => false,
        };
        if word.contains(0) {
            result matches Err((path,GrammarError::Nul)) && at(path)
        } else {
            match result {
                Ok(()) => exists|candidate:&[u8]|
                    candidate@ == word && #[trigger] validate.ensures((candidate,),Ok(())),
                Err((path,GrammarError::Replacement(error))) => at(path) && (exists|candidate:&[u8]|
                    candidate@ == word && #[trigger] validate.ensures((candidate,),Err(error))),
                _ => false,
            }
        }
    }
}

// Transfer or retire the callback's proposal before checking the full word.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires staged::occupied(offered.0@,old(storage).table()),
        staged::owner_slots(offered.0@).no_duplicates(),
        forall|word:&[u8]| (decision matches Ok(Edit::Replace(value))
            && word@ == prefix@+value@ && !word@.contains(0)) ==> #[trigger] validate.requires((word,)),
    ensures commit(old(files).0@,offered.0@,final(files).0@,decision),
        staged::released::<N,D>(declined(offered.0@,decision),old(storage),final(storage)),
        decision matches Ok(Edit::Replace(_)) ==> *old(storage)==*final(storage),
        match decision {
            Ok(Edit::Replace(value)) => {
                let spelling = prefix@+value@;
                match r {
                    Ok(Some(word)) => word@ == spelling && checked(spelling,source,validate,Ok(())),
                    Err(Failure::Error(Cause::Grammar(error))) => checked(spelling,source,validate,Err(error)),
                    _ => false,
                }
            },
            _ => r == project_proposal(decision),
        },
))]
pub(super) fn apply_edit<N, D: Storage<N>, C, I>(
    storage: &mut D,
    files: &mut Owners<D::File>,
    mut offered: Owners<D::File>,
    decision: Result<Edit, C>,
    prefix: &[u8],
    source: Option<&[u8]>,
    validate: impl FnOnce(&[u8]) -> Result<(), I>,
) -> EditOutcome<C, D::Error, I> {
    proof_decl! { let ghost before = offered.0@; let ghost validator = validate; }
    if matches!(decision, Ok(Edit::Replace(_))) {
        files.0.append(&mut offered.0);
    }
    proof! {
        if offered.0@.len()==0 { assert(offered.0@ =~= Seq::<D::File>::empty()); }
        assert(offered.0@ == declined(before,decision));
    }
    staged::retire::<N, D>(storage, offered);
    match decision {
        Ok(Edit::Replace(value)) => {
            let word = prefixed(prefix, value);
            let candidate = word.as_slice();
            let answer = if !super::bounds::nul_free(candidate) {
                Err(contextual(source, GrammarError::Nul))
            } else {
                let reply = validate(candidate);
                proof! { if let Ok(unit) = &reply { assert(*unit == ()); } }
                match reply {
                    Ok(()) => Ok(()),
                    Err(error) => Err(contextual(source, GrammarError::Replacement(error))),
                }
            };
            proof! {
                if !word@.contains(0) {
                    match &answer {
                        Ok(()) => assert(validator.ensures((candidate,),Ok(()))),
                        Err((_,GrammarError::Replacement(e))) => assert(validator.ensures((candidate,),Err(*e))),
                        _ => assert(false),
                    }
                }
                assert(checked(word@,source,validator,answer));
            }
            match answer {
                Ok(()) => Ok(Some(word)),
                Err(error) => Err(Failure::Error(Cause::Grammar(error))),
            }
        }
        Ok(Edit::Keep) => Ok(None),
        Ok(Edit::Stop) => Err(Failure::Stopped),
        Err(error) => Err(Failure::Error(Cause::Callback(error))),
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

pub(super) type Args<'a> = Cow<'a, [Vec<u8>]>;

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == args@,))]
pub(super) fn args_slice<'a, 'b>(args: &'b Args<'a>) -> &'b [Vec<u8>] {
    match args {
        Cow::Borrowed(words) => words,
        Cow::Owned(words) => words.as_slice(),
    }
}

// These contracts cover the std operations' value and mutable-borrow views.
#[inline]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@.map_values(|w:Vec<u8>| w@) == args@.map_values(|w:Vec<u8>| w@),
))]
pub(super) fn args_owned(args: Cow<'_, [Vec<u8>]>) -> Vec<Vec<u8>> {
    args.into_owned()
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@.map_values(|w:Vec<u8>| w@) == old(args)@.map_values(|w:Vec<u8>| w@),
        r@.len() == old(args)@.len(),
        final(r)@ == final(args)@,
))]
fn args_mut<'a, 'b>(args: &'b mut Cow<'a, [Vec<u8>]>) -> &'b mut Vec<Vec<u8>> {
    args.to_mut()
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires index < old(words)@.len(),
    ensures crate::quoting::word_bytes(final(words)@) ==
        crate::quoting::word_bytes(old(words)@).update(index as int, word@),
))]
pub(super) fn replace_word(words: &mut Args<'_>, index: usize, word: Vec<u8>) {
    let owned = args_mut(words);
    proof_decl! { let ghost before = owned@; }
    owned.as_mut_slice()[index] = word;
    proof! {
        assert(owned@ == before.update(index as int,word));
        assert(crate::quoting::word_bytes(owned@) =~= crate::quoting::word_bytes(before).update(index as int,word@));
    }
}

verus! {
    pub(super) open spec fn prefix<T>(a: Seq<T>, b: Seq<T>) -> bool {
        a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == (#[trigger] b[i])
    }

    #[verifier::reject_recursive_types(E)]
    pub(super) struct Progress<E,F,K:Observations,O> {
        pub history: History,
        pub root_words: Words,
        pub bytes_left: usize,
        pub owners: Seq<F>,
        pub storage: K,
        // A certified prefix identifies its initial actor, limit and callback.
        pub input_origin: Option<O>,
        pub fault: Option<E>,
        pub fault_at: spec_fn(History,Words,E) -> bool,
    }

    impl<E,F:OpenFile,K:Observations,O> Progress<E,F,K,O> {
        pub(super) open spec fn ready(self) -> bool {
            self.fault is None
        }
        pub(super) open spec fn reports<T>(self,result:Result<T,E>) -> bool {
            match result {
                Ok(_) => self.fault is None,
                Err(e) => self.fault == Some(e) && (self.fault_at)(self.history,self.root_words,e),
            }
        }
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
    pub(super) open spec fn observed<T,E,F:OpenFile,K:Observations,O>(before: Progress<E,F,K,O>, after: Progress<E,F,K,O>, reply: Result<T,E>) -> bool {
        &&& after.root_words == before.root_words
        &&& before.holds_stages() ==> after.holds_stages()
        &&& retains(&before.storage,&after.storage)
        &&& before.input_origin is Some ==> after.input_origin == before.input_origin
        &&& after.reports(reply)
    }

    pub(super) open spec fn local<T,E,F:OpenFile,K:Observations,O>(gnu:bool, before: Progress<E,F,K,O>, after: Progress<E,F,K,O>, reply: Result<T,E>) -> bool {
        &&& observed(before, after, reply)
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
        log.len() >= 2 && (log.last() matches Reply::Encode(at,i,cursor,path,None) &&
            obs::lookup(log,(at,obs::Site::Field(i,cursor))) matches Some(Reply::Field(_,_,_,Ok(Some(field)))) &&
            render::staged_at(log.drop_last(),at.push((i,field.span.start as int)),path))
    }

    // A refused optional rebase matters only at the end of a changed frame.
    pub(super) open spec fn group_end(log:History,at:Address) -> bool {
        &&& log.len()>0 && log.last().key().0 == at
        &&& log.last() is Word || (log.last() matches Reply::Field(_,_,_,Ok(None)))
    }

    pub(super) open spec fn missed_frame(log:History,at:Address,words:Words) -> bool {
        exists|scope:(int,nat,bool,bool), revised:Words|
            #[trigger] order::ledger_closed(log,scope.0,at,words,scope.1,scope.2,scope.3,revised)
            && obs::edited(log.skip(scope.0)) && render::missed(log,at,scope.0)
    }

    #[verifier::opaque]
    pub(super) open spec fn invalid_frame(log:History,root:Words,at:Address) -> bool {
        group_end(log,at) && match obs::source(log,root,at) {
            Some(words) => missed_frame(log,at,words),
            None => false,
        }
    }

    proof fn missed_completed_frame(log:History,root:Words,at:Address,words:Words,revised:Words,scope:(int,nat,bool,bool))
        requires group_end(log,at), obs::source(log,root,at) == Some(words),
            order::ledger_closed(log,scope.0,at,words,scope.1,scope.2,scope.3,revised),
            obs::edited(log.skip(scope.0)), render::missed(log,at,scope.0),
        ensures invalid_frame(log,root,at),
    {
        reveal(invalid_frame);
        assert(missed_frame(log,at,words));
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
        &&& before.input_origin is Some && after.input_origin == before.input_origin
        &&& before.holds_stages() ==> after.holds_stages()
        &&& model::backed(before.registrations(),before.owners) ==> model::backed(after.registrations(),after.owners)
    }
}

proof_trait! {
    trait Traversal<F> {
        spec {
            spec fn history(&self) -> History;
            spec fn chosen(&self,frame:&F,index:usize,word:Self::Word<'_>) -> bool;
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
                local(Self::gnu(), old(self).progress(), final(self).progress(), r),
                final(self).progress().history == old(self).progress().history.push(group_reply(Self::address(frame),index as int,r)),
                Self::gnu() ==> obs::gnu_reply(final(self).progress().history,final(self).progress().root_words,final(self).progress().history.last()),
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
        fn edit(&mut self, frame: &F, index: usize, word: Self::Word<'_>, before_word: &[u8]) -> (r: Result<Option<Vec<u8>>, Self::Error>) {
            requires old(self).progress().ready(), old(self).progress().input_origin is Some,
                old(self).chosen(frame,index,word),
                old(self).history().last() matches Reply::Group(at,i,Some((_,p,Shape::Word)))
                    && at == Self::address(frame) && i == index && p == before_word@,
                Self::source_path(frame) == obs::origin(old(self).history(),Self::address(frame)),
                obs::source(old(self).history(),old(self).progress().root_words,Self::address(frame)) is Some,
                Self::gnu() ==> (obs::original(old(self).progress().history,old(self).progress().root_words,Self::address(frame),index as int)
                    matches Some(raw) && !obs::gnu_include(raw) && Self::observe(&word) == seq![raw]),
            ensures {
                let reply = final(self).history().last();
                let replacement = reply->Word_2.replacement;
                &&& final(self).history() == final(self).progress().history
                &&& observed(old(self).progress(), final(self).progress(), r)
                &&& final(self).progress().history == old(self).progress().history.push(reply)
                &&& reply matches Reply::Word(at,i,call) && at == Self::address(frame)
                    && i == index && call.word == Self::observe(&word)
                &&& final(self).progress().bytes_left == old(self).progress().bytes_left
                &&& final(self).progress().registrations() == old(self).progress().registrations()
                &&& prefix(old(self).progress().owners,final(self).progress().owners)
                &&& match r {
                    Ok(Some(accepted)) => replacement matches Some(raw)
                        && accepted@ == before_word@ + raw && !accepted@.contains(0) && Self::ordinary(accepted@),
                    Ok(None) => replacement is None,
                    Err(_) => true,
                }
            },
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
            ensures final(self).history() == final(self).progress().history, observed(old(self).progress(), final(self).progress(), r),
                Self::gnu() ==> restored_slots(&old(self).progress().storage,&final(self).progress().storage),
                final(self).progress().history == old(self).progress().history.push(Reply::Read(
                    Self::address(parent).push((group as int,start as int)),path@,
                    match r { Ok(child) => Self::input(&child), Err(_) => None })),
                final(self).progress().bytes_left <= old(self).progress().bytes_left, final(self).progress().registrations() == old(self).progress().registrations(),
                final(self).progress().owners == old(self).progress().owners,
                Self::gnu() ==> obs::gnu_reply(final(self).progress().history,final(self).progress().root_words,final(self).progress().history.last()),
                r matches Ok(child) ==> Self::address(&child) == Self::address(parent).push((group as int,start as int))
                    && Self::replay_mode(&child) == Self::replay_mode(parent)
                    && (Self::input(&child) matches Some(input) && Self::source_path(&child) == Some(input.source)
                        && super::load::child_input(input, Self::file_relative(), path@, input.source,
                            Self::argv(&child), old(self).progress().bytes_left, final(self).progress().bytes_left)),
        }
        fn stage(&mut self, child: F, depth: u8, #[cfg(verus_keep_ghost)] entered: Ghost<int>) -> (r: Result<Vec<u8>, Self::Error>) {
            requires
                old(self).progress().ready() && Self::source_path(&child) is Some,
                obs::keys(old(self).progress().history).no_duplicates(),
                staged_arguments(old(self).progress().history,entered@,Self::address(&child),
                    Self::source_path(&child)->Some_0,Self::argv(&child),depth as nat,!Self::file_relative(),Self::replay_mode(&child)),
            ensures final(self).history() == final(self).progress().history,
                observed(old(self).progress(), final(self).progress(), r),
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
                local(Self::gnu(), old(self).progress(), final(self).progress(), r),
                Self::gnu() ==> obs::gnu_reply(final(self).progress().history,final(self).progress().root_words,final(self).progress().history.last()),
                Self::gnu() ==> (r matches Ok(Some(field)) ==> field.valid(cursor as int,input@.len())),
                final(self).progress().history == old(self).progress().history.push(Reply::Field(
                    Self::address(frame),group as int,cursor as int,match r { Ok(f) => Ok(f), Err(_) => Err(()) })),
        }
        fn encode_file(&mut self, frame:&F, group:usize, #[cfg(verus_keep_ghost)] cursor:Ghost<int>, path:Vec<u8>, separator:Option<u8>) -> (r:Option<Vec<u8>>) {
            requires old(self).progress().ready(),
                paths::operand(old(self).progress().history,Self::address(frame),group as int) matches Some((_,sep)) && sep==separator,
                Self::gnu() ==> separator is None && path.len() > 0,
            ensures final(self).history() == final(self).progress().history,
                local::<(),_,_,_,_>(Self::gnu(), old(self).progress(), final(self).progress(), Ok(())),
                Self::gnu() ==> r == Some(path),
                final(self).progress().history == old(self).progress().history.push(Reply::Encode(
                    Self::address(frame),group as int,cursor@,path@,match r { Some(b) => Some(b@), None => None })),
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
            ensures local::<(),_,_,_,_>(Self::gnu(), old(self).progress(), final(self).progress(), Err(e)),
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
            requires self.progress().input_origin is Some,
            ensures self.certified(), self.finished(false,final(end)@),
        }

        fn into_argv(frame: F) -> (args: Vec<Vec<u8>>) {
            ensures crate::quoting::word_bytes(args@) == Self::argv(&frame),
        }

        fn into_files(self, #[cfg(verus_keep_ghost)] end:&mut Ghost<Self::End>) -> (files: Owners<Self::File>) {
            ensures files.0@ == self.progress().owners, self.certified(), self.finished(true,final(end)@),
        }
    }
}

verus! {
    pub(super) open spec fn occurrence<F,I:Traversal<F>>(frame:&F,depth:nat) -> order::Occurrence {
        order::Occurrence { at:I::address(frame),source:I::source_path(frame),depth,
            relative:I::file_relative(),replay:I::replay_mode(frame) }
    }

    pub(super) open spec fn gnu_rewrite<F,I:Traversal<F>>() -> bool {
        &&& I::gnu() && !I::file_relative()
        &&& forall|word:Seq<u8>| #[trigger] I::ordinary(word) ==> !obs::gnu_include(word)
        &&& I::encoding() == |words:Words,bytes:Seq<u8>| crate::quoting::gnu_represents(bytes,words)
    }
}

type SessionResult<T, K, E> = Result<ControlFlow<(), Option<(T, K)>>, E>;
pub(super) type ReplayResult<F, E> = SessionResult<Vec<Vec<u8>>, Owners<F>, E>;

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn returned<I: Session<F,E>,F,E>(root: &F, depth:nat, before: I, after: I,
        output: ReplayResult<I::File,E>) -> bool {
        let progress = after.progress();
        let here=occurrence::<F,I>(root,depth);
        let first=before.progress().history;
        let edited=obs::edited(progress.history.skip(first.len() as int));
        &&& after.certified()
        &&& I::gnu() ==> gnu_visit::visit_fold(progress.history.skip(before.progress().history.len() as int),
            I::address(root),I::argv(root),progress.fault is None)
        &&& gnu_rewrite::<F,I>() && I::replay_mode(root) && progress.fault is None ==> {
            let words=match output {
                Ok(ControlFlow::Continue(Some((args,_)))) => crate::quoting::word_bytes(args@),
                _ => I::argv(root),
            };
            gnu_visit::rewrite_fold(progress.history.skip(before.progress().history.len() as int),I::address(root),words,depth)
        }
        &&& {
            let original = I::argv(root);
            let log = progress.history.skip(first.len() as int);
            if progress.fault is Some { order::walk_prefix(first,log,here,original,FrameEnd::Cut) }
            else if let Ok(ControlFlow::Continue(Some((args,_)))) = output {
                order::walk_prefix(first,log,here,original,FrameEnd::At(original.len() as int,crate::quoting::word_bytes(args@)))
            } else {
                exists|words:Words| #[trigger] order::walk_prefix(first,log,here,original,FrameEnd::At(original.len() as int,words))
            }
        }
        &&& obs::keys(progress.history).no_duplicates()
        &&& obs::grows(before.progress().history,progress.history,obs::group_suffix(I::address(root),0))
        &&& traversal_result(before.progress(),progress,match progress.fault { None => Ok(()), Some(e) => Err(e) })
        &&& (progress.fault is None ==> obs::admissible(progress.history,before.progress().history.len() as int,|word:Seq<u8>| I::ordinary(word)))
        &&& match progress.fault {
            Some(Failure::Error(e)) => output == Err(e),
            Some(Failure::Stopped) => output == Ok(ControlFlow::Break(())),
            None if edited => output matches Ok(ControlFlow::Continue(Some((args,files))))
                && !render::missed(progress.history,here.at,first.len() as int)
                && files.0@ == progress.owners && model::backed(progress.registrations(),files.0@),
            None => output == Ok(ControlFlow::Continue(None)),
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn concluded<I:Session<F,E>,F,E>(root:&F,depth:nat,before:I,
        actual:(I,I::End), output:ReplayResult<I::File,E>) -> bool {
        returned(root,depth,before,actual.0,output)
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
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<(I, I::End)>,
) -> ReplayResult<I::File, E> {
    proof_decl! { let ghost initial = io; let ghost root = frame; }
    let traversed = walk(&mut io, &mut frame, depth);
    proof_decl! { let ghost after = io; let ghost revised = I::argv(&frame); }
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
            proof! { *actual = Ghost((after,end@)); assert(concluded(&root,depth as nat,initial,actual@,output)); }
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
    proof! {
        if traversed is Ok {
            let here = occurrence::<F,I>(&root,depth as nat);
            let before = initial.progress().history;
            assert(order::walk_prefix(before,after.progress().history.skip(before.len() as int),here,
                I::argv(&root),FrameEnd::At(I::argv(&root).len() as int,revised)));
        }
        *actual = Ghost((after,end@));
        assert(concluded(&root,depth as nat,initial,actual@,output));
    }
    output
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (word, true),))]
fn changed<W>(word: W) -> (W, bool) {
    (word, true)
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
        &&& I::gnu() ==> gnu_visit::visit_fold(final(io).progress().history.skip(old(io).progress().history.len() as int),
            at,I::argv(old(frame)),r is Ok)
        &&& order::walk_prefix(old(io).progress().history,final(io).progress().history.skip(old(io).progress().history.len() as int),
            occurrence::<F,I>(old(frame),depth as nat),I::argv(old(frame)),
            if r is Ok { FrameEnd::At(I::argv(old(frame)).len() as int,I::argv(final(frame))) } else { FrameEnd::Cut })
        &&& I::address(final(frame)) == at && I::input(final(frame)) == I::input(old(frame))
        &&& I::source_path(final(frame)) == I::source_path(old(frame))
        &&& I::replay_mode(final(frame)) == I::replay_mode(old(frame))
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history,final(io).progress().history,obs::group_suffix(at,0))
        &&& r matches Ok(edited) ==> {
            let log=final(io).progress().history;
            &&& gnu_rewrite::<F,I>() && I::replay_mode(old(frame)) ==> gnu_visit::rewrite_fold(
                final(io).progress().history.skip(old(io).progress().history.len() as int),at,I::argv(final(frame)),depth as nat)
            &&& obs::admissible(log,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
                && (!edited || !render::missed(log,at,old(io).progress().history.len() as int))
                && ((!I::file_relative() && !edited) ==> I::argv(final(frame))==I::argv(old(frame)))
                && (edited == obs::edited(final(io).progress().history.skip(old(io).progress().history.len() as int)))
        }
    },
    decreases depth, 2int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn walk<F, I: Traversal<F>>(
    io: &mut I,
    frame: &mut F,
    depth: u8,
) -> Result<bool, I::Error> {
    proof_decl! {
        let ghost at = I::address(frame);
        let ghost child_input = I::input(frame);
        let ghost region = obs::group_suffix(at,0);
        let ghost original = I::argv(frame);
        let ghost first=io.progress().history;
        let ghost base=first.len() as int;
        let ghost here=occurrence::<F,I>(frame,depth as nat);
    }
    let len = io.len(frame);
    let mut index = 0;
    let mut did_edit = false;
    let mut invalid_rebase = false;
    proof! {
        gnu_visit::start_visit(at,original);
        gnu_visit::empty_frame(at,Some(depth as nat));
        assert(original.take(0) =~= Words::empty());
        assert(io.progress().history.skip(base) =~= Seq::<Reply>::empty());
        assert(order::walk_prefix(first,Seq::<Reply>::empty(),here,original,FrameEnd::At(0,original))) by {
            reveal(order::walk_prefix);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant old(io).progress().registrations().subset_of(io.progress().registrations()),
            keeps_owners(old(io).progress(),io.progress()),
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            I::address(frame) == at, I::argv(frame).len() == len,
            I::input(frame) == child_input, index <= len,
            I::source_path(frame) == I::source_path(old(frame)),
            I::replay_mode(frame) == I::replay_mode(old(frame)),
            index>0 ==> group_end(io.progress().history,at),
            did_edit ==> index > 0,
            I::gnu() ==> !invalid_rebase,
            I::gnu() ==> gnu_visit::visit_fold(io.progress().history.skip(base),at,original.take(index as int),true),
            gnu_rewrite::<F,I>() && I::replay_mode(frame) ==> gnu_visit::rewrite_fold(
                io.progress().history.skip(base),at,I::argv(frame).take(index as int),depth as nat),
            did_edit == obs::edited(io.progress().history.skip(base)),
            obs::keys(io.progress().history).no_duplicates(),
            I::file_relative() ==> (I::source_path(frame) matches Some(path) ==> super::load::absolute_path(path)),
            here == occurrence::<F,I>(frame,depth as nat),
            order::walk_prefix(first,io.progress().history.skip(base),here,original,FrameEnd::At(index as int,I::argv(frame))),
            obs::grows(old(io).progress().history,io.progress().history,region),
            obs::fresh(io.progress().history,obs::group_suffix(at,index as int)),
            I::argv(frame).skip(index as int) == original.skip(index as int),
            !I::file_relative() && !did_edit ==> I::argv(frame)==original,
            render::missed(io.progress().history,at,base) == invalid_rebase,
            io.progress().root_words == old(io).progress().root_words,
            obs::source(io.progress().history,io.progress().root_words,at) == Some(original),
            I::source_path(frame) == obs::origin(io.progress().history,at),
            obs::admissible(io.progress().history,base,|word:Seq<u8>| I::ordinary(word)),
        decreases len-index,
    ))]
    while index < len {
        proof_decl! {
            let ghost start = index as int;
            let ghost before_words = I::argv(frame);
            let ghost prior = io.progress().history;
            let ghost untouched = obs::group_suffix(at,start);
            let ghost group_key = (at,obs::Site::Group(start));
            let ghost word_key = (at,obs::Site::Word(start));
            let ghost fields = obs::field_suffix(at,start,0);
            let ghost root_words = io.progress().root_words;
            let ghost was_edited = did_edit;
        }
        proof! {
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
                render::preserve_missed(prior,begun,at,base,beginning);
                assert(begun.skip(prior.len() as int) =~= seq![begun.last()]);
                obs::preserve_source(prior,begun,root_words,at);
                obs::combine(old(io).progress().history,prior,begun,region,beginning);
                obs::preserve_fresh(prior,begun,beginning,untouched,fields);
                obs::preserve_fresh(prior,begun,beginning,untouched,|k:obs::Key| k == word_key);
                if grouped is Err {
                    order::step_suffix(prior,prior,begun,base);
                    if I::gnu() {
                        gnu_visit::quiet(seq![entry],at,start,original[start]);
                        gnu_visit::extend(prior.skip(base),seq![entry],at,original,start,None,false);
                    }
                    append_group(first,prior,begun,here,original,start,before_words,FrameEnd::Cut);
                }
            }
            let (next, Group { prefix, kind, .. }) = grouped?;
            proof_decl! { let ghost selected_group = begun.last(); let ghost later = obs::group_suffix(at,next as int); }
            proof! {
                obs::edited_reply(selected_group);
                assert(!obs::edited(seq![selected_group]));
                assert(obs::original(begun,io.progress().root_words,at,start) == Some(original[start]));
                assert(I::gnu() ==> next==start+1);
                obs::join_admissible(prior,begun,base,|word:Seq<u8>| I::ordinary(word));
                obs::preserve_fresh(prior,begun,beginning,untouched,later);
            }
            let replacement = match kind {
                Kind::Word(word) => {
                    proof_decl! {
                        let ghost before = io.progress();
                        let ghost observed = I::observe(&word);
                    }
                    proof! {
                        assert(I::gnu() ==> !obs::gnu_include(original[start]) && observed == seq![original[start]]);
                    }
                    let checked = io.edit(frame, index, word, prefix);
                    proof! {
                        let progress = io.progress().history;
                        let word = |k:obs::Key| k == word_key;
                        obs::recorded(begun,progress,word_key,word);
                        obs::preserve_source(begun,progress,root_words,at);
                        let body = progress.skip(begun.len() as int);
                        assert(body =~= seq![progress.last()]);
                        obs::edited_reply(progress.last());
                        order::step_suffix(prior,begun,progress,base);
                        assert(progress.skip(prior.len() as int) =~= seq![entry,progress.last()]);
                        if checked is Err {
                            append_group(first,prior,progress,here,original,start,before_words,FrameEnd::Cut);
                        }
                        if I::gnu() {
                            let part=seq![entry,progress.last()];
                            assert(progress.skip(prior.len() as int) =~= part);
                            gnu_visit::ordinary(entry,progress.last(),at,start,original[start],None,checked is Ok);
                            gnu_visit::extend(prior.skip(base),part,at,original,start,None,checked is Ok);
                        }

                        obs::combine(old(io).progress().history,begun,progress,region,word);
                        obs::preserve_fresh(begun,progress,word,later,later);
                        if model::backed(before.registrations(),before.owners) {
                            model::keep_owners(before.registrations(),before.owners,io.progress().owners);
                        }
                    }
                    let replacement = checked?.map(changed);
                    proof! {
                        let log=io.progress().history;
                        assert(begun.push(log.last()) =~= log);
                        let body=|k:obs::Key| k == word_key;
                        render::preserve_missed(begun,log,at,base,body);
                        assert(render::group_edit(log,log.skip(prior.len() as int))
                            == match &replacement { Some((word,_)) => Some((next-1,word@)), None => None });
                        if gnu_rewrite::<F,I>() && I::replay_mode(frame) {
                            let actual=match &replacement { Some((word,_)) => word@, None => original[start] };
                            let last=log.last();
                            let part=log.skip(prior.len() as int);
                            assert(part =~= seq![entry]+seq![last]);
                            assert(prefix@ =~= Seq::<u8>::empty());
                            assert(actual == last->Word_2.replacement.unwrap_or(last->Word_2.word[0]));
                            assert(!obs::gnu_include(actual));
                            gnu_visit::ordinary(entry,last,at,start,actual,Some(depth as nat),true);
                            assert(obs::grows(prior,log,untouched));
                        }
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
                    let selection = paths::walk(io, frame, index, paths, separator, depth);
                    proof! {
                        let progress = io.progress().history;
                        let complete = selection is Ok;
                        let item=progress.skip(prior.len() as int);
                        assert(item =~= seq![entry]+progress.skip(begun.len() as int));
                        assert(item[0]==entry && item.skip(1)=~=progress.skip(begun.len() as int));
                        if !complete {
                            append_group(first,prior,progress,here,original,start,before_words,FrameEnd::Cut);
                        }
                        order::step_suffix(prior,begun,progress,base);
                        if I::gnu() {
                            let body=progress.skip(begun.len() as int);
                            assert(original[start] =~= seq![b'@']+paths@);
                            gnu_visit::carry(body,entry,true,at,start,original[start],None,complete,complete);
                            assert(progress.skip(prior.len() as int) =~= seq![entry]+body);
                            gnu_visit::extend(prior.skip(base),seq![entry]+body,at,original,start,None,complete);
                        }
                        obs::combine(old(io).progress().history,begun,progress,region,fields);
                        obs::preserve_fresh(begun,progress,fields,later,later);
                        assert(old(io).progress().registrations().subset_of(io.progress().registrations()));
                    }
                    let (selection, missed_here) = selection?;
                    proof! {
                        let log=io.progress().history;
                        render::extend_missed(begun,log,at,base);
                        assert(!I::file_relative() ==> !(selection is Rebase));
                        if gnu_rewrite::<F,I>() && I::replay_mode(frame) {
                            let log=io.progress().history;
                            let body=log.skip(begun.len() as int);
                            let edit=render::ledger_file_edits(log,at,start,paths@);
                            let actual=seq![b'@']+edit.replacement().unwrap_or(paths@);
                            assert(prefix@ =~= seq![b'@']);
                            assert(log.skip(prior.len() as int) =~= seq![entry]+body);
                            gnu_visit::carry(body,entry,true,at,start,actual,Some(depth as nat),true,true);
                            assert(obs::grows(prior,log,untouched));
                        }
                        obs::join_admissible(begun,io.progress().history,base,|word:Seq<u8>| I::ordinary(word));
                        assert(obs::edited(io.progress().history.skip(base)) == (was_edited || selection is Stage));
                    }
                    invalid_rebase |= missed_here;
                    let edited = matches!(selection, paths::PathEdit::Stage(_));
                    let replacement = match selection {
                        paths::PathEdit::Keep => None,
                        paths::PathEdit::Stage(word) | paths::PathEdit::Rebase(word) => {
                            Some((prefixed(prefix, word), edited))
                        }
                    };
                    proof! {
                        let log=io.progress().history;
                        assert(render::group_edit(log,log.skip(prior.len() as int))
                            == match &replacement { Some((word,_)) => Some((next-1,word@)), None => None });
                    }
                    replacement
                }
            };
            (next, replacement)
        };
        proof! {
            obs::preserve_source(prior,io.progress().history,root_words,at);
            assert(obs::edited(io.progress().history.skip(base)) == (was_edited || replacement matches Some((_,true))));
        }
        proof_decl! {
            let ghost actual=match &replacement {
                Some((word,_)) => before_words.update((next-1) as int,word@),
                None => before_words,
            };
        }
        proof! {
            append_group(first,prior,io.progress().history,here,original,start,before_words,FrameEnd::At(next as int,actual));
            assert forall|i:int| next <= i < len implies #[trigger] actual[i]==original[i] by {
                assert(before_words[i]==before_words.skip(start)[i-start]);
                assert(original[i]==original.skip(start)[i-start]);
            }
            assert(actual.skip(next as int) =~= original.skip(next as int));
            if gnu_rewrite::<F,I>() && I::replay_mode(frame) {
                let log=io.progress().history;
                let left=prior.skip(base);
                let part=log.skip(prior.len() as int);
                assert(next==start+1);
                assert(actual.take(start) =~= before_words.take(start));
                assert forall|j:int| 0<=j<left.len() implies !untouched(#[trigger] left[j].key()) by {
                    assert(prior[base+j]==left[j]);
                }
                assert forall|j:int| 0<=j<part.len() implies untouched(#[trigger] part[j].key()) by {
                    assert(log[prior.len()+j]==part[j]);
                }
                assert(log.skip(base) =~= left+part);
                gnu_visit::extend(left,part,at,actual,start,Some(depth as nat),true);
            }
        }
        index = next;
        if let Some((word, edited)) = replacement {
            io.replace(frame, index - 1, word);
            did_edit |= edited;
        }
    }
    if did_edit && invalid_rebase {
        proof! {
            let log=io.progress().history;
            assert(log.take(base) =~= old(io).progress().history);
            let scope=(base,depth as nat,!I::file_relative(),I::replay_mode(frame));
            assert(order::ledger_closed(log,scope.0,at,original,scope.1,scope.2,scope.3,I::argv(frame))) by {
                reveal(order::ledger_closed);
            }
            assert(group_end(log,at));
            missed_completed_frame(log,io.progress().root_words,at,original,I::argv(frame),scope);
            order::closed_then_cut(first,log.skip(base),here,original,index as int,I::argv(frame));
        }
        return Err(io.reject(Rejection::InvalidFrame(frame)));
    }
    proof! {
        assert(original.take(len as int) =~= original);
        assert(I::argv(frame).take(len as int) =~= I::argv(frame));
    }
    Ok(did_edit)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == prefix@ + value@,))]
pub(super) fn prefixed(prefix: &[u8], value: Vec<u8>) -> Vec<u8> {
    if prefix.is_empty() {
        return value;
    }
    let mut word = Vec::new();
    word.extend_from_slice(prefix);
    word.extend_from_slice(&value);
    word
}

verus! {
    #[verifier::opaque]
    pub(super) open spec fn staged_arguments(log:History,entered:int,at:Address,source:Seq<u8>,words:Words,depth:nat,cwd:bool,replay:bool) -> bool {
        &&& 0 < entered <= log.len()
        &&& obs::grows(log.take(entered),log,obs::group_suffix(at,0))
        &&& log[entered-1] matches Reply::Read(address,_,Some(input)) && address==at && input.source==source && {
            &&& order::ledger_closed(log,entered,at,input.prepared,depth,cwd,replay,words)
            &&& obs::edited(log.skip(entered))
            &&& !render::missed(log,at,entered)
        }
    }

    proof fn append_group(first:History,prior:History,after:History,here:order::Occurrence,
        original:Words,index:int,words:Words,end:FrameEnd)
        requires prefix(first,prior), prefix(prior,after),
            order::walk_prefix(first,prior.skip(first.len() as int),here,original,FrameEnd::At(index,words)),
            order::group_tail(prior,after.skip(prior.len() as int),here,original.len(),index,end.cursor()),
            end matches FrameEnd::At(_,revised) ==> revised == render::group_output(after,after.skip(prior.len() as int),words),
        ensures order::walk_prefix(first,after.skip(first.len() as int),here,original,end),
    {
        let left=prior.skip(first.len() as int);
        let item=after.skip(prior.len() as int);
        assert(first+left =~= prior);
        assert(after.skip(first.len() as int) =~= left+item);
        assert(first+(left+item) =~= after);
        order::append_walk(first,left,item,here,original,index,words,end);
    }
}
