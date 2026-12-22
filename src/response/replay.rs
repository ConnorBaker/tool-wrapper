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
#[cfg(not(verus_keep_ghost))]
use crate::process::tool::PreparedArgs;
use crate::staged::{self, InputFiles, Owners};
#[cfg(verus_keep_ghost)]
use crate::tool::PreparedArgs;
#[cfg(verus_keep_ghost)]
use crate::{
    native_commit::{Observations, current_slots},
    native_directory::descriptors,
};
#[cfg(verus_keep_ghost)]
use crate::{native_direct_output::PathIo, response_stage::descriptor_table as table};
use core::ops::ControlFlow;
use std::borrow::Cow;
#[cfg(verus_keep_ghost)]
use std::fs::File;
use std::io;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Failure {
    Error(Cause),
    Stopped,
}

/// Limits for inspecting a command and its nested response files.
///
/// By default, files can nest 15 levels and supply at most 64 MiB of input.
/// The budget counts bytes read from files. It excludes decoded argument
/// storage, replacement payloads, encoded output and retained descriptors.
pub struct Limits {
    /// Maximum included files on one active path. The outer argv has depth zero.
    /// Traversal uses call stack proportional to the active nesting depth.
    pub depth: u8,
    /// Total bytes read across all referenced files, including repeated reads.
    pub bytes: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Limits {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.depth == 15, r.bytes == 67_108_864,))]
    fn default() -> Self {
        Self {
            depth: 15,
            bytes: 64 * 1024 * 1024,
        }
    }
}

pub(super) enum Rejection<'a, 'words> {
    Depth(&'a [u8]),
    InvalidPath,
    InvalidSpan(&'a Frame<'words>),
    InvalidFrame(&'a Frame<'words>),
}

/// The decision for one effective argument.
pub enum Edit {
    /// Keep the argument and continue.
    Keep,
    /// Use the replacement and retain its input files in order.
    Replace(Vec<u8>, InputFiles),
    /// Stop traversal and discard the pending edits.
    Stop,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Edit {
    /// Replace a word without transferring any files.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r matches Edit::Replace(value, _) && value == word, transferred(Ok(r)) == Seq::empty(),
    ))]
    pub fn replace(word: Vec<u8>) -> Self {
        Self::Replace(word, Owners::default())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match reason {
        Rejection::Depth(path) => r.0 matches Some(bytes) && bytes@ == path@ && r.1 == GrammarError::Depth,
        Rejection::InvalidPath => r == (None,GrammarError::InvalidPath),
        Rejection::InvalidSpan(frame) => path_word(r.0) == Frame::path(frame) && r.1 == GrammarError::InvalidSpan,
        Rejection::InvalidFrame(frame) => path_word(r.0) == Frame::path(frame) && r.1 == GrammarError::InvalidRebase,
    },
))]
pub(super) fn rejection(reason: Rejection<'_, '_>) -> Contextual {
    match reason {
        Rejection::Depth(path) => contextual(Some(path), GrammarError::Depth),
        Rejection::InvalidPath => (None, GrammarError::InvalidPath),
        Rejection::InvalidSpan(frame) => contextual(frame.source(), GrammarError::InvalidSpan),
        Rejection::InvalidFrame(frame) => contextual(frame.source(), GrammarError::InvalidRebase),
    }
}

verus! {
    pub(super) open spec fn path_word(path:Option<Vec<u8>>) -> Option<Seq<u8>> {
        match path { Some(bytes) => Some(bytes@), None => None }
    }

    pub(super) open spec fn admitted_group<W>(index:int,len:nat,source:Option<Seq<u8>>,
        answer:io::Result<Group<'_,W>>,r:Result<(usize,Group<'_,W>),Contextual>) -> bool {
        match answer {
            Err(e) => r matches Err((p,GrammarError::Group(cause))) && path_word(p) == source && cause == e,
            Ok(group) if 0 < group.words && index + group.words <= len =>
                r matches Ok((next,actual)) && actual == group && next == index + group.words,
            Ok(_) => r matches Err((p,GrammarError::InvalidGroup)) && path_word(p) == source,
        }
    }

    pub(super) open spec fn project_proposal(
        decision:io::Result<Edit>,
    ) -> Result<Option<Vec<u8>>,Failure> {
        match decision {
            Ok(Edit::Replace(word,_)) => Ok(Some(word)),
            Ok(Edit::Keep) => Ok(None),
            Ok(Edit::Stop) => Err(Failure::Stopped),
            Err(e) => Err(Failure::Error(Cause::Callback(e))),
        }
    }

    pub open(crate) spec fn transferred(decision:io::Result<Edit>) -> Seq<File> {
        match decision { Ok(Edit::Replace(_,files)) => files.0@, _ => Seq::empty() }
    }
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn checked(word:Seq<u8>, source:Option<&[u8]>,
        validate:impl FnOnce(&[u8])->io::Result<()>, result:Result<(),Contextual>,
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

// The replacement owns exactly the files retained through validation.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|word:&[u8]| (decision matches Ok(Edit::Replace(value,_))
            && word@ == prefix@+value@ && !word@.contains(0)) ==> #[trigger] validate.requires((word,)),
    ensures final(files).0@ == old(files).0@ + transferred(decision),
        match decision {
            Ok(Edit::Replace(value,_)) => {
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
pub(super) fn apply_edit(
    files: &mut InputFiles,
    decision: io::Result<Edit>,
    prefix: &[u8],
    source: Option<&[u8]>,
    validate: impl FnOnce(&[u8]) -> io::Result<()>,
) -> Result<Option<Vec<u8>>, Failure> {
    proof_decl! { let ghost validator = validate; }
    match decision {
        Ok(Edit::Replace(value, mut inputs)) => {
            files.0.append(&mut inputs.0);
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
            answer?;
            Ok(Some(word))
        }
        Ok(Edit::Keep) => Ok(None),
        Ok(Edit::Stop) => Err(Failure::Stopped),
        Err(error) => Err(Failure::Error(Cause::Callback(error))),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures admitted_group(index as int,len as nat,match source { Some(path) => Some(path@), None => None },answer,r),
        r matches Ok((next,group)) ==> index < next <= len && next as int == index as int + group.words,
))]
pub(super) fn classify_group<'w, W>(
    index: usize,
    len: usize,
    source: Option<&[u8]>,
    answer: io::Result<Group<'w, W>>,
) -> Result<(usize, Group<'w, W>), Contextual> {
    let group = answer.map_err(
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
            path_word(r.0) == match source { Some(path) => Some(path@), None => None },
            r.1 == GrammarError::Group(e),
        ))]
        |e: io::Error| -> Contextual { contextual(source, GrammarError::Group(e)) },
    )?;
    match index.checked_add(group.words) {
        Some(next) if group.words != 0 && next <= len => Ok((next, group)),
        _ => Err(contextual(source, GrammarError::InvalidGroup)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match answer {
        Ok(value) => r == Ok(value),
        Err(e) => r matches Err((path,GrammarError::Field(issue))) && issue == e
            && path_word(path) == match source { Some(bytes) => Some(bytes@), None => None },
    },
))]
pub(super) fn field_reply<T>(
    source: Option<&[u8]>,
    answer: io::Result<T>,
) -> Result<T, Contextual> {
    answer.map_err(
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
            path_word(r.0) == match source { Some(path) => Some(path@), None => None },
            r.1 == GrammarError::Field(e),
        ))]
        |e: io::Error| -> Contextual { contextual(source, GrammarError::Field(e)) },
    )
}

pub(super) type Args<'a> = Cow<'a, [Vec<u8>]>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Walker<S, F> {
    pub(super) syntax: S,
    pub(super) remaining: usize,
    pub(super) files: InputFiles,
    pub(super) editor: F,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Frame<'a> {
    pub(super) args: Args<'a>,
    pub(super) source: Option<Vec<u8>>,
    #[cfg(verus_keep_ghost)]
    pub(super) at: Ghost<Address>,
    #[cfg(verus_keep_ghost)]
    pub(super) input: Ghost<Option<super::load::Input>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Frame<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        Frame::path(self) == match r { Some(bytes) => Some(bytes@), None => None },
    ))]
    pub(super) fn source(&self) -> Option<&[u8]> {
        match &self.source {
            Some(path) => Some(path.as_slice()),
            None => None,
        }
    }
}

verus! {
    impl Frame<'_> {
        pub(super) open spec fn words(frame: &Self) -> Words {
            crate::quoting::word_bytes(frame.args@)
        }

        pub(super) open spec fn path(frame: &Self) -> Option<Seq<u8>> {
            match frame.source { Some(path) => Some(path@), None => None }
        }

        pub(super) open spec fn address(frame: &Self) -> Address { frame.at@ }
        pub(super) open spec fn opened(frame: &Self) -> Option<super::load::Input> { frame.input@ }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == args@,))]
pub(super) fn args_slice<'a, 'b>(args: &'b Args<'a>) -> &'b [Vec<u8>] {
    match args {
        Cow::Borrowed(words) => words,
        Cow::Owned(words) => words.as_slice(),
    }
}

// The first argv replacement needs only the words that survive it.
// Loaded children and subsequent replacements already own all their words.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires index < old(words)@.len(),
    ensures *final(words) is Owned,
        crate::quoting::word_bytes(final(words)@) ==
            crate::quoting::word_bytes(old(words)@).update(index as int, word@),
))]
fn replace_word(words: &mut Args<'_>, index: usize, word: Vec<u8>) {
    match words {
        Cow::Borrowed(input) => {
            let mut args = Vec::with_capacity(input.len());
            args.extend_from_slice(&input[..index]);
            args.push(word);
            args.extend_from_slice(&input[index + 1..]);
            proof! {
                assert(crate::quoting::word_bytes(args@) =~=
                    crate::quoting::word_bytes(input@).update(index as int,word@));
            }
            *words = Cow::Owned(args);
        }
        Cow::Owned(args) => {
            proof_decl! { let ghost before = args@; }
            args.as_mut_slice()[index] = word;
            proof! {
                assert(args@ == before.update(index as int,word));
                assert(crate::quoting::word_bytes(args@) =~= crate::quoting::word_bytes(before).update(index as int,word@));
            }
        }
    }
}

verus! {
    pub(super) open spec fn prefix<T>(a: Seq<T>, b: Seq<T>) -> bool {
        a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == (#[trigger] b[i])
    }

    pub(super) struct Progress<K:Observations,O> {
        pub history: History,
        pub root_words: Words,
        pub bytes_left: usize,
        pub owners: Seq<File>,
        pub storage: K,
        // A certified prefix identifies its initial actor, limit and callback.
        pub input_origin: Option<O>,
        pub fault: Option<Failure>,
        pub fault_at: spec_fn(History,Words,Failure) -> bool,
    }

    impl<K:Observations,O> Progress<K,O> {
        pub(super) open spec fn ready(self) -> bool {
            self.fault is None
        }
        pub(super) open spec fn reports<T>(self,result:Result<T,Failure>) -> bool {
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
    pub(super) open spec fn observed<T,K:Observations,O>(before: Progress<K,O>, after: Progress<K,O>, reply: Result<T,Failure>) -> bool {
        &&& after.root_words == before.root_words
        &&& before.input_origin is Some ==> after.input_origin == before.input_origin
        &&& after.reports(reply)
    }

    pub(super) open spec fn local<T,K:Observations,O>(before: Progress<K,O>, after: Progress<K,O>, reply: Result<T,Failure>) -> bool {
        &&& observed(before, after, reply)
        &&& after.bytes_left == before.bytes_left
    }

    // The grammar may inspect every word remaining in this occurrence, even on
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
        exists|scope:(int,nat,bool), revised:Words|
            #[trigger] order::ledger_closed(log,scope.0,at,words,scope.1,scope.2,revised)
            && obs::edited(log.skip(scope.0)) && render::missed(log,at,scope.0)
    }

    #[verifier::opaque]
    pub(super) open spec fn invalid_frame(log:History,root:Words,at:Address) -> bool {
        group_end(log,at) && match obs::source(log,root,at) {
            Some(words) => missed_frame(log,at,words),
            None => false,
        }
    }

    proof fn missed_completed_frame(log:History,root:Words,at:Address,words:Words,revised:Words,scope:(int,nat,bool))
        requires group_end(log,at), obs::source(log,root,at) == Some(words),
            order::ledger_closed(log,scope.0,at,words,scope.1,scope.2,revised),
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

}

proof_trait! {
    trait Traversal {
        spec {
            spec fn certified(&self) -> bool;
            type End;
            spec fn finished(&self, keep:bool, end:Self::End) -> bool;
            spec fn chosen(&self,frame:&Frame<'_>,index:usize,word:Self::Word<'_>) -> bool;
            type Native: Observations;
            type Origin;
            #[verifier::prophetic]
            spec fn progress(&self) -> Progress<Self::Native,Self::Origin>;
            spec fn file_relative() -> bool;
            spec fn gnu() -> bool;
            spec fn observe(word: &Self::Word<'_>) -> Words;
            spec fn base_path(frame: &Frame<'_>) -> Option<Seq<u8>>;
            spec fn encoding() -> spec_fn(Words,Seq<u8>) -> bool;
            spec fn ordinary(word: Seq<u8>) -> bool;
        }
        type Word<'a>;
        fn group<'a>(&mut self, frame: &'a Frame<'_>, index: usize) -> (r: Result<(usize, Group<'a, Self::Word<'a>>), Failure>) {
            requires old(self).progress().ready(), index < Frame::words(frame).len(),
                group_input(old(self).progress().history,old(self).progress().root_words,Frame::address(frame),
                    index as int,Frame::words(frame).skip(index as int),Frame::path(frame)),
            ensures local(old(self).progress(), final(self).progress(), r),
                final(self).progress().history == old(self).progress().history.push(group_reply(Frame::address(frame),index as int,r)),
                Self::gnu() ==> obs::gnu_reply(final(self).progress().history,final(self).progress().root_words,final(self).progress().history.last()),
                r matches Ok((next, group)) ==> index < next <= Frame::words(frame).len() && next == index + group.words,
                r matches Ok((_,Group { kind:Kind::Word(word), .. })) ==> final(self).chosen(frame,index,word),
                Self::gnu() ==> match r {
                    Ok((_,Group { prefix, kind:Kind::Word(word), .. })) =>
                        prefix@.len() == 0 && !obs::gnu_include(Frame::words(frame)[index as int])
                            && Self::observe(&word) == seq![Frame::words(frame)[index as int]],
                    Ok((_,Group { kind:Kind::Files { paths, separator }, .. })) =>
                        obs::gnu_include(Frame::words(frame)[index as int]) && paths@ == Frame::words(frame)[index as int].skip(1)
                            && separator is None && paths.len() > 0,
                    Err(_) => true,
                },
        }
        fn edit(&mut self, frame: &Frame<'_>, index: usize, word: Self::Word<'_>, before_word: &[u8]) -> (r: Result<Option<Vec<u8>>, Failure>) {
            requires old(self).progress().ready(), old(self).progress().input_origin is Some,
                old(self).chosen(frame,index,word),
                old(self).progress().history.last() matches Reply::Group(at,i,Some((_,p,Shape::Word)))
                    && at == Frame::address(frame) && i == index && p == before_word@,
                Frame::path(frame) == obs::origin(old(self).progress().history,Frame::address(frame)),
                obs::source(old(self).progress().history,old(self).progress().root_words,Frame::address(frame)) is Some,
                Self::gnu() ==> (obs::original(old(self).progress().history,old(self).progress().root_words,Frame::address(frame),index as int)
                    matches Some(raw) && !obs::gnu_include(raw) && Self::observe(&word) == seq![raw]),
            ensures {
                let reply = final(self).progress().history.last();
                let replacement = reply->Word_2.replacement;
                &&& observed(old(self).progress(), final(self).progress(), r)
                &&& final(self).progress().history == old(self).progress().history.push(reply)
                &&& reply matches Reply::Word(at,i,call) && at == Frame::address(frame)
                    && i == index && call.word == Self::observe(&word)
                &&& final(self).progress().bytes_left == old(self).progress().bytes_left
                &&& match r {
                    Ok(Some(accepted)) => replacement matches Some(raw)
                        && accepted@ == before_word@ + raw && !accepted@.contains(0) && Self::ordinary(accepted@),
                    Ok(None) => replacement is None,
                    Err(_) => true,
                }
            },
        }
        fn base<'a>(frame: &'a Frame<'_>) -> (r: Option<&'a [u8]>) {
            requires Self::file_relative() ==> (Frame::path(frame) matches Some(path) ==> super::load::absolute_path(path)),
            ensures Self::base_path(frame) == match r { Some(base) => Some(base@), None => None },
                Self::base_path(frame) == paths::directory(Self::file_relative(),Frame::path(frame)),
                !Self::file_relative() ==> r is None,
                Self::gnu() ==> !Self::file_relative(),
        }
        fn load<'a>(&mut self, parent: &Frame<'a>, group: usize, start: usize, path: &[u8]) -> (r: Result<Frame<'a>, Failure>) {
            requires old(self).progress().ready(),
                paths::request(old(self).progress().history,Self::file_relative()) ==
                    Some((Frame::address(parent).push((group as int,start as int)),path@)),
            ensures observed(old(self).progress(), final(self).progress(), r),
                final(self).progress().history == old(self).progress().history.push(Reply::Read(
                    Frame::address(parent).push((group as int,start as int)),path@,
                    match r { Ok(child) => Frame::opened(&child), Err(_) => None })),
                final(self).progress().bytes_left <= old(self).progress().bytes_left,
                Self::gnu() ==> obs::gnu_reply(final(self).progress().history,final(self).progress().root_words,final(self).progress().history.last()),
                r matches Ok(child) ==> Frame::address(&child) == Frame::address(parent).push((group as int,start as int))
                    && (Frame::opened(&child) matches Some(input) && Frame::path(&child) == Some(input.source)
                        && super::load::child_input(input, Self::file_relative(), path@, input.source,
                            Frame::words(&child), old(self).progress().bytes_left, final(self).progress().bytes_left)),
        }
        fn stage(&mut self, child: Frame<'_>, depth: u8) -> (r: Result<Vec<u8>, Failure>) {
            requires
                old(self).progress().ready() && Frame::path(&child) is Some,
                obs::keys(old(self).progress().history).no_duplicates(),
                exists|entered:int| #[trigger] staged_arguments(old(self).progress().history,entered,Frame::address(&child),
                    Frame::path(&child)->Some_0,Frame::words(&child),depth as nat,Self::file_relative()),
            ensures observed(old(self).progress(), final(self).progress(), r),
                final(self).progress().history == old(self).progress().history.push(final(self).progress().history.last()),
                final(self).progress().bytes_left == old(self).progress().bytes_left,
                match r {
                    Ok(path) => {
                        &&& final(self).progress().history.last() matches Reply::Stage(reg)
                        &&& reg.address == Frame::address(&child) && reg.depth == depth
                        &&& reg.image.path == path@ && reg.image.words == Frame::words(&child)
                        &&& reg.image.slot >= 3 && crate::staged::names_slot(path@,reg.image.slot)
                        &&& (Self::encoding())(reg.image.words,reg.image.bytes)
                    },
                    Err(_) => final(self).progress().history.last() == Reply::FailedStage(Frame::address(&child)),
                },
        }
        fn next_file(&mut self, frame: &Frame<'_>, group:usize, input:&[u8], separator:Option<u8>, cursor:usize) -> (r: Result<Option<super::bounds::IncludeField>,Failure>) {
            requires old(self).progress().ready(), cursor <= input.len(),
                Frame::path(frame) == obs::origin(old(self).progress().history,Frame::address(frame)),
                obs::source(old(self).progress().history,old(self).progress().root_words,Frame::address(frame)) is Some,
                paths::operand(old(self).progress().history,Frame::address(frame),group as int) == Some((input@,separator)),
                Self::gnu() ==> (obs::original(old(self).progress().history,old(self).progress().root_words,Frame::address(frame),group as int)
                    matches Some(raw) && obs::gnu_include(raw) && raw.skip(1) == input@ && separator is None),
            ensures local(old(self).progress(), final(self).progress(), r),
                Self::gnu() ==> obs::gnu_reply(final(self).progress().history,final(self).progress().root_words,final(self).progress().history.last()),
                Self::gnu() ==> (r matches Ok(Some(field)) ==> field.valid(cursor as int,input@.len())),
                final(self).progress().history == old(self).progress().history.push(Reply::Field(
                    Frame::address(frame),group as int,cursor as int,match r { Ok(f) => Ok(f), Err(_) => Err(()) })),
        }
        fn encode_file(&mut self, frame:&Frame<'_>, group:usize, #[cfg(verus_keep_ghost)] cursor:Ghost<int>, path:Vec<u8>, separator:Option<u8>) -> (r:Option<Vec<u8>>) {
            requires old(self).progress().ready(),
                paths::operand(old(self).progress().history,Frame::address(frame),group as int) matches Some((_,sep)) && sep==separator,
                Self::gnu() ==> separator is None && path.len() > 0,
            ensures local::<(),_,_>(old(self).progress(), final(self).progress(), Ok(())),
                Self::gnu() ==> r == Some(path),
                final(self).progress().history == old(self).progress().history.push(Reply::Encode(
                    Frame::address(frame),group as int,cursor@,path@,match r { Some(b) => Some(b@), None => None })),
        }
        fn reject(&mut self, reason: Rejection<'_, '_>) -> (e: Failure) {
            requires old(self).progress().ready(), old(self).progress().input_origin is Some,
                reason matches Rejection::InvalidSpan(frame) ==> invalid_span(old(self).progress().history,Frame::path(frame)),
                reason is InvalidPath ==> invalid_stage_path(old(self).progress().history),
                reason matches Rejection::InvalidFrame(frame) ==>
                    Frame::path(frame)==obs::origin(old(self).progress().history,Frame::address(frame)) &&
                    invalid_frame(old(self).progress().history,old(self).progress().root_words,Frame::address(frame)),
                reason matches Rejection::Depth(path) ==> (paths::request(old(self).progress().history,Self::file_relative())
                    matches Some((_,name)) && name == path@),
                Self::gnu() ==> (reason matches Rejection::Depth(path) &&
                    obs::pending_include(old(self).progress().history,old(self).progress().root_words,path@)),
            ensures local::<(),_,_>(old(self).progress(), final(self).progress(), Err(e)),
                final(self).progress().history == old(self).progress().history,
        }
        fn finish(self,args: Option<Vec<Vec<u8>>>,#[cfg(verus_keep_ghost)] end:&mut Ghost<Self::End>)
            -> (r:Option<PreparedArgs<InputFiles>>) {
            requires self.progress().input_origin is Some,
            ensures self.certified(), self.progress().holds_stages(), self.finished(args is Some,final(end)@),
                match args {
                    Some(words) => r matches Some(p) && p.args==words && p.inputs.0@==self.progress().owners,
                    None => r is None,
                },
        }
    }
}

verus! {
    // The fixed initial state and each recorded primitive reply determine the
    // observed prefix. The concrete trace justifies the descriptor state at finish.
    pub(super) open spec fn traversal_result<T,K:Observations,O>(before: Progress<K,O>, after: Progress<K,O>, result: Result<T,Failure>) -> bool {
        &&& after.root_words == before.root_words
        &&& after.bytes_left <= before.bytes_left
        &&& before.input_origin is Some && after.input_origin == before.input_origin
        &&& after.reports(result)
    }

}

verus! {
    pub(super) open spec fn occurrence<I:Traversal>(frame:&Frame<'_>,depth:nat) -> order::Occurrence {
        order::Occurrence { at:Frame::address(frame),source:Frame::path(frame),depth,
            relative:I::file_relative() }
    }

    pub(super) open spec fn gnu_rewrite<I:Traversal>() -> bool {
        &&& I::gnu() && !I::file_relative()
        &&& forall|word:Seq<u8>| #[trigger] I::ordinary(word) ==> !obs::gnu_include(word)
        &&& I::encoding() == |words:Words,bytes:Seq<u8>| crate::quoting::gnu_represents(bytes,words)
    }
}

pub(super) type ReplayResult = Result<ControlFlow<(), Option<PreparedArgs<InputFiles>>>, Cause>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires staged::occupied(files.0@,table(old(storage))),
        staged::owner_slots(files.0@).no_duplicates(),
    ensures match args {
        Some(words) => r == Some(PreparedArgs { args:words,inputs:files }) && *final(storage)==*old(storage),
        None => r is None && staged::released(files.0@,old(storage),final(storage)),
    },
))]
pub(super) fn finish_owners<#[cfg(verus_keep_ghost)] D: PathIo>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    files: InputFiles,
    args: Option<Vec<Vec<u8>>>,
) -> Option<PreparedArgs<InputFiles>> {
    match args {
        Some(args) => Some(PreparedArgs {
            args,
            inputs: files,
        }),
        None => {
            with_actor!(storage, staged::retire(files));
            None
        }
    }
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn returned<I: Traversal>(root: &Frame<'_>, depth:nat, before: I, after: I,
        output: ReplayResult) -> bool {
        let progress = after.progress();
        let here=occurrence::<I>(root,depth);
        let first=before.progress().history;
        let edited=obs::edited(progress.history.skip(first.len() as int));
        &&& after.certified() && progress.holds_stages()
        &&& I::gnu() ==> gnu_visit::visit_fold(progress.history.skip(before.progress().history.len() as int),
            Frame::address(root),Frame::words(root),progress.fault is None)
        &&& gnu_rewrite::<I>() && progress.fault is None ==> {
            let words=match output {
                Ok(ControlFlow::Continue(Some(PreparedArgs{args,..}))) => crate::quoting::word_bytes(args@),
                _ => Frame::words(root),
            };
            gnu_visit::rewrite_fold(progress.history.skip(before.progress().history.len() as int),Frame::address(root),words,depth)
        }
        &&& {
            let original = Frame::words(root);
            let log = progress.history.skip(first.len() as int);
            if progress.fault is Some { order::walk_prefix(first,log,here,original,FrameEnd::Cut) }
            else if let Ok(ControlFlow::Continue(Some(PreparedArgs{args,..}))) = output {
                order::walk_prefix(first,log,here,original,FrameEnd::At(original.len() as int,crate::quoting::word_bytes(args@)))
            } else {
                exists|words:Words| #[trigger] order::walk_prefix(first,log,here,original,FrameEnd::At(original.len() as int,words))
            }
        }
        &&& obs::keys(progress.history).no_duplicates()
        &&& obs::grows(before.progress().history,progress.history,obs::group_suffix(Frame::address(root),0))
        &&& traversal_result(before.progress(),progress,match progress.fault { None => Ok(()), Some(e) => Err(e) })
        &&& (progress.fault is None ==> obs::admissible(progress.history,before.progress().history.len() as int,|word:Seq<u8>| I::ordinary(word)))
        &&& match progress.fault {
            Some(Failure::Error(e)) => output == Err(e),
            Some(Failure::Stopped) => output == Ok(ControlFlow::Break(())),
            None if edited => output matches Ok(ControlFlow::Continue(Some(PreparedArgs{inputs:files,..})))
                && !render::missed(progress.history,here.at,first.len() as int)
                && files.0@ == progress.owners && model::backed(progress.registrations(),files.0@),
            None => output == Ok(ControlFlow::Continue(None)),
        }
    }

    #[verifier::prophetic]
    pub(super) open spec fn concluded<I:Traversal>(root:&Frame<'_>,depth:nat,before:I,
        actual:(I,I::End), output:ReplayResult) -> bool {
        returned(root,depth,before,actual.0,output)
            && actual.0.finished(output matches Ok(ControlFlow::Continue(Some(_))),actual.1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(output =>
    requires io.progress().ready(), io.progress().input_origin is Some,
        obs::keys(io.progress().history).no_duplicates(),
        obs::fresh(io.progress().history,obs::group_suffix(Frame::address(&frame),0)),
        I::file_relative() ==> (Frame::path(&frame) matches Some(path) ==> super::load::absolute_path(path)),
        obs::source(io.progress().history,io.progress().root_words,Frame::address(&frame)) == Some(Frame::words(&frame)),
        Frame::path(&frame) == obs::origin(io.progress().history,Frame::address(&frame)),
    ensures concluded(&frame,depth as nat,io,final(actual)@,output),
))]
pub(super) fn session<I: Traversal>(
    mut io: I,
    mut frame: Frame<'_>,
    depth: u8,
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<(I, I::End)>,
) -> ReplayResult {
    proof_decl! { let ghost initial = io; let ghost root = frame; }
    let traversed = walk(&mut io, &mut frame, depth);
    proof_decl! { let ghost after = io; let ghost revised = Frame::words(&frame); }
    #[cfg(verus_keep_ghost)]
    let mut end = verus_exec_expr!(Ghost(actual@.1));
    let args = match (&traversed, frame.args) {
        (Ok(true), Cow::Owned(args)) => Some(args),
        _ => None,
    };
    let prepared = io.finish(
        args,
        #[cfg(verus_keep_ghost)]
        &mut end,
    );
    let output = match traversed {
        Ok(_) => Ok(ControlFlow::Continue(prepared)),
        Err(Failure::Stopped) => Ok(ControlFlow::Break(())),
        Err(Failure::Error(error)) => Err(error),
    };
    proof! {
        if traversed is Ok {
            let here = occurrence::<I>(&root,depth as nat);
            let before = initial.progress().history;
            assert(order::walk_prefix(before,after.progress().history.skip(before.len() as int),here,
                Frame::words(&root),FrameEnd::At(Frame::words(&root).len() as int,revised)));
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
        I::file_relative() ==> (Frame::path(old(frame)) matches Some(path) ==> super::load::absolute_path(path)),
        obs::fresh(old(io).progress().history,obs::group_suffix(Frame::address(old(frame)),0)),
        obs::source(old(io).progress().history,old(io).progress().root_words,Frame::address(old(frame))) == Some(Frame::words(old(frame))),
        Frame::path(old(frame)) == obs::origin(old(io).progress().history,Frame::address(old(frame))),
    ensures {
        let at = Frame::address(old(frame));
        &&& traversal_result(old(io).progress(), final(io).progress(), r)
        &&& I::gnu() ==> gnu_visit::visit_fold(final(io).progress().history.skip(old(io).progress().history.len() as int),
            at,Frame::words(old(frame)),r is Ok)
        &&& order::walk_prefix(old(io).progress().history,final(io).progress().history.skip(old(io).progress().history.len() as int),
            occurrence::<I>(old(frame),depth as nat),Frame::words(old(frame)),
            if r is Ok { FrameEnd::At(Frame::words(old(frame)).len() as int,Frame::words(final(frame))) } else { FrameEnd::Cut })
        &&& Frame::address(final(frame)) == at && Frame::opened(final(frame)) == Frame::opened(old(frame))
        &&& Frame::path(final(frame)) == Frame::path(old(frame))
        &&& obs::keys(final(io).progress().history).no_duplicates()
        &&& obs::grows(old(io).progress().history,final(io).progress().history,obs::group_suffix(at,0))
        &&& r matches Ok(edited) ==> {
            let log=final(io).progress().history;
            &&& edited ==> final(frame).args is Owned
            &&& gnu_rewrite::<I>() ==> gnu_visit::rewrite_fold(
                final(io).progress().history.skip(old(io).progress().history.len() as int),at,Frame::words(final(frame)),depth as nat)
            &&& obs::admissible(log,old(io).progress().history.len() as int,|word:Seq<u8>| I::ordinary(word))
                && (!edited || !render::missed(log,at,old(io).progress().history.len() as int))
                && ((!I::file_relative() && !edited) ==> Frame::words(final(frame))==Frame::words(old(frame)))
                && (edited == obs::edited(final(io).progress().history.skip(old(io).progress().history.len() as int)))
        }
    },
    decreases depth, 2int,
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn walk<I: Traversal>(
    io: &mut I,
    frame: &mut Frame<'_>,
    depth: u8,
) -> Result<bool, Failure> {
    proof_decl! {
        let ghost at = Frame::address(frame);
        let ghost child_input = Frame::opened(frame);
        let ghost region = obs::group_suffix(at,0);
        let ghost original = Frame::words(frame);
        let ghost first=io.progress().history;
        let ghost base=first.len() as int;
        let ghost here=occurrence::<I>(frame,depth as nat);
    }
    let len = args_slice(&frame.args).len();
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
        invariant io.progress().input_origin == old(io).progress().input_origin,
            io.progress().bytes_left <= old(io).progress().bytes_left, io.progress().fault is None,
            Frame::address(frame) == at, Frame::words(frame).len() == len,
            Frame::opened(frame) == child_input, index <= len,
            Frame::path(frame) == Frame::path(old(frame)),
            index>0 ==> group_end(io.progress().history,at),
            did_edit ==> index > 0 && frame.args is Owned,
            I::gnu() ==> !invalid_rebase,
            I::gnu() ==> gnu_visit::visit_fold(io.progress().history.skip(base),at,original.take(index as int),true),
            gnu_rewrite::<I>() ==> gnu_visit::rewrite_fold(
                io.progress().history.skip(base),at,Frame::words(frame).take(index as int),depth as nat),
            did_edit == obs::edited(io.progress().history.skip(base)),
            obs::keys(io.progress().history).no_duplicates(),
            I::file_relative() ==> (Frame::path(frame) matches Some(path) ==> super::load::absolute_path(path)),
            here == occurrence::<I>(frame,depth as nat),
            order::walk_prefix(first,io.progress().history.skip(base),here,original,FrameEnd::At(index as int,Frame::words(frame))),
            obs::grows(old(io).progress().history,io.progress().history,region),
            obs::fresh(io.progress().history,obs::group_suffix(at,index as int)),
            Frame::words(frame).skip(index as int) == original.skip(index as int),
            !I::file_relative() && !did_edit ==> Frame::words(frame)==original,
            render::missed(io.progress().history,at,base) == invalid_rebase,
            io.progress().root_words == old(io).progress().root_words,
            obs::source(io.progress().history,io.progress().root_words,at) == Some(original),
            Frame::path(frame) == obs::origin(io.progress().history,at),
            obs::admissible(io.progress().history,base,|word:Seq<u8>| I::ordinary(word)),
        decreases len-index,
    ))]
    while index < len {
        proof_decl! {
            let ghost start = index as int;
            let ghost before_words = Frame::words(frame);
            let ghost prior = io.progress().history;
            let ghost untouched = obs::group_suffix(at,start);
            let ghost group_key = (at,obs::Site::Group(start));
            let ghost word_key = (at,obs::Site::Word(start));
            let ghost fields = obs::field_suffix(at,start,0);
            let ghost root_words = io.progress().root_words;
            let ghost was_edited = did_edit;
        }
        proof! {
            assert(Frame::words(frame).skip(start)[0] == original.skip(start)[0]);
            assert(Frame::words(frame)[start] == original[start]);
        }
        let (next, replacement) = {
            let grouped = io.group(frame, index);
            proof_decl! {
                let ghost begun = io.progress().history;
                let ghost entry = io.progress().history.last();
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
                    }
                    let replacement = checked?.map(changed);
                    proof! {
                        let log=io.progress().history;
                        assert(begun.push(log.last()) =~= log);
                        let body=|k:obs::Key| k == word_key;
                        render::preserve_missed(begun,log,at,base,body);
                        assert(render::group_edit(log,log.skip(prior.len() as int))
                            == match &replacement { Some((word,_)) => Some((next-1,word@)), None => None });
                        if gnu_rewrite::<I>() {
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
                    }
                    let (selection, missed_here) = selection?;
                    proof! {
                        let log=io.progress().history;
                        render::extend_missed(begun,log,at,base);
                        assert(!I::file_relative() ==> !(selection is Rebase));
                        if gnu_rewrite::<I>() {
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
            if gnu_rewrite::<I>() {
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
            replace_word(&mut frame.args, index - 1, word);
            did_edit |= edited;
        }
    }
    if did_edit && invalid_rebase {
        proof! {
            let log=io.progress().history;
            assert(log.take(base) =~= old(io).progress().history);
            let scope=(base,depth as nat,!I::file_relative());
            assert(order::ledger_closed(log,scope.0,at,original,scope.1,scope.2,Frame::words(frame))) by {
                reveal(order::ledger_closed);
            }
            assert(group_end(log,at));
            missed_completed_frame(log,io.progress().root_words,at,original,Frame::words(frame),scope);
            order::closed_then_cut(first,log.skip(base),here,original,index as int,Frame::words(frame));
        }
        return Err(io.reject(Rejection::InvalidFrame(frame)));
    }
    proof! {
        assert(original.take(len as int) =~= original);
        assert(Frame::words(frame).take(len as int) =~= Frame::words(frame));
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
    pub(super) open spec fn staged_arguments(log:History,entered:int,at:Address,source:Seq<u8>,words:Words,depth:nat,relative:bool) -> bool {
        &&& 0 < entered <= log.len()
        &&& obs::grows(log.take(entered),log,obs::group_suffix(at,0))
        &&& log[entered-1] matches Reply::Read(address,_,Some(input)) && address==at && input.source==source && {
            &&& order::ledger_closed(log,entered,at,input.prepared,depth,!relative,words)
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
