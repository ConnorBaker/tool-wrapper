//! Argument frames, word edits and the contract of a completed or interrupted walk.

use super::issue::Cause;
#[cfg(verus_keep_ghost)]
use super::issue::{Contextual, GrammarError};
#[cfg(verus_keep_ghost)]
use super::{
    chronology::{self as order, End},
    model::{self, Address, Words},
    observations::{self as obs, History, Reply, Shape},
    option::{Group, Kind},
    paths, render,
    response_walker::{Syntax, Vocabulary},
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
#[cfg(verus_keep_ghost)]
use core::ops::ControlFlow;
use std::borrow::Cow;
#[cfg(verus_keep_ghost)]
use std::fs::File;
#[cfg(verus_keep_ghost)]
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

pub(super) type Args<'a> = Cow<'a, [Vec<u8>]>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Frame<'a> {
    pub(super) args: Args<'a>,
    pub(super) source: Option<Vec<u8>>,
    #[cfg(verus_keep_ghost)]
    pub(super) at: Ghost<Address>,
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
            path_word(frame.source)
        }

        pub(super) open spec fn address(frame: &Self) -> Address { frame.at@ }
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
pub(super) fn replace_word(words: &mut Args<'_>, index: usize, word: Vec<u8>) {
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
        pub diagnosed: bool,
    }

    impl<K:Observations,O> Progress<K,O> {
        pub(super) open spec fn ready(self) -> bool {
            self.fault is None && self.input_origin is Some
        }
        pub(super) open spec fn reports<T>(self,result:Result<T,Failure>) -> bool {
            match result {
                Ok(_) => self.fault is None,
                Err(e) => self.fault == Some(e) && self.diagnosed,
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
        &&& before.input_origin is Some && after.input_origin == before.input_origin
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

    pub(super) proof fn missed_completed_frame(log:History,root:Words,at:Address,words:Words,revised:Words,scope:(int,nat,bool))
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

    // A structural error follows a completed operation. It adds no new
    // reply and must refer to the field, frame or file just reached.
    pub(super) open spec fn structural(log:History,root:Words,relative:bool,source:Option<Seq<u8>>,reason:GrammarError) -> bool {
        match reason {
            GrammarError::InvalidSpan => invalid_span(log,source),
            GrammarError::InvalidPath => source is None && invalid_stage_path(log),
            GrammarError::InvalidRebase => exists|at:Address| #[trigger] invalid_frame(log,root,at) && obs::origin(log,at)==source,
            GrammarError::Depth => source matches Some(path) && (paths::request(log,relative) matches Some((_,name)) && name==path),
            _ => false,
        }
    }

    pub(super) open spec fn word_reply<E>(address:Address,index:int,word:Words,result:Result<Option<Vec<u8>>,E>) -> Reply {
        Reply::Word(address,index,model::Observation {
            word, replacement: match result { Ok(Some(word)) => Some(word@), _ => None },
        })
    }
}

verus! {
    pub(super) trait Traversal {
        type Native: Observations;
        type Origin;
        #[verifier::prophetic]
        spec fn progress(&self) -> Progress<Self::Native,Self::Origin>;
        type Grammar: Syntax;
    }
}

verus! {
    // The fixed initial state and each recorded primitive reply determine the
    // observed prefix. The concrete trace justifies the descriptor state at finish.
    pub(super) open spec fn traversal_result<T,K:Observations,O>(before: Progress<K,O>, after: Progress<K,O>, result: Result<T,Failure>) -> bool {
        observed(before,after,result) && after.bytes_left <= before.bytes_left
    }
}

verus! {
    pub(super) open spec fn occurrence<I:Traversal>(frame:&Frame<'_>,depth:nat) -> order::Occurrence {
        order::Occurrence { at:Frame::address(frame),source:Frame::path(frame),depth,
            relative:I::Grammar::FILE_RELATIVE }
    }

    pub(super) open spec fn gnu_rewrite<I:Traversal>() -> bool {
        &&& I::Grammar::gnu() && !I::Grammar::FILE_RELATIVE
        &&& forall|word:Seq<u8>| #[trigger] I::Grammar::ordinary(word) ==> !obs::gnu_include(word)
        &&& I::Grammar::encoding() == |words:Words,bytes:Seq<u8>| crate::quoting::gnu_represents(bytes,words)
    }
}

#[cfg(verus_keep_ghost)]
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
        &&& progress.holds_stages()
        &&& obs::encoded_stages(progress.history,I::Grammar::encoding())
        &&& obs::source(first,before.progress().root_words,here.at) == Some(Frame::words(root))
        &&& I::Grammar::gnu() ==> obs::gnu_profile(progress.history,progress.root_words)
        &&& {
            let original = Frame::words(root);
            let log = progress.history.skip(first.len() as int);
            if progress.fault is Some { order::walk_prefix(log,here,original,End::Cut) }
            else if let Ok(ControlFlow::Continue(Some(PreparedArgs{args,..}))) = output {
                order::walk_prefix(log,here,original,End::At(original.len() as int,crate::quoting::word_bytes(args@)))
            } else if !I::Grammar::FILE_RELATIVE {
                order::walk_prefix(log,here,original,End::At(original.len() as int,original))
            } else {
                exists|words:Words| #[trigger] order::walk_prefix(log,here,original,End::At(original.len() as int,words))
            }
        }
        &&& obs::keys(progress.history).no_duplicates()
        &&& obs::grows(before.progress().history,progress.history,obs::group_suffix(Frame::address(root),0))
        &&& traversal_result(before.progress(),progress,match progress.fault { None => Ok(()), Some(e) => Err(e) })
        &&& (progress.fault is None ==> obs::admissible(progress.history,|word:Seq<u8>| I::Grammar::ordinary(word)))
        &&& match progress.fault {
            Some(Failure::Error(e)) => output == Err(e),
            Some(Failure::Stopped) => output == Ok(ControlFlow::Break(())),
            None if edited => output matches Ok(ControlFlow::Continue(Some(PreparedArgs{inputs:files,..})))
                && !render::missed(progress.history,here.at,first.len() as int)
                && files.0@ == progress.owners && model::backed(progress.registrations(),files.0@),
            None => output == Ok(ControlFlow::Continue(None)),
        }
    }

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
}
