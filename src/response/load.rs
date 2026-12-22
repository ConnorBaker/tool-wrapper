//! Resolve, read, decode, and prepare one included response file.

use crate::read_budget;
use std::io;
#[cfg(verus_keep_ghost)]
use {
    crate::{
        native_direct_output::PathIo,
        quoting::word_bytes as argv,
        response_open::RegularInput,
        trace::{Trace, consume, end, event, start},
    },
    vstd::prelude::*,
};

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires relative ==> (source matches Some(path) ==> absolute_path(path@)),
    ensures match result { Some(base) => Some(base@), None => None } == match source {
        Some(path) if relative => crate::path_coordinates::parent_bytes(path@),
        _ => None,
    }, result matches Some(base) ==> absolute_path(base@),
))]
pub(super) fn base(source: Option<&[u8]>, relative: bool) -> Option<&[u8]> {
    if relative {
        source.and_then(crate::unix_path::parent)
    } else {
        None
    }
}

pub(super) type Words = Vec<Vec<u8>>;

/// The path used by a response-file operation and the cause of its failure.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub struct FileError<E> {
    /// Original path bytes, or the resolved bytes if resolution succeeded.
    pub path: Vec<u8>,
    /// The error returned by this operation.
    pub source: E,
}

/// A failed load retains the operation that returned the error.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub enum LoadError {
    /// Resolving the supplied spelling failed before opening the file.
    Resolve(io::Error),
    /// Checking, opening, or reading failed before any byte charge.
    Read(read_budget::ReadError),
    /// Decoding failed after charging the completed read.
    Decode(io::Error),
    /// Preparing the decoded words failed after charging the read.
    Prepare(io::Error),
}

pub(super) type Loaded = Result<(Vec<u8>, Words), FileError<LoadError>>;

verus! {
    pub(super) type Argv = Seq<Seq<u8>>;
    pub(super) type DirectorySamples = Seq<Result<Seq<u8>,i32>>;

    pub(super) enum Event {
        Absolute(Seq<u8>, io::Result<Seq<u8>>, DirectorySamples),
        Decode(Seq<u8>, io::Result<Argv>),
        Prepare(Seq<u8>, Argv, Argv, io::Result<()>),
    }

    pub(super) type Report = Result<(Seq<u8>,Argv),(Seq<u8>,LoadError)>;

    pub(super) open spec fn projected(r: Loaded) -> Report {
        match r { Ok((path,words)) => Ok((path@,argv(words@))), Err(error) => Err((error.path@,error.source)) }
    }

    pub(super) open spec fn absolute_path(path: Seq<u8>) -> bool {
        path.len() > 0 && path[0] == b'/'
    }
}

proof_trait! {
    trait Grammar {
        spec {
            type Origin;
            spec fn origin(&self) -> Self::Origin;
            spec fn linked(&self) -> bool;
            spec fn events(&self) -> Seq<Event>;
        }
        fn absolute(&mut self, spelling: &[u8]) -> (r: io::Result<Vec<u8>>) {
            requires old(self).linked(), old(self).events().len()==0,
            ensures final(self).linked(), final(self).origin()==old(self).origin(),
                final(self).events() == old(self).events().push(Event::Absolute(spelling@,
                match r { Ok(path) => Ok(path@), Err(e) => Err(e) },final(self).events().last()->Absolute_2)),
                r matches Ok(path) ==> absolute_path(path@),
        }
        fn decode(&mut self, bytes: &[u8]) -> (r: io::Result<Words>) {
            requires old(self).linked(),
            ensures final(self).linked(), final(self).origin()==old(self).origin(),
                final(self).events() == old(self).events().push(Event::Decode(bytes@,
                match r { Ok(words) => Ok(argv(words@)), Err(e) => Err(e) })),
        }
        fn prepare(&mut self, path: &[u8], words: &mut [Vec<u8>]) -> (r: io::Result<()>) {
            requires old(self).linked(),
            ensures final(self).linked(), final(self).origin()==old(self).origin(), final(words).len() == old(words).len(),
                final(self).events() == old(self).events().push(Event::Prepare(path@, argv(old(words)@), argv(final(words)@), r)),
        }
    }
}

verus! {
    pub(super) type LoadTrace = Trace<Event,(Seq<u8>,LoadError),(Seq<u8>,Argv)>;

    pub(super) open spec fn parsed(path: Seq<u8>,
        reads: Seq<read_budget::FileEvent>, t: LoadTrace, before: usize, after: usize) -> bool {
        if t.events.len() == 0 {
            t.result matches Err((source,LoadError::Read(e))) && source == path
                && read_budget::read_result(reads,path,before,after,Err(e))
        } else {
            event(t) matches Event::Decode(input, decision) &&
                read_budget::read_result(reads,path,before,after,Ok(input)) &&
                consume(t, |t| match decision {
                    Err(e) => end(t,Err((path,LoadError::Decode(e)))),
                    Ok(words) => event(t) matches Event::Prepare(source,original,prepared,outcome) &&
                        source == path && original == words && prepared.len() == original.len() &&
                        consume(t, |t| match outcome {
                            Err(e) => end(t,Err((path,LoadError::Prepare(e)))),
                            Ok(()) => end(t,Ok((source,prepared))),
                        }),
                })
        }
    }

    pub(super) open spec fn loaded(relative: bool, spelling: Seq<u8>,
        reads: Seq<read_budget::FileEvent>, log: Seq<Event>,
        before: usize, after: usize, result: Report) -> bool {
        let t = start(log,result);
        if relative && !absolute_path(spelling) {
            event(t) matches Event::Absolute(s,r,_) && s == spelling && consume(t, |t| match r {
                Err(e) => reads.len() == 0 && before == after && end(t,Err((spelling,LoadError::Resolve(e)))),
                Ok(path) => absolute_path(path) && parsed(path,reads,t,before,after),
            })
        } else { parsed(spelling,reads,t,before,after) }
    }

}

verus! {
    /// Canonical successful input for one include occurrence.
    pub(super) struct Input {
        pub resolved: bool,
        pub source: Seq<u8>,
        pub contents: Seq<u8>,
        pub decoded: Argv,
        pub prepared: Argv,
    }

    pub(super) open spec fn input(reads: Seq<read_budget::FileEvent>, log: Seq<Event>) -> Input {
        let resolved = log.first() is Absolute;
        let i: int = if resolved { 1 } else { 0 };
        Input {
            resolved, source: reads[1]->Open_0, contents: reads[3]->Closed_0.accepted(),
            decoded: log[i]->Decode_1->Ok_0, prepared: log[i+1]->Prepare_2,
        }
    }

    pub(super) open spec fn opened(data: Input, relative: bool, spelling: Seq<u8>) -> bool {
        &&& data.resolved == (relative && !absolute_path(spelling))
        &&& if data.resolved { absolute_path(data.source) } else { data.source == spelling }
    }

    pub(super) open spec fn child_input(data: Input, relative: bool, spelling: Seq<u8>, path: Seq<u8>,
        words: Argv, before: usize, after: usize) -> bool {
        &&& opened(data,relative,spelling) && data.source == path
        &&& after as int + data.contents.len() == before
        &&& data.prepared == words && words.len() == data.decoded.len()
    }

}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).events().len() == 0, old(grammar).events().len() == 0, old(grammar).linked(),
    ensures final(files).origin()==old(files).origin(), final(grammar).origin()==old(grammar).origin(), final(grammar).linked(),
        if relative && final(files).events().len()==0 { *final(files)==*old(files) } else { final(files).recorded() },
        *final(remaining) <= *old(remaining), loaded(relative,spelling@,final(files).events(),final(grammar).events(),
        *old(remaining),*final(remaining),projected(r)),
        r matches Ok((path,words)) ==> child_input(input(final(files).events(),final(grammar).events()),
            relative,spelling@,path@,argv(words@),*old(remaining),*final(remaining)),
))]
pub(super) fn run<G: Grammar, #[cfg(verus_keep_ghost)] N: PathIo>(
    #[cfg(verus_keep_ghost)] files: &mut RegularInput<N>,
    grammar: &mut G,
    spelling: &[u8],
    relative: bool,
    remaining: &mut usize,
) -> Loaded {
    let path = if relative && spelling.first() != Some(&b'/') {
        match grammar.absolute(spelling) {
            Ok(path) => path,
            Err(e) => return Err(at(path_bytes(spelling), LoadError::Resolve(e))),
        }
    } else {
        path_bytes(spelling)
    };
    // regular closes the file before decode. The input buffer drops before prepare.
    let decoded = match with_actor!(files, read_budget::regular(&path, remaining)) {
        Ok(bytes) => grammar.decode(&bytes),
        Err(e) => return Err(at(path, LoadError::Read(e))),
    };
    let mut words = match decoded {
        Ok(words) => words,
        Err(e) => return Err(at(path, LoadError::Decode(e))),
    };
    if let Err(e) = grammar.prepare(&path, &mut words) {
        return Err(at(path, LoadError::Prepare(e)));
    }
    Ok((path, words))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.path == path, r.source == source,))]
pub(super) fn at<E>(path: Vec<u8>, source: E) -> FileError<E> {
    FileError { path, source }
}

#[cfg_attr(verus_keep_ghost, verus_spec(path => ensures path@ == spelling@,))]
pub(super) fn path_bytes(spelling: &[u8]) -> Vec<u8> {
    let mut path = Vec::new();
    path.extend_from_slice(spelling);
    proof! { assert(path@ =~= spelling@); }
    path
}
