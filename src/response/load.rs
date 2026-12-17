//! Resolve, read, decode, and prepare one included response file.

use crate::read_budget::{self, RegularFiles};
#[cfg(verus_keep_ghost)]
use {
    crate::{
        quoting::word_bytes as argv,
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
pub struct FileError<E> {
    /// Original path bytes, or the resolved bytes if resolution succeeded.
    pub path: Vec<u8>,
    /// The error returned by this operation.
    pub source: E,
}

/// A failed load retains the operation that returned the error.
#[derive(Debug)]
pub enum LoadError<E> {
    /// Resolving the supplied spelling failed before opening the file.
    Resolve(E),
    /// Checking, opening, or reading failed before any byte charge.
    Read(read_budget::ReadError<E>),
    /// Decoding failed after charging the completed read.
    Decode(E),
    /// Preparing the decoded words failed after charging the read.
    Prepare(E),
}

pub(super) type Loaded<E> = Result<(Vec<u8>, Words), FileError<LoadError<E>>>;

verus! {
    pub(super) type Argv = Seq<Seq<u8>>;
    pub(super) type DirectorySamples = Seq<Result<Seq<u8>,i32>>;

    pub(super) enum Event<E> {
        Absolute(Seq<u8>, Result<Seq<u8>,E>, DirectorySamples),
        Decode(Seq<u8>, Result<Argv,E>),
        Prepare(Seq<u8>, Argv, Argv, Result<(),E>),
    }

    pub(super) type Report<E> = Result<(Seq<u8>,Argv),(Seq<u8>,LoadError<E>)>;

    pub(super) open spec fn projected<E>(r: Loaded<E>) -> Report<E> {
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
            spec fn events(&self) -> Seq<Event<Self::Error>>;
        }
        type Error;
        fn absolute(&mut self, spelling: &[u8]) -> (r: Result<Vec<u8>,Self::Error>) {
            requires old(self).linked(), old(self).events().len()==0,
            ensures final(self).linked(), final(self).origin()==old(self).origin(),
                final(self).events() == old(self).events().push(Event::Absolute(spelling@,
                match r { Ok(path) => Ok(path@), Err(e) => Err(e) },final(self).events().last()->Absolute_2)),
                r matches Ok(path) ==> absolute_path(path@),
        }
        fn decode(&mut self, bytes: &[u8]) -> (r: Result<Words,Self::Error>) {
            requires old(self).linked(),
            ensures final(self).linked(), final(self).origin()==old(self).origin(),
                final(self).events() == old(self).events().push(Event::Decode(bytes@,
                match r { Ok(words) => Ok(argv(words@)), Err(e) => Err(e) })),
        }
        fn prepare(&mut self, path: &[u8], words: &mut [Vec<u8>]) -> (r: Result<(),Self::Error>) {
            requires old(self).linked(),
            ensures final(self).linked(), final(self).origin()==old(self).origin(), final(words).len() == old(words).len(),
                final(self).events() == old(self).events().push(Event::Prepare(path@, argv(old(words)@), argv(final(words)@), r)),
        }
    }
}

verus! {
    pub(super) type LoadTrace<E> = Trace<Event<E>,(Seq<u8>,LoadError<E>),(Seq<u8>,Argv)>;

    pub(super) open spec fn parsed<I: RegularFiles>(path: Seq<u8>,
        reads: Seq<read_budget::FileEvent<I::Metadata,I::Error>>, t: LoadTrace<I::Error>, before: usize, after: usize) -> bool {
        if t.events.len() == 0 {
            t.result matches Err((source,LoadError::Read(e))) && source == path
                && read_budget::read_result::<I>(reads,path,before,after,Err(e))
        } else {
            event(t) matches Event::Decode(input, decision) &&
                read_budget::read_result::<I>(reads,path,before,after,Ok(input)) &&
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

    pub(super) open spec fn loaded<I: RegularFiles>(relative: bool, spelling: Seq<u8>,
        reads: Seq<read_budget::FileEvent<I::Metadata,I::Error>>, log: Seq<Event<I::Error>>,
        before: usize, after: usize, result: Report<I::Error>) -> bool {
        let t = start(log,result);
        if relative && !absolute_path(spelling) {
            event(t) matches Event::Absolute(s,r,_) && s == spelling && consume(t, |t| match r {
                Err(e) => reads.len() == 0 && before == after && end(t,Err((spelling,LoadError::Resolve(e)))),
                Ok(path) => absolute_path(path) && parsed::<I>(path,reads,t,before,after),
            })
        } else { parsed::<I>(spelling,reads,t,before,after) }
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

    pub(super) open spec fn input<M,E>(reads: Seq<read_budget::FileEvent<M,E>>, log: Seq<Event<E>>) -> Input {
        let resolved = log.first() is Absolute;
        let i: int = if resolved { 1 } else { 0 };
        Input {
            resolved, source: reads[1]->Open_0, contents: reads[3]->Closed_1->Observed_1,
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
        *final(remaining) <= *old(remaining), loaded::<I>(relative,spelling@,final(files).events(),final(grammar).events(),
        *old(remaining),*final(remaining),projected(r)),
        r matches Ok((path,words)) ==> child_input(input(final(files).events(),final(grammar).events()),
            relative,spelling@,path@,argv(words@),*old(remaining),*final(remaining)),
))]
pub(super) fn run<I: RegularFiles, G: Grammar<Error = I::Error>>(
    files: &mut I,
    grammar: &mut G,
    spelling: &[u8],
    relative: bool,
    remaining: &mut usize,
) -> Loaded<I::Error> {
    let path = if relative && spelling.first() != Some(&b'/') {
        match grammar.absolute(spelling) {
            Ok(path) => path,
            Err(e) => return Err(at(path_bytes(spelling), LoadError::Resolve(e))),
        }
    } else {
        path_bytes(spelling)
    };
    // regular closes the file before decode. The input buffer drops before prepare.
    let decoded = match read_budget::regular(files, &path, remaining) {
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
