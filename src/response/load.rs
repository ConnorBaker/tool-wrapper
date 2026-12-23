//! Resolve, read, decode, and prepare one included response file.

#[cfg(not(verus_keep_ghost))]
use super::Syntax;
#[cfg(verus_keep_ghost)]
pub(super) use crate::path_coordinates::rooted as absolute_path;
use crate::read_budget;
#[cfg(verus_keep_ghost)]
use crate::response_walker::{GrammarCall, Syntax, permitted};
use std::{ffi::OsStr, io, os::unix::ffi::OsStrExt, path::Path};
#[cfg(verus_keep_ghost)]
use {
    crate::{
        native_direct_output::PathIo, quoting::word_bytes as argv, response_open::RegularInput,
    },
    vstd::prelude::*,
};

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires relative ==> (source matches Some(path) ==> absolute_path(path@)),
    ensures match result { Some(base) => Some(base@), None => None }
        == crate::paths::directory(relative,crate::response_walker::spelling(source)),
        result matches Some(base) ==> absolute_path(base@),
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

    pub(super) type Report = Result<(Seq<u8>,Argv),(Seq<u8>,LoadError)>;

    pub(super) open spec fn projected(r: Loaded) -> Report {
        match r { Ok((path,words)) => Ok((path@,argv(words@))), Err(error) => Err((error.path@,error.source)) }
    }

    /// One read that reached preparation. A failed call may have changed the words.
    pub(super) struct Input {
        pub source: Seq<u8>,
        pub contents: Seq<u8>,
        pub decoded: Argv,
        pub prepared: Argv,
    }

    // The error or success supplies the terminal answer. Keep just the call
    // arguments and the actual words left behind, even on failed preparation.
    pub(super) enum Parser {
        Idle,
        Decode(Seq<u8>),
        Prepare(Input),
    }

    pub(super) struct Receipt {
        pub samples: DirectorySamples,
        pub parser: Parser,
    }

    impl Receipt {
        pub(super) open spec fn empty() -> Self {
            Self { samples: Seq::empty(), parser: Parser::Idle }
        }

        pub(super) open spec fn bytes(self) -> Option<Seq<u8>> {
            match self.parser {
                Parser::Idle => None,
                Parser::Decode(bytes) => Some(bytes),
                Parser::Prepare(data) => Some(data.contents),
            }
        }
    }

    pub(super) open spec fn loaded<N:PathIo,S:Syntax>(grammar:&S, spelling: Seq<u8>,
        reads:&RegularInput<N>, log:Receipt, before:usize, after:usize, result:Report) -> bool {
        let relative = S::FILE_RELATIVE && !absolute_path(spelling);
        let path = match result { Ok((p,_)) => p, Err((p,_)) => p };
        if let Err((_,LoadError::Resolve(e))) = result {
            &&& relative && spelling==path && crate::unix_path::absolute_reply(spelling,log.samples,Err(e))
            &&& reads.unused() && before==after && log.parser is Idle
        } else {
            &&& if relative { spelling.len()>0 && crate::unix_path::absolute_reply(spelling,log.samples,Ok(path)) }
                else { spelling==path && log.samples.len()==0 }
            &&& match log.parser {
                Parser::Idle => result matches Err((_,LoadError::Read(e)))
                    && read_budget::read_result(reads,path,before,after,Err(e)),
                Parser::Decode(bytes) => result matches Err((_,LoadError::Decode(e)))
                    && read_budget::read_result(reads,path,before,after,Ok(bytes))
                    && permitted(grammar,GrammarCall::Decode(bytes,Err(e))),
                Parser::Prepare(data) => {
                    &&& read_budget::read_result(reads,path,before,after,Ok(data.contents))
                    &&& data.source==path
                    &&& permitted(grammar,GrammarCall::Decode(data.contents,Ok(data.decoded)))
                    &&& data.decoded.len()==data.prepared.len()
                    &&& match result {
                        Ok((_,words)) => words==data.prepared && permitted(grammar,
                            GrammarCall::Prepare(path,data.decoded,data.prepared,None)),
                        Err((_,error)) => error matches LoadError::Prepare(e) && permitted(grammar,
                            GrammarCall::Prepare(path,data.decoded,data.prepared,Some(e))),
                    }
                },
            }
        }
    }

    pub(super) open spec fn opened(data: Input, relative: bool, spelling: Seq<u8>) -> bool {
        if relative && !absolute_path(spelling) { absolute_path(data.source) } else { data.source == spelling }
    }

    pub(super) open spec fn child_input(data: Input, relative: bool, spelling: Seq<u8>, path: Seq<u8>,
        words: Argv, before: usize, after: usize) -> bool {
        &&& opened(data,relative,spelling) && data.source == path
        &&& after as int + data.contents.len() == before
        &&& data.prepared == words && words.len() == data.decoded.len()
    }

}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).unused(), old(log)@ == Receipt::empty(),
    ensures final(files).origin()==old(files).origin(),
        final(files).restored(), final(files).stream_bound(),
        *final(remaining) <= *old(remaining), loaded(grammar,spelling@,final(files),final(log)@,
        *old(remaining),*final(remaining),projected(r)),
))]
pub(super) fn run<G: Syntax, #[cfg(verus_keep_ghost)] N: PathIo>(
    #[cfg(verus_keep_ghost)] files: &mut RegularInput<N>,
    #[cfg(verus_keep_ghost)] log: &mut Ghost<Receipt>,
    grammar: &G,
    spelling: &[u8],
    remaining: &mut usize,
) -> Loaded {
    let path = if G::FILE_RELATIVE && spelling.first() != Some(&b'/') {
        #[cfg(verus_keep_ghost)]
        let mut samples = verus_exec_expr!(Ghost(Seq::empty()));
        let resolved = crate::unix_path::absolute_bytes(
            spelling,
            #[cfg(verus_keep_ghost)]
            &mut samples,
        );
        proof! {
            let expected = crate::path_coordinates::resolved_bytes(spelling@,samples@)->Some_0;
            crate::path_coordinates::resolution_samples(spelling@,samples@,expected);
            *log = Ghost(Receipt { samples:samples@, ..log@ });
        }
        match resolved {
            Ok(path) => path,
            Err(e) => return Err(at(path_bytes(spelling), LoadError::Resolve(e))),
        }
    } else {
        path_bytes(spelling)
    };
    // regular closes the file before decode. The input buffer drops before prepare.
    let decoded = match with_actor!(files, read_budget::regular(&path, remaining)) {
        Ok(bytes) => {
            let decoded = grammar.decode(&bytes);
            proof! {
                *log = Ghost(Receipt { parser:Parser::Decode(bytes@), ..log@ });
            }
            decoded
        }
        Err(e) => return Err(at(path, LoadError::Read(e))),
    };
    let mut words = match decoded {
        Ok(words) => words,
        Err(e) => return Err(at(path, LoadError::Decode(e))),
    };
    let source = OsStr::from_bytes(&path);
    proof! { crate::std_os_str::borrowed_argument(source); }
    proof_decl! { let ghost original = argv(words@); }
    let prepared = grammar.prepare_file(Path::new(source), &mut words);
    proof! {
        let data = Input { source:path@,
            contents:log@.parser->Decode_0, decoded:original, prepared:argv(words@) };
        *log = Ghost(Receipt { parser:Parser::Prepare(data), ..log@ });
    }
    if let Err(e) = prepared {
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
