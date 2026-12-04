//! Resolve, read, decode, and prepare one included response file.

use crate::read_budget::{self, RegularFiles};
#[cfg(verus_keep_ghost)]
use {
    crate::{
        quoting::word_bytes as argv,
        trace::{Trace, consume, event, start},
    },
    vstd::prelude::*,
};

pub(super) type Words = Vec<Vec<u8>>;
pub(super) type Loaded<E> = Result<(Vec<u8>, Words), E>;

verus! {
    pub(super) type Argv = Seq<Seq<u8>>;
    pub(super) enum Event<E> {
        Absolute(Seq<u8>, Result<Seq<u8>,E>),
        Decode(Seq<u8>, Result<Argv,E>),
        Prepare(Seq<u8>, Argv, Argv, Result<(),E>),
        Context(Seq<u8>, E, E),
    }

    pub(super) open spec fn projected<E>(r: Loaded<E>) -> Result<(Seq<u8>,Argv),E> {
        match r { Ok((path,words)) => Ok((path@,argv(words@))), Err(e) => Err(e) }
    }

    pub(super) open spec fn absolute_path(path: Seq<u8>) -> bool {
        path.len() > 0 && path[0] == b'/'
    }
}

proof_trait! {
    trait Grammar {
        spec {
            spec fn events(&self) -> Seq<Event<Self::Error>>;
            spec fn contextual(path: Seq<u8>, source: Self::Error) -> Self::Error;
        }
        type Error;
        fn absolute(&mut self, spelling: &[u8]) -> (r: Result<Vec<u8>,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Absolute(spelling@,
                match r { Ok(path) => Ok(path@), Err(e) => Err(e) })),
                r matches Ok(path) ==> absolute_path(path@),
        }
        fn decode(&mut self, bytes: &[u8]) -> (r: Result<Words,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Decode(bytes@,
                match r { Ok(words) => Ok(argv(words@)), Err(e) => Err(e) })),
        }
        fn prepare(&mut self, path: &[u8], words: &mut [Vec<u8>]) -> (r: Result<(),Self::Error>) {
            ensures final(words).len() == old(words).len(),
                final(self).events() == old(self).events().push(Event::Prepare(path@, argv(old(words)@), argv(final(words)@), r)),
        }
        fn context(&mut self, path: &[u8], error: Self::Error) -> (e: Self::Error) {
            ensures e == Self::contextual(path@,error), final(self).events() == old(self).events().push(Event::Context(path@,error,e)),
        }
    }
}

verus! {
    pub(super) type LoadTrace<E> = Trace<Event<E>,E,(Seq<u8>,Argv)>;

    pub(super) open spec fn reported<G: Grammar>(t: LoadTrace<G::Error>, path: Seq<u8>, source: G::Error) -> bool {
        let error = G::contextual(path,source);
        t.events.len() == 1 && event(t) == Event::Context(path,source,error) && t.result == Err(error)
    }

    pub(super) open spec fn parsed<I: RegularFiles, G: Grammar<Error = I::Error>>(path: Seq<u8>,
        reads: Seq<read_budget::FileEvent<I::Metadata,I::Error>>, t: LoadTrace<I::Error>, before: usize, after: usize) -> bool {
        match event(t) {
            Event::Context(_, e, _) => reported::<G>(t,path,e) && read_budget::read_result::<I>(reads,path,before,after,Err(e)),
            Event::Decode(input, decision) => read_budget::read_result::<I>(reads,path,before,after,Ok(input)) &&
                consume(t, |t| match decision {
                    Err(e) => reported::<G>(t,path,e),
                    Ok(words) => event(t) matches Event::Prepare(source,original,prepared,outcome) &&
                        source == path && original == words && prepared.len() == original.len() &&
                        consume(t, |t| match outcome {
                            Err(e) => reported::<G>(t,path,e), Ok(()) => crate::trace::end(t,Ok((source,prepared))),
                        }),
                }),
            _ => false,
        }
    }

    pub(super) open spec fn loaded<I: RegularFiles, G: Grammar<Error = I::Error>>(relative: bool, spelling: Seq<u8>,
        reads: Seq<read_budget::FileEvent<I::Metadata,I::Error>>, log: Seq<Event<I::Error>>,
        before: usize, after: usize, result: Result<(Seq<u8>,Argv),I::Error>) -> bool {
        let t = start(log,result);
        if relative && !absolute_path(spelling) {
            event(t) matches Event::Absolute(s,r) && s == spelling && consume(t, |t| match r {
                Err(e) => reads.len() == 0 && before == after && reported::<G>(t,spelling,e),
                Ok(path) => absolute_path(path) && parsed::<I,G>(path,reads,t,before,after),
            })
        } else { parsed::<I,G>(spelling,reads,t,before,after) }
    }
}

verus! {
    /// Successful primitive observations for one occurrence, including repeated reads
    /// of the same spelling. These are projections of kernel and grammar events.
    pub(super) struct Input {
        pub absolute: Option<Seq<u8>>,
        pub opened: Seq<u8>,
        pub handle: int,
        pub observed_handle: int,
        pub measured: u64,
        pub contents: Seq<u8>,
        pub decode_input: Seq<u8>,
        pub decoded: Argv,
        pub source: Seq<u8>,
        pub prepare_input: Argv,
        pub prepared: Argv,
    }

    pub(super) open spec fn input<M,E>(relative: bool, spelling: Seq<u8>,
        reads: Seq<read_budget::FileEvent<M,E>>, log: Seq<Event<E>>) -> Input {
        let resolve = relative && !absolute_path(spelling);
        let i: int = if resolve { 1 } else { 0 };
        let closed = reads[3];
        let observed = closed->Closed_1;
        Input {
            absolute: if resolve { Some(log[0]->Absolute_1->Ok_0) } else { None },
            opened: reads[1]->Open_0, handle: reads[1]->Open_1->Ok_0, observed_handle: closed->Closed_0,
            measured: observed->Observed_0, contents: observed->Observed_1,
            decode_input: log[i]->Decode_0, decoded: log[i]->Decode_1->Ok_0,
            source: log[i+1]->Prepare_0, prepare_input: log[i+1]->Prepare_1, prepared: log[i+1]->Prepare_2,
        }
    }

    pub(super) open spec fn child_input(data: Input, relative: bool, spelling: Seq<u8>, path: Seq<u8>,
        words: Argv, before: usize, after: usize) -> bool {
        &&& if relative && !absolute_path(spelling) { data.absolute == Some(path) && absolute_path(path) }
            else { data.absolute is None && path == spelling }
        &&& data.opened == path && data.handle == data.observed_handle
        &&& data.measured == data.contents.len() && after as int + data.measured == before
        &&& data.decode_input == data.contents && data.source == path
        &&& data.prepare_input == data.decoded && data.prepared == words
        &&& words.len() == data.decoded.len()
    }
}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).events().len() == 0, old(grammar).events().len() == 0,
    ensures *final(remaining) <= *old(remaining), loaded::<I,G>(relative,spelling@,final(files).events(),final(grammar).events(),
        *old(remaining),*final(remaining),projected(r)),
        r matches Ok((path,words)) ==> child_input(input(relative,spelling@,final(files).events(),final(grammar).events()),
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
            Err(e) => return Err(grammar.context(spelling, e)),
        }
    } else {
        let mut path = Vec::new();
        path.extend_from_slice(spelling);
        proof! { assert(path@ =~= spelling@); }
        path
    };
    // regular closes the file before decode. The input buffer drops before prepare.
    let decoded = match read_budget::regular(files, &path, remaining) {
        Ok(bytes) => grammar.decode(&bytes),
        Err(e) => Err(e),
    };
    let mut words = match decoded {
        Ok(words) => words,
        Err(e) => return Err(grammar.context(&path, e)),
    };
    if let Err(e) = grammar.prepare(&path, &mut words) {
        return Err(grammar.context(&path, e));
    }
    Ok((path, words))
}
