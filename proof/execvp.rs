//! Contract for the linked libc's search and image replacement.
use crate::inheritance::after_exec;
use crate::native_invocation::{
    Image, InstalledImage, ProcessContext,
    libc::{SIG_DFL, SIG_IGN},
};
use crate::public_values::environment;
use vstd::prelude::*;

verus! {

pub(super) type Bytes = Seq<u8>;
pub(super) type Words = Seq<Bytes>;
pub(super) type Reply = Result<(), i32>;

pub(super) const E2BIG: i32 = 7;
pub(super) const EACCES: i32 = 13;
pub(super) const ENOENT: i32 = 2;
pub(super) const ENOEXEC: i32 = 8;
pub(super) const ENOTDIR: i32 = 20;
pub(super) const ENAMETOOLONG: i32 = 36;
pub(super) const ENODEV: i32 = 19;
pub(super) const ESTALE: i32 = 116;
pub(super) const ETIMEDOUT: i32 = 110;

const NAME_MAX: usize = 255;
const PATH_MAX: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Abi { Gnu, Musl }

pub(super) struct Context {
    pub(super) process: ProcessContext,
    pub(super) ready: Image,
    pub(super) envp: usize,
    pub(super) environment: Words,
}

pub(super) enum Origin { Command, Shell }

pub(super) struct Call {
    pub(super) origin: Origin,
    pub(super) path: Bytes,
    pub(super) args: Words,
    pub(super) context: Context,
    pub(super) result: Result<InstalledImage, i32>,
}

pub(super) open spec fn installed_pipe(handler:usize) -> usize {
    if handler == SIG_IGN { SIG_IGN } else { SIG_DFL }
}

impl Call {
    pub(super) open spec fn reply(self) -> Reply {
        match self.result { Ok(_) => Ok(()), Err(e) => Err(e) }
    }

    pub(super) open spec fn image_agrees(self) -> bool {
        match self.result {
            Err(_) => true,
            Ok(image) => {
                &&& image.0 == self.path
                &&& image.1.map_values(|word: Vec<u8>| word@) == self.args
                &&& image.2.map_values(|word: Vec<u8>| word@) == self.context.environment
                &&& image.4 == installed_pipe(self.context.ready.1)
                &&& image.5 == self.context.process
                &&& forall|fd: u32| #[trigger] after_exec(fd,self.context.ready.0)
                    == if image.3.contains_key(fd) { Some(image.3[fd]) } else { None }
            },
        }
    }
}

pub(super) open spec fn argv_words(words: &[Vec<u8>]) -> Words {
    words@.map_values(|word: Vec<u8>| word@)
}

pub(super) open spec fn remaining_args(words: Words) -> Words {
    if words.len() > 0 { words.skip(1) } else { Seq::empty() }
}

// One kernel execve history, including calls that return an error.
pub(super) trait Observed {
    spec fn native_calls(&self) -> Seq<Call>;
}

spec fn colon_at(path: Bytes, p: int, z: int) -> bool {
    p <= z <= path.len() && (z == path.len() || path[z] == b':')
    && forall|i: int| p <= i < z ==> path[i] != b':'
}

spec fn delimiter(path: Bytes, p: int) -> int {
    choose|z: int| colon_at(path,p,z)
}

spec fn subsequent(path: Bytes,z: int) -> Option<int> {
    if z == path.len() { None } else { Some(z + 1) }
}

spec fn min_value(a: int,b: int) -> int {
    if a <= b { a } else { b }
}

spec fn buffer_path_len(path: Bytes) -> int {
    min_value(path.len() as int, PATH_MAX as int - 1) + 1
}

spec fn supported(abi: Abi, path: Bytes, file: Bytes, cutoff: usize) -> bool {
    file.len() <= NAME_MAX
    && (abi == Abi::Musl || buffer_path_len(path) + file.len() + 2 <= cutoff)
}

spec fn spelling(path: Bytes,file: Bytes,p: int,z: int) -> Bytes {
    if p == z { file } else { path.subrange(p,z) + seq![b'/'] + file }
}

struct Position { pathname: Option<Bytes>, next: Option<int> }

#[verifier::opaque]
spec fn position(abi: Abi,path: Bytes,file: Bytes,p: int) -> Position {
    let z = delimiter(path,p);
    if z - p < buffer_path_len(path) {
        Position { pathname: Some(spelling(path,file,p,z)), next: subsequent(path,z) }
    } else {
        Position {
            pathname: None,
            next: if z == path.len() { None } else { Some(if abi is Gnu { z } else { z + 1 }) },
        }
    }
}

pub(super) open spec fn continues(abi: Abi, e: i32) -> bool {
    e == EACCES || e == ENOENT || e == ENOTDIR
    || (abi is Gnu && (e == ESTALE || e == ENAMETOOLONG || e == ENODEV || e == ETIMEDOUT))
}

spec fn direct(call: Call, file: Bytes, words: Words, context: Context) -> bool {
    call.path == file && call.args == words && call.context == context
}

spec fn trial(
    abi: Abi, file: Bytes, words: Words, context: Context, calls: Seq<Call>, result: Reply,
) -> bool {
    &&& calls.len() > 0
    &&& calls[0].origin == Origin::Command && calls[0].image_agrees()
    &&& direct(calls[0],file,words,context)
    &&& if abi is Gnu && calls[0].reply() == Err(ENOEXEC) {
        if words.len() >= i32::MAX {
            calls.len() == 1 && result == Err(E2BIG)
        } else {
            calls.len() == 2
            && calls[1].origin == Origin::Shell && calls[1].image_agrees()
            && direct(calls[1],b"/bin/sh"@,seq![b"/bin/sh"@,file] + remaining_args(words),context)
            && result == calls[1].reply()
        }
    } else {
        calls.len() == 1 && result == calls[0].reply()
    }
}

struct Visit {
    position: int,
    from: int,
    to: int,
    reply: Option<Reply>,
}

spec fn flowing(abi: Abi, reply: Option<Reply>) -> bool {
    match reply {
        None => true,
        Some(Err(e)) => continues(abi,e),
        Some(Ok(())) => false,
    }
}

spec fn visit_at(
    abi: Abi,path: Bytes,file: Bytes,argv: Words,context: Context,
    steps: Seq<Visit>,calls: Seq<Call>,i: int,
) -> bool {
    let step = steps[i];
    let at = position(abi,path,file,step.position);
    &&& 0 <= step.from <= step.to <= calls.len()
    &&& 0 <= step.position <= path.len()
    &&& if i == 0 {
        step.position == 0 && step.from == 0
    } else {
        step.from == steps[i - 1].to
        && flowing(abi,steps[i - 1].reply)
        && position(abi,path,file,steps[i - 1].position).next == Some(step.position)
    }
    &&& match (at.pathname,step.reply) {
        (None,None) => step.from == step.to,
        (Some(candidate),Some(reply)) =>
            trial(abi,candidate,argv,context,calls.subrange(step.from,step.to),reply),
        _ => false,
    }
}

#[verifier::opaque]
spec fn visits(
    abi: Abi,path: Bytes,file: Bytes,argv: Words,context: Context,
    steps: Seq<Visit>,calls: Seq<Call>,
) -> bool {
    forall|i: int| 0 <= i < steps.len() ==>
        #[trigger] visit_at(abi,path,file,argv,context,steps,calls,i)
}

spec fn denied(steps: Seq<Visit>) -> bool {
    exists|i: int| 0 <= i < steps.len() && #[trigger] steps[i].reply == Some(Err(EACCES))
}

spec fn last_errno(steps: Seq<Visit>,initial: i32) -> i32
    decreases steps.len(),
{
    if steps.len() == 0 { initial } else {
        match steps.last().reply {
            Some(Err(error)) => error,
            _ => last_errno(steps.drop_last(),initial),
        }
    }
}

spec fn end_cursor(abi: Abi,path: Bytes,file: Bytes,steps: Seq<Visit>) -> Option<int> {
    if steps.len() == 0 { Some(0) } else { position(abi,path,file,steps.last().position).next }
}

spec fn covered(steps: Seq<Visit>, calls: Seq<Call>) -> bool {
    if steps.len() == 0 { calls.len() == 0 } else { steps.last().to == calls.len() }
}

// A completed trace visits consecutive positions until an image transfers,
// a noncontinuing error arrives, or all eligible positions are exhausted.
#[verifier::opaque]
spec fn search_report(
    abi: Abi,path: Bytes,file: Bytes,argv: Words,context: Context,
    calls: Seq<Call>,initial: i32,result: Reply,
) -> bool {
    exists|steps: Seq<Visit>|
        #[trigger] visits(abi,path,file,argv,context,steps,calls) && covered(steps,calls)
        && steps.len() > 0
        && if flowing(abi,steps.last().reply) {
            end_cursor(abi,path,file,steps) is None
            && result == Err(if denied(steps) { EACCES } else { last_errno(steps,initial) })
        } else {
            steps.last().reply == Some(result)
        }
}

spec fn default_path(abi: Abi) -> Bytes {
    match abi {
        Abi::Gnu => b"/run/current-system/sw/bin:/bin:/usr/bin:/nix/var/nix/profiles/default/bin"@,
        Abi::Musl => b"/usr/local/bin:/bin:/usr/bin"@,
    }
}

spec fn starting_errno(abi: Abi,incoming: i32) -> i32 {
    if abi is Musl { ENOENT } else { incoming }
}

pub(super) closed spec fn lookup_report(
    abi: Abi, path: Option<Bytes>, file: Bytes, argv: Words, context: Context, cutoff: usize,
    incoming: i32, calls: Seq<Call>, r: Reply,
) -> bool {
    let path = path.unwrap_or(default_path(abi));
    if file.len() == 0 {
        calls.len() == 0 && r == Err(ENOENT)
    } else if file.contains(b'/') {
        trial(abi,file,argv,context,calls,r)
    } else if !supported(abi,path,file,cutoff) {
        calls.len() == 0 && r == Err(ENAMETOOLONG)
    } else {
        search_report(abi,path,file,argv,context,calls,starting_errno(abi,incoming),r)
    }
}

pub(super) open spec fn stack_limit(bytes: usize) -> usize {
    let quarter = bytes / 4;
    if quarter == 0 || quarter >= 65536 { 65536 } else { quarter }
}

pub(super) open spec fn live_arguments(file: Bytes, argv: Words) -> bool {
    !file.contains(0) && argv.all(|arg: Bytes| !arg.contains(0))
}

pub(super) proof fn transferred(
    abi: Abi,path: Option<Bytes>,file: Bytes,argv: Words,context: Context,cutoff: usize,
    incoming: i32,calls: Seq<Call>,
)
    requires lookup_report(abi,path,file,argv,context,cutoff,incoming,calls,Ok(())),
    ensures
        calls.len() > 0, calls.last().result is Ok, calls.last().context == context,
        calls.last().image_agrees(),
        match calls.last().origin {
            Origin::Command => calls.last().args == argv,
            Origin::Shell => abi is Gnu && calls.len() >= 2
                && calls.last().path == b"/bin/sh"@
                && calls.last().args == seq![b"/bin/sh"@, calls[calls.len() - 2].path] + remaining_args(argv)
                && calls[calls.len() - 2].reply() == Err(ENOEXEC),
        },
{
    if file.contains(b'/') {
        assert(trial(abi,file,argv,context,calls,Ok(())));
    } else {
        let actual = path.unwrap_or(default_path(abi));
        let initial = starting_errno(abi,incoming);
        reveal(search_report);
        let steps = choose|steps: Seq<Visit>|
            #[trigger] visits(abi,actual,file,argv,context,steps,calls) && covered(steps,calls)
            && steps.len() > 0
            && if flowing(abi,steps.last().reply) {
                end_cursor(abi,actual,file,steps) is None
                && Ok(()) == Err(if denied(steps) { EACCES } else { last_errno(steps,initial) })
            } else {
                steps.last().reply == Some(Ok(()))
            };
        let i = steps.len() - 1;
        reveal(visits);
        assert(visit_at(abi,actual,file,argv,context,steps,calls,i));
        let step = steps.last();
        let at = position(abi,actual,file,step.position);
        let candidate = at.pathname.unwrap();
        let tail = calls.subrange(step.from,step.to);
        assert(trial(abi,candidate,argv,context,tail,Ok(())));
        assert(calls.last() == tail.last());
        if tail.last().origin is Shell {
            assert(tail.len() == 2);
            assert(calls[calls.len() - 2] == tail[0]);
        }
    }
}

pub(super) struct Source {
    pub(super) abi: Abi,
    pub(super) path: Option<Vec<u8>>,
    pub(super) stackblock_bytes: usize,
    pub(super) errno: i32,
}

impl Source {
    pub(super) open spec fn observed_path(&self) -> Option<Bytes> {
        match self.path { Some(path) => Some(path@), None => None }
    }

    pub(super) open spec fn live(&self, context: Context) -> bool {
        let rows = if context.envp == 0 { None } else {
            Some(context.environment.map_values(|row: Bytes| row.push(0)))
        };
        self.observed_path() == environment::lookup(rows,b"PATH"@)
    }

    pub(super) open spec fn report(
        &self,file: Bytes,argv: Words,context: Context,calls: Seq<Call>,result: Reply,
    ) -> bool {
        lookup_report(self.abi,self.observed_path(),
            file,argv,context,stack_limit(self.stackblock_bytes),self.errno,calls,result)
    }

    pub(super) proof fn literal_musl(
        &self,file: Bytes,argv: Words,context: Context,calls: Seq<Call>,result: Reply,
    )
        requires self.abi is Musl, file.contains(b'/'), self.report(file,argv,context,calls,result),
        ensures calls.len() == 1, calls[0].origin is Command, calls[0].path == file,
            calls[0].args == argv, calls[0].context == context,
            calls[0].image_agrees(), calls[0].reply() == result,
    {
        assert(trial(self.abi,file,argv,context,calls,result));
    }
}

} // verus!
