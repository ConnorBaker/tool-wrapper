//! The pinned libc searches one caller context and only transfers through execve.
use crate::inheritance::after_exec;
use crate::native_invocation::{
    Image, InstalledImage, ProcessContext,
    libc::{SIG_DFL, SIG_IGN},
};
use crate::public_values::environment;
use vstd::{prelude::*, slice::slice_subrange};

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("PINNED_EXECVP"), "/", $name, ".rs"))
    };
}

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

pub(super) enum ArgumentArray<'a> {
    Original(&'a [Vec<u8>]),
    Script(&'a [u8], &'a [Vec<u8>]),
}

pub(super) open spec fn argv_words(words: &[Vec<u8>]) -> Words {
    words@.map_values(|word: Vec<u8>| word@)
}

pub(super) open spec fn remaining_args(words: Words) -> Words {
    if words.len() > 0 { words.skip(1) } else { Seq::empty() }
}

impl ArgumentArray<'_> {
    pub(super) open spec fn origin(self) -> Origin {
        match self { Self::Original(_) => Origin::Command, Self::Script(_,_) => Origin::Shell }
    }

    pub(super) closed spec fn bytes(self) -> Words {
        match self {
            Self::Original(words) => argv_words(words),
            Self::Script(file,words) => seq![b"/bin/sh"@,file@] + remaining_args(argv_words(words)),
        }
    }
}

// One kernel execve history, including calls that return an error.
pub(super) trait Observed {
    spec fn native_calls(&self) -> Seq<Call>;
}

pub(super) trait Linux {
    type Frame;
    spec fn exec_frame(&self) -> Self::Frame;
    spec fn exec_context(&self) -> Context;
    spec fn exec_calls(&self) -> Seq<Call>;
    // A successful transfer is a terminal abstract outcome. On a return
    // Linux preserves this context and sets the caller's errno to the reply.
    fn execve(&mut self, path: &[u8], args: ArgumentArray<'_>) -> (r: Reply)
        ensures final(self).exec_context() == old(self).exec_context(),
            final(self).exec_frame() == old(self).exec_frame(), ({
            let call = final(self).exec_calls().last();
            &&& final(self).exec_calls() == old(self).exec_calls().push(call)
            &&& call.origin == args.origin()
            &&& call.path == path@ && call.args == args.bytes()
            &&& call.context == old(self).exec_context()
            &&& call.reply() == r && call.image_agrees()
        });
}

spec fn colon_at(path: Bytes, p: int, z: int) -> bool {
    p <= z <= path.len() && (z == path.len() || path[z] == b':')
    && forall|i: int| p <= i < z ==> path[i] != b':'
}

spec fn delimiter(path: Bytes, p: int) -> int {
    choose|z: int| colon_at(path,p,z)
}

proof fn first_colon(path: Bytes,p: int,z: int)
    requires colon_at(path,p,z),
    ensures delimiter(path,p) == z,
{
    let first = delimiter(path,p);
    assert(colon_at(path,p,first));
    if first < z { assert(path[first] == b':'); }
    if z < first { assert(path[z] == b':'); }
}

fn colon(path: &[u8], p: usize) -> (z: usize)
    requires p <= path.len(),
    ensures colon_at(path@,p as int,z as int), z == delimiter(path@,p as int),
{
    let mut z = p;
    while z < path.len()
        invariant p <= z <= path.len(), forall|i: int| p <= i < z ==> path@[i] != b':',
        decreases path.len() - z,
    {
        if path[z] == b':' {
            proof {
                assert(colon_at(path@,p as int,z as int));
                first_colon(path@,p as int,z as int);
            }
            return z;
        }
        z += 1;
    }
    proof { first_colon(path@,p as int,z as int); }
    z
}

spec fn math_index(value: Option<usize>) -> Option<int> {
    match value { Some(n) => Some(n as int), None => None }
}

spec fn subsequent(path: Bytes,z: int) -> Option<int> {
    if z == path.len() { None } else { Some(z + 1) }
}

fn after_colon(path: &[u8], z: usize) -> (next: Option<usize>)
    requires z <= path.len(),
    ensures math_index(next) == subsequent(path@,z as int),
{ pinned!("musl-next") }

spec fn min_value(a: int,b: int) -> int {
    if a <= b { a } else { b }
}

fn min(a: usize,b: usize) -> (n: usize)
    ensures n == min_value(a as int,b as int),
{ if a <= b { a } else { b } }

spec fn buffer_path_len(path: Bytes) -> int {
    min_value(path.len() as int, PATH_MAX as int - 1) + 1
}

spec fn supported(abi: Abi, path: Bytes, file: Bytes, cutoff: usize) -> bool {
    file.len() <= NAME_MAX
    && (abi == Abi::Musl || buffer_path_len(path) + file.len() + 2 <= cutoff)
}

fn admit(abi: Abi,path: &[u8],file: &[u8],cutoff: usize) -> (r: Result<usize,i32>)
    ensures r == if supported(abi,path@,file@,cutoff) {
        Ok(buffer_path_len(path@) as usize)
    } else { Err(ENAMETOOLONG) },
{
    match abi {
        Abi::Gnu => pinned!("gnu-admit"),
        Abi::Musl => pinned!("musl-admit"),
    }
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

enum Step {
    Skip(Option<usize>),
    Try(Vec<u8>, Option<usize>),
}

impl Step {
    spec fn view(self) -> Position {
        match self {
            Self::Skip(next) => Position { pathname: None, next: math_index(next) },
            Self::Try(path,next) => Position { pathname: Some(path@), next: math_index(next) },
        }
    }
}

fn candidate(path: &[u8], file: &[u8],p: usize,z: usize) -> (r: Step)
    requires p <= z <= path.len(), z - p < PATH_MAX, file.len() <= NAME_MAX,
    ensures r.view() == (Position { pathname: Some(spelling(path@,file@,p as int,z as int)),
        next: subsequent(path@,z as int) }),
{
    let mut value = Vec::new();
    if p < z {
        value.extend_from_slice(slice_subrange(path,p,z));
        value.push(b'/');
    }
    value.extend_from_slice(file);
    proof { assert(value@ =~= spelling(path@,file@,p as int,z as int)); }
    Step::Try(value,after_colon(path,z))
}

fn next(abi: Abi,path: &[u8],file: &[u8],p: usize,bound: usize) -> (r: Step)
    requires p <= path.len(), bound == buffer_path_len(path@), file.len() <= NAME_MAX,
    ensures
        r.view() == position(abi,path@,file@,p as int),
        r.view().next matches Some(n) ==> p < n <= path.len(),
{
    proof { reveal(position); }
    match abi {
        Abi::Gnu => pinned!("gnu-position"),
        Abi::Musl => pinned!("musl-position"),
    }
}

pub(super) open spec fn continues(abi: Abi, e: i32) -> bool {
    e == EACCES || e == ENOENT || e == ENOTDIR
    || (abi is Gnu && (e == ESTALE || e == ENAMETOOLONG || e == ENODEV || e == ETIMEDOUT))
}

fn retry(abi: Abi,error: i32) -> (r: bool)
    ensures r == continues(abi,error),
{
    match abi {
        Abi::Gnu => pinned!("gnu-continue"),
        Abi::Musl => pinned!("musl-continue"),
    }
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

fn run_trial<K: Linux>(io: &mut K,abi: Abi,file: &[u8],argv: &[Vec<u8>]) -> (r: Reply)
    ensures final(io).exec_context() == old(io).exec_context(),
        final(io).exec_frame() == old(io).exec_frame(),
        old(io).exec_calls().is_prefix_of(final(io).exec_calls()),
        trial(abi,file@,argv_words(argv),old(io).exec_context(),
            final(io).exec_calls().skip(old(io).exec_calls().len() as int),r),
{
    let ghost entry = io.exec_calls();
    let ghost context = io.exec_context();
    let r = io.execve(file,ArgumentArray::Original(argv));
    let ghost original = io.exec_calls().last();
    proof {
        assert(argv_words(argv).len() == argv.len());
        assert(original.origin is Command && direct(original,file@,argv_words(argv),context));
        assert(original.reply() == r && original.image_agrees());
        assert(io.exec_calls().skip(entry.len() as int) =~= seq![original]);
    }
    if matches!(abi, Abi::Gnu) && r == Err(ENOEXEC) {
        let argc = argv.len();
        proof { assert(abi is Gnu); }
        pinned!("gnu-shell-limit");
        proof { assert(argv_words(argv).len() < i32::MAX); }
        let shell = io.execve(b"/bin/sh",ArgumentArray::Script(file,argv));
        proof {
            let last = io.exec_calls().last();
            assert(last.origin is Shell && direct(last,b"/bin/sh"@,
                seq![b"/bin/sh"@,file@] + remaining_args(argv_words(argv)),context));
            assert(last.reply() == shell && last.image_agrees());
            assert(io.exec_calls().skip(entry.len() as int) =~= seq![original,last]);
            assert(trial(abi,file@,argv_words(argv),context,io.exec_calls().skip(entry.len() as int),shell));
        }
        shell
    } else {
        proof { assert(trial(abi,file@,argv_words(argv),context,seq![original],r)); }
        r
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

spec fn continuing(abi: Abi,steps: Seq<Visit>) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> flowing(abi,#[trigger] steps[i].reply)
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

proof fn remember(abi: Abi, steps: Seq<Visit>, step: Visit, initial: i32)
    ensures
        last_errno(steps.push(step),initial) == match step.reply {
            Some(Err(e)) => e, _ => last_errno(steps,initial),
        },
        denied(steps.push(step)) == (denied(steps) || step.reply == Some(Err(EACCES))),
        continuing(abi,steps) && flowing(abi,step.reply) ==> continuing(abi,steps.push(step)),
{
    let next = steps.push(step);
    assert(next.drop_last() =~= steps);
    if denied(steps) {
        let i = choose|i: int| 0 <= i < steps.len() && #[trigger] steps[i].reply == Some(Err(EACCES));
        assert(next[i].reply == Some(Err(EACCES)));
    }
    if denied(next) {
        let i = choose|i: int| 0 <= i < next.len() && #[trigger] next[i].reply == Some(Err(EACCES));
        if i < steps.len() { assert(steps[i].reply == Some(Err(EACCES))); }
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

#[verifier::spinoff_prover]
proof fn finish(
    abi: Abi,path: Bytes,file: Bytes,argv: Words,context: Context,
    calls: Seq<Call>,steps: Seq<Visit>,initial: i32,result: Reply,
)
    requires visits(abi,path,file,argv,context,steps,calls), covered(steps,calls),
        steps.len() > 0,
        if flowing(abi,steps.last().reply) {
            end_cursor(abi,path,file,steps) is None
            && result == Err(if denied(steps) { EACCES } else { last_errno(steps,initial) })
        } else {
            steps.last().reply == Some(result)
        },
    ensures search_report(abi,path,file,argv,context,calls,initial,result),
{ reveal(search_report); }

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn record(
    abi: Abi,path: Bytes,file: Bytes,argv: Words,context: Context,
    steps: Seq<Visit>,before: Seq<Call>,after: Seq<Call>,step: Visit,
)
    requires
        visits(abi,path,file,argv,context,steps,before), covered(steps,before),
        continuing(abi,steps), before.is_prefix_of(after),
        step.from == before.len(), step.to == after.len(),
        end_cursor(abi,path,file,steps) == Some(step.position), 0 <= step.position <= path.len(),
        match (position(abi,path,file,step.position).pathname,step.reply) {
            (None,None) => step.from == step.to,
            (Some(candidate),Some(reply)) =>
                trial(abi,candidate,argv,context,after.skip(step.from),reply),
            _ => false,
        },
    ensures visits(abi,path,file,argv,context,steps.push(step),after),
        covered(steps.push(step),after),
{
    reveal(visits);
    let next = steps.push(step);
    assert forall|i: int| 0 <= i < next.len() implies
        #[trigger] visit_at(abi,path,file,argv,context,next,after,i)
    by {
        if i < steps.len() {
            assert(visit_at(abi,path,file,argv,context,steps,before,i));
            assert(next[i] == steps[i]);
            assert(before.subrange(next[i].from,next[i].to)
                =~= after.subrange(next[i].from,next[i].to));
        } else {
            assert(next[i] == step);
            assert(after.subrange(step.from,step.to) =~= after.skip(step.from));
        }
    };
}

fn visit_one<K: Linux>(
    io: &mut K,abi: Abi,path: &[u8],file: &[u8],argv: &[Vec<u8>],p: usize,bound: usize,
) -> (out: (Option<usize>,Option<Reply>))
    requires p <= path.len(), bound == buffer_path_len(path@), file.len() <= NAME_MAX,
    ensures
        final(io).exec_context() == old(io).exec_context(),
        final(io).exec_frame() == old(io).exec_frame(),
        old(io).exec_calls().is_prefix_of(final(io).exec_calls()),
        math_index(out.0) == position(abi,path@,file@,p as int).next,
        out.0 matches Some(n) ==> p < n <= path.len(),
        match (position(abi,path@,file@,p as int).pathname,out.1) {
            (None,None) => final(io).exec_calls() == old(io).exec_calls(),
            (Some(candidate),Some(reply)) =>
                trial(abi,candidate,argv_words(argv),old(io).exec_context(),
                    final(io).exec_calls().skip(old(io).exec_calls().len() as int),reply),
            _ => false,
        },
{
    match next(abi,path,file,p,bound) {
        Step::Skip(advance) => (advance,None),
        Step::Try(candidate,advance) => (advance,Some(run_trial(io,abi,&candidate,argv))),
    }
}

#[verifier::rlimit(15)]
fn search<K: Linux>(
    io: &mut K,abi: Abi,path: &[u8],file: &[u8],argv: &[Vec<u8>],bound: usize,initial: i32,
) -> (r: Reply)
    requires file.len() <= NAME_MAX, bound == buffer_path_len(path@),
    ensures final(io).exec_context() == old(io).exec_context(),
        final(io).exec_frame() == old(io).exec_frame(),
        old(io).exec_calls().is_prefix_of(final(io).exec_calls()),
        search_report(abi,path@,file@,argv_words(argv),old(io).exec_context(),
            final(io).exec_calls().skip(old(io).exec_calls().len() as int),initial,r),
{
    let ghost base = io.exec_calls();
    let ghost context = io.exec_context();
    let ghost mut steps = Seq::<Visit>::empty();
    proof {
        reveal(visits);
        assert(base.skip(base.len() as int) =~= Seq::<Call>::empty());
        assert(visits(abi,path@,file@,argv_words(argv),context,steps,Seq::empty()));
    }
    let mut cursor = Some(0usize);
    let mut last = initial;
    let mut see_denied = false;
    while cursor.is_some()
        invariant
            io.exec_context() == context, context == old(io).exec_context(),
            io.exec_frame() == old(io).exec_frame(),
            base == old(io).exec_calls(), base.is_prefix_of(io.exec_calls()),
            visits(abi,path@,file@,argv_words(argv),context,steps,io.exec_calls().skip(base.len() as int)),
            covered(steps,io.exec_calls().skip(base.len() as int)),
            continuing(abi,steps),
            bound == buffer_path_len(path@), file.len() <= NAME_MAX,
            end_cursor(abi,path@,file@,steps) == math_index(cursor),
            cursor matches Some(q) ==> q <= path.len(),
            last == last_errno(steps,initial), see_denied == denied(steps),
            steps.len() == 0 ==> cursor == Some(0usize),
        decreases match cursor { Some(q) => path.len() - q + 1, None => 0 },
    {
        let p = cursor.unwrap();
        let ghost pre = io.exec_calls().skip(base.len() as int);
        let ghost old_full = io.exec_calls();
        let (advance, reply) = visit_one(io,abi,path,file,argv,p,bound);
        cursor = advance;
        let ghost post = io.exec_calls().skip(base.len() as int);
        proof {
            assert(pre.is_prefix_of(post));
            assert(post.skip(pre.len() as int) =~= io.exec_calls().skip(old_full.len() as int));
            let visit = Visit { position: p as int, from: pre.len() as int, to: post.len() as int, reply };
            record(abi,path@,file@,argv_words(argv),context,steps,pre,post,visit);
            remember(abi,steps,visit,initial);
            steps = steps.push(visit);
        }
        if let Some(r) = reply {
            match r {
                Err(e) if retry(abi,e) => {
                    last = e;
                    if e == EACCES { see_denied = true; }
                }
                _ => {
                    proof {
                        assert(!flowing(abi,steps.last().reply));
                        finish(abi,path@,file@,argv_words(argv),context,post,steps,initial,r);
                    }
                    return r;
                },
            }
        }
        proof {
            assert(flowing(abi,steps.last().reply));
            assert(continuing(abi,steps));
            assert(math_index(cursor) == position(abi,path@,file@,p as int).next);
        }
    }
    let r = Err(if see_denied { EACCES } else { last });
    proof {
        assert(cursor is None);
        assert(steps.len() > 0);
        assert(flowing(abi,steps.last().reply));
        finish(abi,path@,file@,argv_words(argv),context,
            io.exec_calls().skip(base.len() as int),steps,initial,r);
    }
    r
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

fn search_path<'a>(abi: Abi, value: Option<&'a [u8]>) -> (path: &'a [u8])
    ensures path@ == match value { Some(raw) => raw@, None => default_path(abi) },
{
    if let Some(path) = value { path } else {
        match abi {
            Abi::Gnu => b"/run/current-system/sw/bin:/bin:/usr/bin:/nix/var/nix/profiles/default/bin",
            Abi::Musl => b"/usr/local/bin:/bin:/usr/bin",
        }
    }
}

pub(super) fn execvp<K: Linux>(
    io: &mut K,abi: Abi,path: Option<&[u8]>,file: &[u8],argv: &[Vec<u8>],cutoff: usize,incoming: i32,
) -> (r: Reply)
    ensures final(io).exec_context() == old(io).exec_context(),
        final(io).exec_frame() == old(io).exec_frame(),
        old(io).exec_calls().is_prefix_of(final(io).exec_calls()),
        lookup_report(abi,match path { Some(raw) => Some(raw@), None => None },
            file@,argv_words(argv),old(io).exec_context(),cutoff,incoming,
            final(io).exec_calls().skip(old(io).exec_calls().len() as int),r),
{
    if file.len() == 0 {
        return Err(ENOENT);
    }
    if file.contains(&b'/') {
        return run_trial(io,abi,file,argv);
    }

    let path = search_path(abi,path);
    let bound = admit(abi,path,file,cutoff)?;
    let initial = match abi { Abi::Musl => ENOENT, Abi::Gnu => incoming };
    proof { assert(supported(abi,path@,file@,cutoff)); }
    search(io,abi,path,file,argv,bound,initial)
}

pub(super) open spec fn raw_rows(rows: Option<&[&[u8]]>) -> environment::Rows {
    match rows { Some(rows) => Some(rows.deep_view()), None => None }
}

pub(super) open spec fn raw_context(rows: Option<&[&[u8]]>, context: Context) -> bool {
    match rows {
        Some(raw) => context.envp != 0
            && raw.deep_view().all(|row: Bytes| environment::c_row(row))
            && raw.deep_view().map_values(|row: Bytes| row.drop_last()) == context.environment,
        None => context.envp == 0 && context.environment.len() == 0,
    }
}

pub(super) open spec fn stack_limit(bytes: usize) -> usize {
    let quarter = bytes / 4;
    if quarter == 0 || quarter >= 65536 { 65536 } else { quarter }
}

fn allocation_cutoff(stackblock_bytes: usize) -> (cutoff: usize)
    ensures cutoff == stack_limit(stackblock_bytes),
{
    let quarter = stackblock_bytes / 4;
    let thread_stack_pages = if quarter == 0 { 65536 * 4 } else { quarter };
    pinned!("gnu-cutoff")
}

pub(super) open spec fn live_arguments(file: Bytes, argv: Words) -> bool {
    !file.contains(0) && argv.all(|arg: Bytes| !arg.contains(0))
}

pub(super) fn from_environ<K: Linux>(
    io: &mut K,abi: Abi,rows: Option<&[&[u8]]>,file: &[u8],argv: &[Vec<u8>],stackblock_bytes: usize,incoming: i32,
) -> (r: Reply)
    requires raw_context(rows,old(io).exec_context()), live_arguments(file@,argv_words(argv)),
    ensures final(io).exec_context() == old(io).exec_context(),
        final(io).exec_frame() == old(io).exec_frame(),
        old(io).exec_calls().is_prefix_of(final(io).exec_calls()),
        lookup_report(abi,environment::lookup(raw_rows(rows),b"PATH"@),
            file@,argv_words(argv),old(io).exec_context(),stack_limit(stackblock_bytes),incoming,
            final(io).exec_calls().skip(old(io).exec_calls().len() as int),r),
{
    let path = if matches!(abi, Abi::Gnu) && (file.len() == 0 || file.contains(&b'/')) {
        None
    } else {
        environment::exec_path(rows,matches!(abi, Abi::Gnu))
    };
    let cutoff = allocation_cutoff(stackblock_bytes);
    let ghost initial = io.exec_calls();
    let ghost context = io.exec_context();
    let reply = execvp(io,abi,path,file,argv,cutoff,incoming);
    proof {
        assert(lookup_report(abi,environment::lookup(raw_rows(rows),b"PATH"@),file@,argv_words(argv),
            context,stack_limit(stackblock_bytes),incoming,io.exec_calls().skip(initial.len() as int),reply));
    }
    reply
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
}

pub(super) fn dispatch<K: Linux>(
    io: &mut K,source: &Source,file: &[u8],argv: &[Vec<u8>],
) -> (r: (Reply,Ghost<Result<InstalledImage,i32>>))
    requires source.live(old(io).exec_context()),live_arguments(file@,argv_words(argv)),
    ensures
        final(io).exec_context() == old(io).exec_context(),
        final(io).exec_frame() == old(io).exec_frame(),
        old(io).exec_calls().is_prefix_of(final(io).exec_calls()),
        ({
            let calls = final(io).exec_calls().skip(old(io).exec_calls().len() as int);
            &&& source.report(file@,argv_words(argv),old(io).exec_context(),calls,r.0)
            &&& match r.0 {
                Err(e) => r.1@ == Err(e),
                Ok(()) => calls.len() > 0 && r.1@ == calls.last().result
                    && calls.last().image_agrees() && calls.last().context == old(io).exec_context()
                    && r.1@ is Ok,
            }
        }),
{
    let path = match &source.path {
        Some(path) => {
            let bytes = path.as_slice();
            proof { assert(source.observed_path() == Some(bytes@)); }
            Some(bytes)
        },
        None => None,
    };
    proof { assert(source.observed_path() == match path { Some(bytes) => Some(bytes@), None => None }); }
    let cutoff = allocation_cutoff(source.stackblock_bytes);
    let ghost initial = io.exec_calls();
    let ghost context = io.exec_context();
    let reply = execvp(io,source.abi,path,file,argv,cutoff,source.errno);
    let ghost calls = io.exec_calls().skip(initial.len() as int);
    proof {
        assert(source.report(file@,argv_words(argv),context,calls,reply));
        if let Ok(unit) = reply {
            assert(unit == ());
            assert(reply == Ok(()));
            assert(lookup_report(source.abi,source.observed_path(),file@,argv_words(argv),context,
                stack_limit(source.stackblock_bytes),source.errno,calls,Ok(())));
            transferred(source.abi,source.observed_path(),file@,argv_words(argv),context,
                stack_limit(source.stackblock_bytes),source.errno,calls);
        }
    }
    let ghost outcome = match reply {
        Err(e) => Err(e), Ok(()) => calls.last().result,
    };
    (reply,Ghost(outcome))
}

}
