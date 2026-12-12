//! Refine the pinned Rust launcher's caller-supplied cwd and environment.

use crate::child::WaitError;
use crate::command_runtime::{CStringArray, os2c as checked};
use crate::command_setup::{self, Credentials};
use crate::exec_runtime::install_effects;
use crate::execvp::{self, Observed};
use crate::inheritance::{DescriptorTable, HookTarget, Table};
use crate::launch_channel::borrowed;
use crate::native_group;
use crate::native_invocation::{self, Errno, InstalledImage, Running, libc};
use crate::native_pipes::native_parent::CallerHooks;
use crate::native_pipes::{self, ChildPipes, Command, Stdio, StdioPipes, native_parent};
use crate::native_stdio_guard::LaunchError;
use crate::native_task::{Execution, Participant};
use crate::staged::OpenFile;
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(
            env!("RUST_EXEC_TAIL"),
            "/supervised-",
            $name,
            ".rs"
        ))
    };
}

macro_rules! check_hook_failure {
    ($trace:expr, $ready:expr, $start:expr, $env:expr,
        $reply:expr, $initial:expr, $current:expr, $visited:expr) => {
        proof! {
            let setup = $ready@.skip($start.len() as int);
            let steps = $trace.skip($ready@.len() as int);
            assert($trace.skip($start.len() as int) =~= setup + steps + Seq::empty());
            if $reply is Err {
                join_stages::<C::Task>(setup, steps, Seq::empty(), &$initial,borrowed($env), $reply);
                assert(steps == $visited@);
                native_parent::retain_hooks(&$initial,&$current,steps,setup,Seq::empty());
            }
        }
    };
}

macro_rules! check_exec_attempt {
    ($trace:expr, $ready:expr, $before:expr, $start:expr, $env:expr, $reply:expr,
        $initial:expr, $current:expr, $visited:expr) => {
        proof! {
            let setup = $ready@.skip($start.len() as int);
            let steps = $before@.0.skip($ready@.len() as int);
            let tail = $trace.skip($before@.0.len() as int);
            let address = override_used(tail,borrowed($env));
            let event = exec_event(tail,address);
            assert(tail =~= attempt($before@.1,address,event));
            assert(command_attempt::<C::Task>(tail,($initial.line.program(),$initial.line.argv()),borrowed($env),$reply));
            assert($before@.0.is_prefix_of($trace));
            assert($trace.skip($start.len() as int) =~= setup + steps + tail);
            assert(steps == $visited@);
            assert(native_parent::no_hook_events(tail)) by {
                assert forall|i:int| 0 <= i < tail.len() implies !(#[trigger] tail[i] is Hook) by {
                    assert(event is Exec);
                }
            }
            native_parent::retain_hooks(&$initial,&$current,steps,setup,tail);
            join_stages::<C::Task>(setup, steps, tail, &$initial,borrowed($env), $reply);
            assert($start.is_prefix_of($before@.0));
            assert forall|i: int| 0 <= i < $start.len() implies #[trigger] $trace[i] == $start[i] by {
                assert($trace[i] == $before@.0[i]);
            }
            assert($start.is_prefix_of($trace));
        }
    };
}

verus! {

pub(super) type Bytes = Vec<u8>;
type Entry = (Bytes, Bytes);
pub(super) type Env = CStringArray;

pub(super) open spec fn nul(bytes: Seq<u8>) -> bool { bytes.contains(0u8) }

spec fn entry(row: Entry) -> Seq<u8> { row.0@ + seq![b'='] + row.1@ }

spec fn bad(rows: Seq<Entry>) -> bool {
    exists|i: int| 0 <= i < rows.len() && nul(entry(#[trigger] rows[i]))
}

spec fn serialized(env: Env, rows: Seq<Entry>) -> bool {
    &&& env@.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] env@[i])@ == entry(rows[i])
}

pub(crate) fn safe_string(s: &[u8]) -> (ok: bool)
    ensures ok == !s@.contains(0u8),
{
    !s.contains(&0)
}

fn append(to: &mut Bytes, from: &[u8])
    ensures final(to)@ == old(to)@ + from@,
{
    to.extend_from_slice(from);
}

spec fn separator(word: Seq<u8>, i: int) -> bool {
    1 <= i < word.len() && word[i] == b'='
}

spec fn first_separator(word: Seq<u8>, i: int) -> bool {
    separator(word, i) && forall|j: int| 1 <= j < i ==> !separator(word, j)
}

fn first_equal(input: &[u8]) -> (found: Option<usize>)
    requires input@.len() > 0,
    ensures match found {
        Some(i) => first_separator(input@, i as int),
        None => forall|j: int| !separator(input@, j),
    },
{
    let mut i = 1;
    while i < input.len()
        invariant 1 <= i <= input@.len(),
            forall|j: int| 1 <= j < i ==> !separator(input@, j),
        decreases input.len() - i,
    {
        if input[i] == b'=' {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn copy_slice(input: &[u8], start: usize, end: usize) -> (out: Bytes)
    requires start <= end <= input@.len(),
    ensures out@ == input@.subrange(start as int, end as int),
{
    crate::exec_runtime::copy_word(vstd::slice::slice_subrange(input,start,end))
}

spec fn parsed(word: Seq<u8>, row: Option<Entry>) -> bool {
    match row {
        Some((key,value)) => exists|i: int| #[trigger] first_separator(word,i)
            && key@ == word.take(i) && value@ == word.skip(i + 1),
        None => forall|i: int| !separator(word,i),
    }
}

fn parse(input: &[u8]) -> (row: Option<Entry>)
    ensures parsed(input@,row),
{
    pinned!("parse")
}

spec fn byte_pair(row: Entry) -> (Seq<u8>, Seq<u8>) { (row.0@, row.1@) }

spec fn decoded_word(word: Seq<u8>) -> Option<(Seq<u8>, Seq<u8>)> {
    if exists|i: int| #[trigger] first_separator(word,i) {
        let i = choose|i: int| #[trigger] first_separator(word,i);
        Some((word.take(i),word.skip(i + 1)))
    } else { None }
}

spec fn decoded(raw: Seq<Bytes>) -> Seq<(Seq<u8>, Seq<u8>)>
    decreases raw.len(),
{
    if raw.len() == 0 { Seq::empty() }
    else {
        let preceding = decoded(raw.drop_last());
        match decoded_word(raw.last()@) {
            Some(row) => preceding.push(row),
            None => preceding,
        }
    }
}

proof fn parse_matches(input: Seq<u8>, row: Option<Entry>)
    requires parsed(input,row),
    ensures decoded_word(input) == match row { Some(pair) => Some(byte_pair(pair)), None => None },
{
    if let Some(pair) = row {
        let n = choose|n: int| #[trigger] first_separator(input,n)
            && pair.0@ == input.take(n) && pair.1@ == input.skip(n + 1);
        assert(first_separator(input,n));
        let m = choose|m: int| #[trigger] first_separator(input,m);
        assert(first_separator(input,m));
        assert(m == n) by {
            if m < n { assert(!separator(input,m)); }
            if n < m { assert(!separator(input,n)); }
        }
    }
}

fn snapshot(raw: &[Bytes]) -> (result: Vec<Entry>)
    ensures result@.map_values(|row: Entry| byte_pair(row)) == decoded(raw@),
{
    let mut result = Vec::new();
    let mut index = 0;
    while index < raw.len()
        invariant index <= raw@.len(),
            result@.map_values(|row: Entry| byte_pair(row)) == decoded(raw@.take(index as int)),
        decreases raw.len() - index,
    {
        pinned!("snapshot-row");
        proof {
            let next = raw@.take(index as int + 1);
            assert(next.drop_last() =~= raw@.take(index as int));
            assert(next.last() == raw@[index as int]);
            reveal_with_fuel(decoded,2);
            assert(result@.map_values(|row: Entry| byte_pair(row)) =~= decoded(next));
        }
        index += 1;
    }
    proof { assert(raw@.take(index as int) =~= raw@); }
    result
}

// The environment is a byte-key map. Its entries' order becomes observable
// when Rust serializes the map to the exec environment vector.
type Edit = (Bytes, Option<Bytes>);

spec fn lookup<K,T>(rows: Seq<(K,T)>, key: Seq<u8>, bytes:spec_fn(K)->Seq<u8>) -> Option<T>
    decreases rows.len(),
{
    if rows.len() == 0 { None }
    else if bytes(rows.last().0) == key { Some(rows.last().1) }
    else { lookup(rows.drop_last(), key,bytes) }
}

spec fn lookup_in(rows: Seq<(Seq<u8>,Seq<u8>)>, key: Seq<u8>) -> Option<Seq<u8>> {
    lookup(rows,key,|k:Seq<u8>| k)
}

spec fn lookup_after(raw: Seq<Bytes>, edits: Seq<Edit>, key: Seq<u8>) -> Option<Seq<u8>> {
    match lookup(edits,key,|k:Bytes| k@) {
        Some(Some(value)) => Some(value@),
        Some(None) => None,
        None => lookup_in(decoded(raw), key),
    }
}

spec fn lex_less(a: Seq<u8>, b: Seq<u8>) -> bool {
    exists|i: int| 0 <= i <= a.len() && i < b.len()
        && a.take(i) == #[trigger] b.take(i)
        && (i == a.len() || a[i] < b[i])
}

pub(super) closed spec fn sorted(rows: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < rows.len() ==>
        lex_less((#[trigger] rows[i]).0@, (#[trigger] rows[j]).0@)
}

pub(super) closed spec fn row_has(rows: Seq<Entry>, key: Seq<u8>, value: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).0@ == key && rows[i].1@ == value
}

pub(super) trait Ordered: Sized {
    spec fn binding(&self, key: Seq<u8>) -> Option<Seq<u8>>;

    fn empty() -> (m: Self)
        ensures forall|key: Seq<u8>| #[trigger] m.binding(key) == None;
    fn insert(&mut self, k: &Bytes, v: &Bytes)
        ensures forall|key: Seq<u8>| #[trigger] final(self).binding(key) ==
            if k@ == key { Some(v@) } else { old(self).binding(key) };
    fn remove(&mut self, k: &Bytes)
        ensures forall|key: Seq<u8>| #[trigger] final(self).binding(key) ==
            if k@ == key { None } else { old(self).binding(key) };
    fn ordered(self) -> (rows: Vec<Entry>)
        ensures sorted(rows@), rows@.len() < usize::MAX,
            forall|key: Seq<u8>, value: Seq<u8>| #[trigger] row_has(rows@, key, value) ==
                (self.binding(key) == Some(value));
}

fn capture_inherited<M: Ordered>(result: &mut M, raw: &[Bytes])
    requires forall|key: Seq<u8>| #[trigger] old(result).binding(key) == None,
    ensures forall|key: Seq<u8>| #[trigger] final(result).binding(key) == lookup_in(decoded(raw@), key),
{
    let inherited = snapshot(raw);
    let ghost entries = decoded(raw@);
    let mut i = 0;
    while i < inherited.len()
        invariant i <= inherited@.len(), entries == inherited@.map_values(|row:Entry| byte_pair(row)),
            forall|key: Seq<u8>| #[trigger] result.binding(key) == lookup_in(entries.take(i as int), key),
        decreases inherited.len() - i,
    {
        let (k, v) = &inherited[i];
        pinned!("inherited");
        proof {
            let prior = entries.take(i as int);
            let next = entries.take(i as int + 1);
            assert(next.drop_last() =~= prior);
            assert(next.last() == entries[i as int]);
            assert(next.last() == byte_pair(inherited@[i as int]));
            assert forall|key: Seq<u8>| #[trigger] result.binding(key) == lookup_in(next, key) by {
                reveal_with_fuel(lookup, 2);
            }
        }
        i += 1;
    }
    proof { assert(entries.take(i as int) =~= entries); }
}

fn apply_edits<M: Ordered>(result: &mut M, edits: &[Edit], Ghost(base): Ghost<Seq<Bytes>>)
    requires forall|key: Seq<u8>| #[trigger] old(result).binding(key) == lookup_in(decoded(base), key),
    ensures forall|key: Seq<u8>| #[trigger] final(result).binding(key) == lookup_after(base, edits@, key),
{
    let mut i = 0;
    while i < edits.len()
        invariant i <= edits@.len(),
            forall|key: Seq<u8>| #[trigger] result.binding(key) == lookup_after(base, edits@.take(i as int), key),
        decreases edits.len() - i,
    {
        let (k, maybe_v) = &edits[i];
        pinned!("edit");
        proof {
            let prior = edits@.take(i as int);
            let next = edits@.take(i as int + 1);
            assert(next.drop_last() =~= prior);
            assert(next.last() == edits@[i as int]);
            assert forall|key: Seq<u8>| #[trigger] result.binding(key) == lookup_after(base, next, key) by {
                reveal_with_fuel(lookup, 2);
            }
        }
        i += 1;
    }
    proof { assert(edits@.take(i as int) =~= edits@); }
}

pub(super) struct Environment {
    clear: bool,
    edits: Vec<Edit>,
    // Lock-protected rows at capture. The later fork lock has a distinct observation.
    inherited: Vec<Bytes>,
}

spec fn captured(env: &Environment, rows: Seq<Entry>) -> bool {
    let base = if env.clear { Seq::empty() } else { env.inherited@ };
    &&& sorted(rows)
    &&& forall|key: Seq<u8>, value: Seq<u8>| #[trigger] row_has(rows, key, value) ==
        (lookup_after(base, env.edits@, key) == Some(value))
}

impl Environment {
    pub(super) fn inherited() -> (r:Self)
        ensures environment(&r,None),
    { Self { clear:false, edits:Vec::new(), inherited:Vec::new() } }

    spec fn overrides(&self) -> bool { self.clear || self.edits@.len() > 0 }

    fn is_unchanged(&self) -> (unchanged: bool)
        ensures unchanged == !self.overrides(),
    {
        pinned!("unchanged")
    }

    fn capture<M: Ordered>(&self) -> (rows: Vec<Entry>)
        ensures captured(self, rows@), rows@.len() < usize::MAX,
    {
        pinned!("overlay")
    }

    fn capture_if_changed<M: Ordered>(&self) -> (rows: Option<Vec<Entry>>)
        ensures rows is Some == self.overrides(),
            rows matches Some(values) ==> captured(self, values@) && values@.len() < usize::MAX,
    {
        pinned!("capture")
    }
}

fn append_entry(result: &mut Env, saw_nul: &mut bool, mut k: Bytes, v: &[u8])
    requires old(result).terminated(),
    ensures final(result).terminated(),
        *final(saw_nul) == (*old(saw_nul) || nul(k@ + seq![b'='] + v@)),
        !nul(k@ + seq![b'='] + v@) ==>
            final(result)@.len() == old(result)@.len() + 1
            && old(result)@.is_prefix_of(final(result)@)
            && final(result)@.last()@ == k@ + seq![b'='] + v@,
{
    let ghost input = k@;
    pinned!("entry");
}

fn construct_envp(env: Vec<Entry>, saw_nul: &mut bool) -> (result: Env)
    requires env@.len() < usize::MAX,
    ensures result.terminated(), *final(saw_nul) == (*old(saw_nul) || bad(env@)),
        !bad(env@) ==> serialized(result, env@),
{
    let mut result = pinned!("env-array");
    let mut i = 0;
    let ghost initially_bad = *saw_nul;
    while i < env.len()
        invariant i <= env@.len(), result.terminated(),
            *saw_nul == (initially_bad || bad(env@.take(i as int))),
            !bad(env@.take(i as int)) ==> serialized(result, env@.take(i as int)),
        decreases env.len() - i,
    {
        let old_i = i;
        let ghost prior = result@;
        let ghost before = bad(env@.take(i as int));
        let k = crate::exec_runtime::copy_word(&env[i].0);
        let v = &env[i].1;
        proof { assert(k@ == env@[i as int].0@); }
        append_entry(&mut result, saw_nul, k, v);
        proof {
            let rows = env@.take(i as int + 1);
            assert(bad(rows) == (before || nul(entry(env@[i as int])))) by {
                if bad(rows) {
                    let j = choose|j: int| 0 <= j < rows.len() && nul(entry(#[trigger] rows[j]));
                    if j < i { assert(env@.take(i as int)[j] == rows[j]); }
                    else { assert(rows[j] == env@[i as int]); }
                }
                if before {
                    let j = choose|j: int| 0 <= j < i && nul(entry(#[trigger] env@.take(i as int)[j]));
                    assert(rows[j] == env@.take(i as int)[j]);
                }
                if nul(entry(env@[i as int])) { assert(rows[i as int] == env@[i as int]); }
            }
            assert(*saw_nul == (initially_bad || bad(rows)));
            if !bad(rows) {
                assert(result@.len() == rows.len());
                assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] result@[j])@ == entry(rows[j]) by {
                    if j < i {
                        assert(result@[j] == prior[j]);
                        assert(rows[j] == env@.take(i as int)[j]);
                    } else {
                        assert(rows[j] == env@[i as int]);
                        assert(result@[j] == result@.last());
                    }
                }
            }
        }
        i += 1;
        proof { assert(i as int == old_i as int + 1); }
    }
    proof { assert(env@.take(i as int) =~= env@); }
    result
}

pub(super) enum Failure<E = i32> { Nul, Native(E) }

spec fn binding_nul(key: Seq<u8>, value: Option<Seq<u8>>) -> bool {
    value matches Some(bytes) && (nul(key) || nul(bytes))
}

spec fn binding_rejects(env: &Environment, key: Seq<u8>) -> bool {
    let base = if env.clear { Seq::empty() } else { env.inherited@ };
    binding_nul(key, lookup_after(base,env.edits@,key))
}

spec fn reject_bytes(env: &Environment) -> bool {
    exists|key: Seq<u8>| #[trigger] binding_rejects(env,key)
}

proof fn has_nul(key: Seq<u8>, value: Seq<u8>)
    ensures nul(key + seq![b'='] + value) == (nul(key) || nul(value)),
{
    let word = key + seq![b'='] + value;
    if nul(word) {
        let i = choose|i: int| 0 <= i < word.len() && word[i] == 0;
        if i < key.len() {
            assert(word[i] == key[i]);
        } else if i == key.len() {
            assert(word[i] == b'=');
        } else {
            assert(word[i] == value[i - key.len() - 1]);
        }
    }
    if nul(key) {
        let i = choose|i: int| 0 <= i < key.len() && key[i] == 0;
        assert(word[i] == key[i]);
    }
    if nul(value) {
        let i = choose|i: int| 0 <= i < value.len() && value[i] == 0;
        assert(word[i + key.len() + 1] == value[i]);
    }
}

proof fn captured_nul(env: &Environment, rows: Seq<Entry>)
    requires captured(env, rows),
    ensures bad(rows) == reject_bytes(env),
{
    let base = if env.clear { Seq::empty() } else { env.inherited@ };
    if bad(rows) {
        let i = choose|i: int| 0 <= i < rows.len() && nul(entry(#[trigger] rows[i]));
        let (key, value) = (rows[i].0@,rows[i].1@);
        has_nul(key,value);
        assert(row_has(rows,key,value));
        assert(binding_rejects(env,key));
        assert(reject_bytes(env));
    }
    if reject_bytes(env) {
        let key = choose|key: Seq<u8>| #[trigger] binding_rejects(env,key);
        let value = lookup_after(base,env.edits@,key)->Some_0;
        has_nul(key,value);
        assert(row_has(rows,key,value));
        let i = choose|i: int| 0 <= i < rows.len()
            && (#[trigger] rows[i]).0@ == key && rows[i].1@ == value;
        assert(nul(entry(rows[i])));
        assert(bad(rows));
    }
}

spec fn rejected(c: Command) -> bool {
    rejects_environment(c.saw_nul,&c.env)
}

pub(super) closed spec fn rejects_environment(saw_nul: bool, env: &Environment) -> bool {
    saw_nul || (env.overrides() && reject_bytes(env))
}

pub(super) proof fn accepted_input(saw_nul:bool, env:&Environment)
    requires !rejects_environment(saw_nul,env),
    ensures !saw_nul,
{}

pub(super) closed spec fn environment(env: &Environment, native: Option<Env>) -> bool {
    match native {
        None => !env.overrides(),
        Some(values) => env.overrides() && values.terminated() && exists|rows: Seq<Entry>|
            captured(env, rows) && serialized(values, rows),
    }
}

pub(super) proof fn inherited_only(env:&Environment, native:Option<Env>)
    requires environment(env,None), environment(env,native),
    ensures native is None,
{}

pub(super) fn capture_environment<M: Ordered>(input: &Environment, saw_nul: &mut bool) -> (captured: Option<Env>)
    ensures *final(saw_nul) == rejects_environment(*old(saw_nul),input),
        !*final(saw_nul) ==> environment(input,captured),
{
    pinned!("env")
}

pub(super) enum End<E> {
    Failure(Failure<E>),
    Replaced(Ghost<InstalledImage>),
    Unwound,
    Aborted,
}

pub(super) enum ExecStep<E> {
    Prepare(Result<(StdioPipes,ChildPipes),E>,Ghost<DescriptorTable>),
    Lock(usize),
    Run(ChildPipes, Option<Env>, usize, Ghost<Seq<Effect>>, End<E>),
    Unlock(usize),
    DropStreams(StdioPipes),
}

pub(super) trait InPlace: Participant {
    type Error: LaunchError;
    type Tail: DirectTail<Error=Self::Error,Task=Self::Task>;
    type Stdio: native_pipes::Prepare<Error=Self::Error,Task=Self::Task>;
    // The stdio cut at handoff remains available after remap and cleanup.
    spec fn stdio_start(&self) -> Self::Stdio;
    spec fn stdio_cut(&self) -> Self::Stdio;
    spec fn tail(&self) -> Self::Tail;
    spec fn history(&self) -> Seq<ExecStep<Self::Error>>;

    fn stdio_scope(&self) -> (r: Self::Stdio)
        ensures r == self.stdio_start(), r.table() == self.tail().table();

    fn record_stdio(&mut self, scope:Self::Stdio, reply:&Result<(StdioPipes,ChildPipes),Self::Error>)
        ensures final(self).history() == old(self).history().push(ExecStep::Prepare(*reply,Ghost(scope.table()))),
            final(self).stdio_cut() == scope, final(self).tail().table() == scope.table(),
            final(self).tail().pid() == old(self).tail().pid(),
            final(self).tail().trace() == old(self).tail().trace(),
            final(self).tail().native_calls() == old(self).tail().native_calls(),
            final(self).tail().directory() == old(self).tail().directory(),
            final(self).tail().environ() == old(self).tail().environ();

    fn lock(&mut self) -> (out: usize)
        ensures final(self).history() == old(self).history().push(ExecStep::Lock(out)),
            final(self).stdio_cut() == old(self).stdio_cut(), final(self).tail() == old(self).tail();

    // View the same current process while its read guard lives.
    fn scope(&self, prepared: &ChildPipes, guard: &usize) -> (r: Self::Tail)
        requires self.history().last() == ExecStep::Lock(*guard),
        ensures r == self.tail();

    fn record(&mut self, prepared:&ChildPipes, rows: Option<&Env>, guard: &usize,
        operations: Self::Tail, end: &End<Self::Error>)
        requires old(self).history().last() == ExecStep::Lock(*guard),
            old(self).tail().trace().is_prefix_of(operations.trace()), operations.pid() == old(self).tail().pid(),
        ensures final(self).stdio_cut() == old(self).stdio_cut(), final(self).tail().pid() == operations.pid(),
            final(self).tail().trace() == operations.trace(),
            final(self).tail().native_calls() == operations.native_calls(),
            final(self).tail().hook_end() == operations.hook_end(),
            final(self).tail().table() == if *end is Failure || *end is Unwound {
                native_pipes::retire_child(operations.table(),prepared)
            } else { operations.table() },
            final(self).history() == old(self).history().push(ExecStep::Run(
                *prepared,match rows { Some(env) => Some(*env), None => None },*guard,
                Ghost(operations.trace().skip(old(self).tail().trace().len() as int)),*end));

    fn unlock(&mut self, guard: usize)
        ensures final(self).history() == old(self).history().push(ExecStep::Unlock(guard)),
            final(self).stdio_cut() == old(self).stdio_cut(), final(self).tail() == old(self).tail();

    fn drop_streams(&mut self, parent: StdioPipes)
        ensures final(self).history() == old(self).history().push(ExecStep::DropStreams(parent)),
            final(self).stdio_cut() == old(self).stdio_cut(),
            final(self).tail().table() == native_pipes::retire_parent(old(self).tail().table(),&parent),
            final(self).tail().trace() == old(self).tail().trace(),
            final(self).tail().native_calls() == old(self).tail().native_calls(),
            final(self).tail().pid() == old(self).tail().pid(),
            final(self).tail().hook_end() == old(self).tail().hook_end();
}

fn prepare<L:InPlace>(io:&mut L,command:&Command,default:Stdio,needs_stdin:bool)
    -> (r:Result<(StdioPipes,ChildPipes),L::Error>)
    requires default is Inherit, needs_stdin,
    ensures final(io).history() == old(io).history().push(ExecStep::Prepare(r,Ghost(final(io).tail().table()))),
        final(io).tail().pid() == old(io).tail().pid(),
        final(io).tail().trace() == old(io).tail().trace(),
        final(io).tail().native_calls() == old(io).tail().native_calls(),
        old(io).stdio_start().table() == old(io).tail().table(),
        r is Err ==> final(io).tail().table() == old(io).tail().table(),
        final(io).stdio_cut().table() == final(io).tail().table(),
        native_pipes::in_place_prepared(command,&old(io).stdio_start(),&final(io).stdio_cut(),r),
{
    let mut scope = io.stdio_scope();
    let r = native_pipes::prepare(&mut scope,command,default,needs_stdin);
    io.record_stdio(scope,&r);
    r
}

spec fn cleanup<E>(end: End<E>,guard: usize,parent: StdioPipes) -> Seq<ExecStep<E>> {
    match end {
        End::Failure(_) | End::Unwound => seq![ExecStep::Unlock(guard),ExecStep::DropStreams(parent)],
        _ => Seq::empty(),
    }
}

fn finish<L: InPlace>(io: &mut L,parent: StdioPipes,guard: usize,end: End<L::Error>) -> (out: End<L::Error>)
    ensures out == end, final(io).tail().pid() == old(io).tail().pid(),
        final(io).stdio_cut() == old(io).stdio_cut(), final(io).tail().hook_end() == old(io).tail().hook_end(),
        final(io).history() == old(io).history() + cleanup(end,guard,parent),
        final(io).tail().trace() == old(io).tail().trace(),
        final(io).tail().native_calls() == old(io).tail().native_calls(),
        final(io).tail().table() == parent_return(old(io).tail().table(),&parent,end),
{
    match &end {
        End::Failure(_) | End::Unwound => {
            io.unlock(guard);
            io.drop_streams(parent);
        },
        _ => (),
    }
    proof {
        let log = old(io).history();
        assert(io.history() =~= log + cleanup(end,guard,parent));
    }
    end
}

spec fn child_return<E>(table:DescriptorTable,child:&ChildPipes,end:End<E>) -> DescriptorTable {
    if end is Failure || end is Unwound { native_pipes::retire_child(table,child) } else { table }
}

spec fn parent_return<E>(table:DescriptorTable,parent:&StdioPipes,end:End<E>) -> DescriptorTable {
    if end is Failure || end is Unwound { native_pipes::retire_parent(table,parent) } else { table }
}

spec fn released_run<C:DirectTail>(prepared:DescriptorTable, returned:DescriptorTable, child:&ChildPipes, parent:&StdioPipes,
    command:&Command, env:Option<Env>, effects:Seq<Effect>, calls:Seq<execvp::Call>, end:End<C::Error>) -> bool {
    exists|terminal:DescriptorTable| #[trigger] routed::<C>(prepared,terminal,child,command,env,effects,calls)
        && returned == parent_return(child_return(terminal,child,end),parent,end)
}

pub(super) closed spec fn in_place<L:InPlace + ?Sized>(before:&L, after:&L, command:Command,
    steps:Seq<ExecStep<L::Error>>,end:End<L::Error>) -> bool {
    &&& after.tail().pid() == before.tail().pid()
    &&& if rejected(command) {
        steps.len() == 0 && end == End::Failure(Failure::Nul) && after == before
    } else {
        &&& steps.len() > 0
        &&& match steps[0] {
            ExecStep::Prepare(r,prepared) =>
                before.stdio_start().table() == before.tail().table() && prepared@ == after.stdio_cut().table()
                    && native_pipes::in_place_prepared(&command,&before.stdio_start(),&after.stdio_cut(),r)
                    && match r {
                        Err(error) => steps.len() == 1 && end == End::Failure(Failure::Native(error))
                            && after.tail().table() == before.tail().table() && after.tail().trace() == before.tail().trace()
                            && after.tail().native_calls() == before.tail().native_calls(),
                        Ok((parent,child)) => {
                            let entry = steps[2];
                            let effects = entry->Run_3@;
                            let guard = entry->Run_2;
                            let env = entry->Run_1;
                            &&& steps.len() >= 3 && entry is Run
                            &&& entry->Run_0 == child && entry->Run_4 == end && environment(&command.env,env)
                            &&& after.tail().trace() == before.tail().trace() + effects
                            &&& released_run::<L::Tail>(prepared@,after.tail().table(),&child,&parent,&command,env,effects,after.tail().native_calls(),end)
                            &&& matching_end::<L::Tail>(after.tail().hook_end(),after.tail().pid(),&command,&child,env,effects,end)
                            &&& steps == seq![steps[0],ExecStep::Lock(guard),entry] + cleanup(end,guard,parent)
                        },
                    },
            _ => false,
        }
    }
}

proof fn check_run<E>(start: Seq<ExecStep<E>>, end: Seq<ExecStep<E>>, input: &Environment, prepared:DescriptorTable,
    env: Option<Env>, parent: StdioPipes, child: ChildPipes, guard: usize, out: End<E>, effects:Seq<Effect>)
    requires environment(input, env),
        end == start.push(ExecStep::Prepare(Ok((parent,child)),Ghost(prepared)))
            .push(ExecStep::Lock(guard)).push(ExecStep::Run(child,env,guard,Ghost(effects),out))
            + cleanup(out,guard,parent),
    ensures
        end.skip(start.len() as int)
            == seq![ExecStep::Prepare(Ok((parent,child)),Ghost(prepared)),ExecStep::Lock(guard),
                ExecStep::Run(child,env,guard,Ghost(effects),out)] + cleanup(out,guard,parent),
{
    let phases = seq![ExecStep::Prepare(Ok((parent,child)),Ghost(prepared)),ExecStep::Lock(guard),
        ExecStep::Run(child,env,guard,Ghost(effects),out)];
    assert(end =~= start + phases + cleanup(out,guard,parent));
    assert(end.skip(start.len() as int) =~= phases + cleanup(out,guard,parent));
}

impl Command {
    fn in_place<L: InPlace,M: Ordered>(mut self,io: &mut L,default: Stdio) -> (r: (End<L::Error>,Command))
        requires default is Inherit, admissible_native(&self), old(io).tail().pid() > 0,
        ensures old(io).history().is_prefix_of(final(io).history()),
            in_place(old(io),final(io),self,final(io).history().skip(old(io).history().len() as int),r.0),
            refreshed(self,r.1,final(io).history().skip(old(io).history().len() as int)),
    {
        let ghost start = io.history();
        let ghost initial = self;
        pinned!("in-place")
    }
}

// The getter stays readable after a rejected conversion. Only the branch
// that can reach libc requires live argument strings.
pub(super) closed spec fn admissible_native(command:&Command) -> bool {
    &&& (command.cwd_bytes() matches Some(path) ==> !nul(path))
    &&& command.line.readable()
    &&& (!command.saw_nul ==> command.line.live())
    &&& native_parent::direct_captures(command)
}

pub(crate) proof fn tool_admissible(command:&Command,file:Seq<u8>,first:Seq<u8>,words:Seq<Seq<u8>>,state:crate::caller::CallerState)
    requires command.line.readable(), command.cwd is None,
        command.saw_nul == crate::command_runtime::materialization::rejected(file,first,words),
        command.line.program() == crate::command_runtime::native_word(file),
        command.line.argv() == seq![crate::command_runtime::native_word(first)]
            + words.map_values(|w:Seq<u8>|crate::command_runtime::native_word(w)),
        command.tool_caller(if crate::caller::restore_needed(state) {Some(state)} else {None}),
    ensures admissible_native(command),
{
    if !command.saw_nul {
        let argv = command.line.argv();
        assert forall|i:int| 0 <= i < argv.len() implies !(#[trigger] argv[i]).contains(0u8) by {
            if i == 0 { assert(argv[i] == first); }
            if i>0 { assert(argv[i] == words[i-1]); }
        }
    }
    native_parent::direct_tool(command,if crate::caller::restore_needed(state) {Some(state)} else {None});
}

pub(crate) proof fn retained_command<E>(initial:Command, current:Command, steps:Seq<ExecStep<E>>)
    requires refreshed(initial,current,steps),
    ensures same_configuration(initial,current),
{}

pub(super) open spec fn same_configuration(prior:Command, current:Command) -> bool {
    current == (Command { saw_nul: current.saw_nul, hooks: current.hooks, ..prior })
        && current.fork_fields().1 == prior.fork_fields().1
        && current.hooks@.len() == prior.hooks@.len()
}

pub(super) closed spec fn refreshed<E>(old:Command, new:Command, steps:Seq<ExecStep<E>>) -> bool {
    let log = if steps.len() >= 3 {
        match steps[2] { ExecStep::Run(_,_,_,effects,_) => effects@, _ => Seq::empty() }
    } else { Seq::empty() };
    &&& same_configuration(old,new)
    &&& new.saw_nul == rejected(old)
    &&& native_parent::armed_after(&old,&new,log)
}

pub(super) fn in_place_exec<L: InPlace,M: Ordered>(command: Command,io: &mut L)
    -> (r: (End<L::Error>,Command))
    requires admissible_native(&command), old(io).tail().pid() > 0,
    ensures old(io).history().is_prefix_of(final(io).history()),
        in_place(old(io),final(io),command,final(io).history().skip(old(io).history().len() as int),r.0),
        refreshed(command,r.1,final(io).history().skip(old(io).history().len() as int)),
{
    pinned!("exec-extension")
}

impl Command {
    fn cwd(&mut self, dir: &[u8])
        ensures final(self).saw_nul == (old(self).saw_nul || nul(dir@)),
            final(self).cwd matches Some(path) && path@ == crate::command_runtime::native_word(dir@),
    {
        pinned!("cwd")
    }

    fn capture_env<M: Ordered>(&mut self) -> (captured: Option<Env>)
        ensures final(self).saw_nul == rejected(*old(self)),
            !final(self).saw_nul ==> environment(&final(self).env, captured),
            *final(self) == (Command { saw_nul: final(self).saw_nul, ..*old(self) }),
    {
        capture_environment::<M>(&self.env,&mut self.saw_nul)
    }
}

pub(super) enum Effect {
    StreamRemap(Seq<Option<i32>>,Seq<native_pipes::Move>,Result<(),i32>),
    Credentials(Seq<command_setup::Receipt>,Result<(),i32>),
    ChangeDirectory(Seq<u8>, Result<usize, i32>),
    BeforeHooks(Option<i32>,Result<(),i32>,Option<Result<(),i32>>),
    Hook(usize, native_parent::Observation, (usize,usize), (native_invocation::Image,native_invocation::Image), Result<(), i32>),
    InstallEnvironment(usize,usize),
    Exec(Seq<u8>, execvp::Words, Lookup, Result<InstalledImage,i32>),
}

// Each lookup belongs to the libc linked into this invocation. Ordered
// candidate attempts distinguish PATH search and GNU script fallback.
pub(super) open spec fn family<T:Execution>() -> execvp::Abi {
    if T::musl() { execvp::Abi::Musl } else { execvp::Abi::Gnu }
}

pub(super) struct Lookup {
    pub(super) source: execvp::Source,
    pub(super) context: execvp::Context,
    pub(super) calls: Seq<execvp::Call>,
}

impl Lookup {
    pub(super) open spec fn reports<T:Execution>(&self, program: Seq<u8>, argv: execvp::Words, result:Result<InstalledImage,i32>) -> bool {
        let reply = match result { Ok(_) => Ok(()), Err(e) => Err(e) };
        &&& self.source.abi == family::<T>() && self.source.live(self.context)
        &&& self.source.report(program,argv,self.context,self.calls,reply)
        &&& result is Ok ==> self.calls.len() > 0 && self.calls.last().result == result
            && self.calls.last().context == self.context && self.calls.last().image_agrees()
    }
}

#[verifier::opaque]
pub(super) open spec fn environment_replaced(image: InstalledImage, expected: Seq<Bytes>) -> bool {
    image.2.map_values(|row:Bytes| row@) == expected.map_values(|row:Bytes| row@)
}

pub(super) trait ChildState: Table + Running {
    spec fn trace(&self) -> Seq<Effect>;
    spec fn directory(&self) -> usize;
    spec fn environ(&self) -> usize;
    spec fn moves(&self) -> Seq<crate::native_pipes::Move>;
}

pub(super) trait Child: ChildState + Participant + execvp::Observed {
    spec fn environment_at(&self,address:usize) -> Seq<Bytes>;

    // The pinned CStringArray::as_ptr borrows the same vector allocation.
    // Live slots retain their individual C strings throughout this borrow.
    fn environment_address(&self,rows:&Env) -> (address:usize)
        requires rows.terminated(),
        ensures address != 0, self.environment_at(address) == rows@;

    fn chdir(&mut self, path: &[u8]) -> (r: Result<(), i32>)
        requires !nul(path@),
        ensures final(self).table() == old(self).table(),
            final(self).pid() == old(self).pid(),
            final(self).moves() == old(self).moves(),
            final(self).environ() == old(self).environ(),
            match r {
                Ok(()) => final(self).trace() == old(self).trace().push(
                    Effect::ChangeDirectory(path@, Ok(final(self).directory()))),
                Err(e) => final(self).directory() == old(self).directory()
                    && final(self).trace() == old(self).trace().push(
                        Effect::ChangeDirectory(path@, Err(e))),
            };

    // Caller hooks can observe and alter child state. Their effects and
    // whether they return are governed by each invocation's contract.
    fn read_environ(&self) -> (value: usize)
        ensures value == self.environ();

    fn write_environ(&mut self, value: usize)
        ensures final(self).directory() == old(self).directory(),
            final(self).pid() == old(self).pid(),
            final(self).table() == old(self).table(),
            final(self).environ() == value,
            final(self).exec_context().ready.1 == old(self).exec_context().ready.1,
            final(self).environment_at(value) == old(self).environment_at(value),
            final(self).native_calls() == old(self).native_calls(),
            final(self).trace() == old(self).trace().push(Effect::InstallEnvironment(old(self).environ(),value));


    spec fn exec_context(&self) -> execvp::Context;


    // Read the live C array and the selected libc's thread-local state.
    fn exec_source(&self) -> (source: execvp::Source)
        ensures source.live(self.exec_context()), source.abi == family::<Self::Task>(),
            self.exec_context().ready.0 == self.table(),
            self.exec_context().process.0 == self.pid(),
            self.exec_context().process.1 == self.directory(),
            self.exec_context().envp == self.environ(),
            self.exec_context().environment == self.environment_at(self.environ()).map_values(|row:Bytes| row@);

    // Success represents terminal transfer from the raw Linux attempt.
    fn kernel_execve(&mut self,path: &[u8],argv: execvp::ArgumentArray<'_>) -> (r: Result<(),i32>)
        ensures final(self).exec_context() == old(self).exec_context(),
            final(self).pid() == old(self).pid(),
            final(self).table() == old(self).table(),
            final(self).directory() == old(self).directory(),
            final(self).environ() == old(self).environ(),
            final(self).trace() == old(self).trace(),
            final(self).moves() == old(self).moves(),
            ({
                let call = final(self).native_calls().last();
                &&& final(self).native_calls() == old(self).native_calls().push(call)
                &&& call.origin == argv.origin()
                &&& call.path == path@ && call.args == argv.bytes()
                &&& call.context == old(self).exec_context()
                &&& call.reply() == r && call.image_agrees()
            });

    // This only records the logical projection of the preceding raw calls.
    fn record_exec(&mut self,program: &[u8],argv: &[Bytes],outcome: Ghost<Result<InstalledImage,i32>>,
        source:Ghost<execvp::Source>, first:Ghost<nat>)
        requires first@ <= old(self).native_calls().len(),
        ensures final(self).native_calls() == old(self).native_calls(), final(self).directory() == old(self).directory(),
            final(self).pid() == old(self).pid(),
            final(self).environ() == old(self).environ(),
            final(self).table() == old(self).table(),
            final(self).trace() == old(self).trace().push(
                Effect::Exec(program@,execvp::argv_words(argv),
                    Lookup { source:source@, context:old(self).exec_context(),
                        calls:old(self).native_calls().skip(first@ as int) },outcome@));

}

impl<C: Child> execvp::Linux for C {
    type Frame = (Seq<Effect>,DescriptorTable,usize,usize,i32);
    closed spec fn exec_frame(&self) -> Self::Frame {
        (self.trace(),self.table(),self.directory(),self.environ(),self.pid())
    }
    closed spec fn exec_context(&self) -> execvp::Context { Child::exec_context(self) }
    closed spec fn exec_calls(&self) -> Seq<execvp::Call> { self.native_calls() }

    fn execve(&mut self,path: &[u8],argv: execvp::ArgumentArray<'_>) -> Result<(),i32> {
        self.kernel_execve(path,argv)
    }
}

fn exec<C: Child>(io: &mut C,program: &[u8],argv: &[Bytes]) -> (r: Result<(),i32>)
    requires execvp::live_arguments(program@,execvp::argv_words(argv)),
    ensures final(io).directory() == old(io).directory(),
        final(io).pid() == old(io).pid(),
        final(io).environ() == old(io).environ(), final(io).table() == old(io).table(),
        ({
            let last = final(io).trace().last();
            &&& final(io).trace() == old(io).trace().push(last)
            &&& old(io).native_calls().is_prefix_of(final(io).native_calls())
            &&& last matches Effect::Exec(file,words,lookup,outcome)
            && file == program@ && words == execvp::argv_words(argv)
            && lookup.context == old(io).exec_context()
            && lookup.context.process.0 == old(io).pid()
            && lookup.context.process.1 == old(io).directory()
            && lookup.context.envp == old(io).environ()
            && lookup.context.environment == old(io).environment_at(old(io).environ()).map_values(|row:Bytes| row@)
            && lookup.context.ready.0 == old(io).table()
            && lookup.calls == final(io).native_calls().skip(old(io).native_calls().len() as int)
            && lookup.reports::<C::Task>(file,words,outcome)
            && transfer(outcome,r,old(io).table())
            && (outcome matches Ok(image) ==> image.5.0 == old(io).pid()
                && image.4 == execvp::installed_pipe(old(io).exec_context().ready.1)
                && environment_replaced(image,old(io).environment_at(old(io).environ())))
        }),
{
    let source = io.exec_source();
    let ghost context = io.exec_context();
    let (reply,installed) = execvp::dispatch(io,&source,program,argv);
    proof {
        reveal(environment_replaced);
        match reply {
            Ok(unit) => {
                assert(unit == ());
                assert(reply == Ok(()));
                assert(installed@ is Ok);
                let image = installed@->Ok_0;
                assert(install_effects(image,(context.ready.0,image.4),image.5));
                assert(transfer(installed@,reply,context.ready.0));
            },
            Err(error) => {
                assert(installed@ == Err(error));
                assert(transfer(installed@,reply,context.ready.0));
            },
        }
        assert(transfer(installed@,reply,context.ready.0));
    }
    io.record_exec(program,argv,installed,Ghost(source),Ghost(old(io).native_calls().len()));
    reply
}

// Success represents installation as the terminal kernel effect. Returning
// errors retain their errno and have no installed image.
pub(super) open spec fn transfer(outcome:Result<InstalledImage,i32>,r:Result<(),i32>,
    ready:DescriptorTable) -> bool {
    match outcome {
        Err(e) => r == Err(e),
        Ok(image) => r == Ok(()) && install_effects(image,(ready,image.4),image.5),
    }
}

pub(super) open spec fn cwd_result<C: Child>(before: &C, after: &C, cwd: Option<&[u8]>, r: Result<(),i32>) -> bool {
    directory_change(before,after,match cwd { Some(path) => Some(path@), None => None },r)
}

pub(super) open spec fn directory_change<C: Child>(before: &C, after: &C, cwd: Option<Seq<u8>>, r: Result<(),i32>) -> bool {
    &&& after.environ() == before.environ()
    &&& match cwd {
        None => r == Ok(()) && after.trace() == before.trace()
            && after.directory() == before.directory(),
        Some(path) => after.trace() == before.trace().push(Effect::ChangeDirectory(
            path, match r { Ok(()) => Ok(after.directory()), Err(e) => Err(e) })),
    }
    &&& (r is Err ==> after.directory() == before.directory())
}

pub(super) fn child_cwd<C: Child>(io: &mut C, cwd: Option<&[u8]>) -> (r: Result<(), i32>)
    requires cwd matches Some(path) ==> !nul(path@),
    ensures cwd_result(old(io), final(io), cwd, r),
        final(io).pid() == old(io).pid(),
        final(io).table() == old(io).table(), final(io).moves() == old(io).moves(),
{
    pinned!("chdir")
}

spec fn hook_prefix(events: Seq<Effect>, limit: usize) -> bool {
    &&& events.len() <= limit
    &&& forall|i: int| 0 <= i < events.len() ==>
        ((#[trigger] events[i]) matches Effect::Hook(index,_, _, _, Ok(())) && index == i)
}

pub(super) closed spec fn hook_run(events: Seq<Effect>, count: usize, reply: Result<(),i32>) -> bool {
    match reply {
        Ok(()) => events.len() == count && hook_prefix(events, count),
        Err(error) => events.len() > 0 && events.len() <= count
            && hook_prefix(events.drop_last(), count)
            && (events.last() matches Effect::Hook(i,_, _, _, Err(e)) && i == events.len() - 1 && e == error),
    }
}

pub(super) proof fn successful_hooks(events:Seq<Effect>, count:usize)
    requires hook_run(events,count,Ok(())),
    ensures events.len() == count, forall|i:int| 0 <= i < events.len() ==>
        (#[trigger] events[i] matches Effect::Hook(index,_,_,_,Ok(())) && index == i),
{}

pub(super) trait HookBatch {
    type Basis;
    spec fn hook_log(&self) -> Seq<Effect>;
    spec fn limit(&self) -> nat;
    spec fn basis(&self) -> Self::Basis;
    spec fn valid(&self) -> bool;

    fn visit(&mut self, index:usize) -> (r: Result<(),i32>)
        requires index < old(self).limit(), old(self).valid(),
        ensures final(self).basis() == old(self).basis(), final(self).limit() == old(self).limit(), final(self).valid(),
            final(self).hook_log() == old(self).hook_log().push(final(self).hook_log().last()),
            final(self).hook_log().last() matches Effect::Hook(observed,_,_,_,reply)
                && observed == index && reply == r;
}

pub(super) fn run_hooks<C: HookBatch>(io: &mut C, count: usize) -> (r: Result<(), i32>)
    requires count <= old(io).limit(), old(io).valid(),
    ensures final(io).basis() == old(io).basis(), final(io).limit() == old(io).limit(), final(io).valid(),
        old(io).hook_log().is_prefix_of(final(io).hook_log()),
        hook_run(final(io).hook_log().skip(old(io).hook_log().len() as int),count,r),
{
    let ghost start = io.hook_log();
    let mut index = 0;
    while index < count
        invariant index <= count <= io.limit(), io.limit() == old(io).limit(), io.basis() == old(io).basis(), io.valid(), start == old(io).hook_log(), start.is_prefix_of(io.hook_log()),
            io.hook_log().len() == start.len() + index,
            hook_prefix(io.hook_log().skip(start.len() as int),count),
        decreases count - index,
    {
        let ghost prior = io.hook_log();
        let ghost before = prior.skip(start.len() as int);
        let reply = io.visit(index);
        proof {
            let after = io.hook_log().skip(start.len() as int);
            assert(after.drop_last() =~= before);
            assert(start.is_prefix_of(io.hook_log()));
            assert(hook_prefix(before,count));
            assert(after.len() == index + 1);
            assert(after.last() == io.hook_log().last());
            if reply is Ok {
                assert forall|i: int| 0 <= i < after.len() implies
                    (#[trigger] after[i]) matches Effect::Hook(k,_, _, _, Ok(())) && k == i by {
                    if i < index { assert(after[i] == before[i]); }
                    else { assert(after[i] == after.last()); }
                }
            } else {
                assert(hook_run(after,count,reply));
            }
        }
        reply?;
        index += 1;
    }
    Ok(())
}

pub(super) open spec fn live_override(env:Option<&Env>) -> bool {
    env matches Some(rows) ==> rows.terminated()
}

pub(super) open spec fn used_rows<C:Child>(io:&C, env:Option<Env>) -> Seq<Bytes> {
    match env { Some(rows) => rows@, None => io.environment_at(io.environ()) }
}

fn install<C: Child>(io: &mut C, maybe_envp: Option<&Env>) -> (saved: Option<usize>)
    requires live_override(maybe_envp),
    ensures final(io).directory() == old(io).directory(),
        final(io).pid() == old(io).pid(),
        final(io).table() == old(io).table(),
        final(io).environment_at(final(io).environ()) == used_rows(old(io),borrowed(maybe_envp)),
        final(io).native_calls() == old(io).native_calls(),
        final(io).exec_context().ready.1 == old(io).exec_context().ready.1,
        match maybe_envp {
            Some(_) => saved == Some(old(io).environ()) && final(io).environ() != 0
                && final(io).trace() == old(io).trace().push(Effect::InstallEnvironment(old(io).environ(),final(io).environ())),
            None => saved == None && final(io).environ() == old(io).environ()
                && final(io).trace() == old(io).trace(),
        },
{
    pinned!("install")
}

pub(super) closed spec fn attempt(inherited:usize, override_env:Option<usize>, call:Effect) -> Seq<Effect> {
    let before = match override_env {
        Some(addr) => seq![Effect::InstallEnvironment(inherited,addr)],
        None => Seq::empty(),
    };
    before.push(call) + if override_env is Some && call->Exec_3 is Err {
        seq![Effect::InstallEnvironment(override_env->Some_0,inherited)]
    } else { Seq::empty() }
}

pub(super) open spec fn exec_event(log:Seq<Effect>,env:Option<usize>) -> Effect {
    log[if env is Some { 1 } else { 0 }]
}

pub(super) closed spec fn override_used(log:Seq<Effect>, env:Option<Env>) -> Option<usize> {
    if env is Some { Some(log.first()->InstallEnvironment_1) } else { None }
}

pub(super) open spec fn successful_replacement<C:Child>(child:&C,argv:execvp::Words) -> bool {
    child.trace().last() matches Effect::Exec(program,requested,lookup,outcome)
        && lookup.reports::<C::Task>(program,requested,outcome)
        && requested == argv
        && lookup.context.process.1 == child.directory() && lookup.context.envp == child.environ()
        && transfer(outcome,Ok(()),child.table())
        && outcome->Ok_0.5.0 == child.pid()
}

pub(super) open spec fn installed_image<C:Child>(child:&C) -> InstalledImage
    recommends child.trace().last() matches Effect::Exec(_,_,_,Ok(_)),
{
    child.trace().last()->Exec_3->Ok_0
}

// The lookup sees the actual post-hook child. A returning failure uses
// the same operands and restores the displaced pointer.
pub(super) open spec fn lookup_from<C:Child>(
    before:&C, after:&C, requested:(Seq<u8>,execvp::Words), env:Option<Env>, r:Result<(),i32>,
) -> bool {
    let tail = after.trace().skip(before.trace().len() as int);
    let address = override_used(tail,env);
    let call = exec_event(tail,address);
    &&& before.trace().is_prefix_of(after.trace()) && !(after.trace().last() is Hook)
    &&& after.directory() == before.directory() && after.pid() == before.pid() && after.table() == before.table()
    &&& r is Err || env is None ==> after.environ() == before.environ()
    &&& address matches Some(pointer) ==> pointer != 0
    &&& after.trace() == before.trace() + attempt(before.environ(),address,call)
    &&& before.native_calls().is_prefix_of(after.native_calls())
    &&& call matches Effect::Exec(file,args,lookup,outcome)
        && (file,args) == requested && lookup.reports::<C::Task>(file,args,outcome)
        && lookup.context.process.0 == before.pid() && lookup.context.process.1 == before.directory()
        && lookup.context.ready == (before.table(),before.exec_context().ready.1)
        && lookup.context.envp == address.unwrap_or(before.environ())
        && lookup.context.environment == used_rows(before,env).map_values(|row:Bytes| row@)
        && lookup.calls == after.native_calls().skip(before.native_calls().len() as int)
        && transfer(outcome,r,before.table())
    &&& command_attempt::<C::Task>(tail,requested,env,r)
}

pub(super) fn child_exec<C: Child>(io: &mut C, program: &[u8], argv: &[Bytes], env: Option<&Env>)
    -> (r: Result<(), i32>)
    requires execvp::live_arguments(program@,execvp::argv_words(argv)), live_override(env),
    ensures lookup_from(old(io),final(io),(program@,execvp::argv_words(argv)),borrowed(env),r),
        r is Ok ==> successful_replacement(final(io),execvp::argv_words(argv)) && final(io).trace().last()->Exec_0 == program@,
        r is Ok ==> environment_replaced(installed_image(final(io)),used_rows(old(io),borrowed(env))),
        r is Ok ==> installed_image(final(io)).4 == execvp::installed_pipe(old(io).exec_context().ready.1),
{
    let saved = install(io, env);
    let ghost address = if env is Some { Some(io.environ()) } else { None };
    let reply = pinned!("exec");
    let ghost event = io.trace().last();
    if let Err(_) = reply {
        if let Some(previous) = saved {
            io.write_environ(previous);
        }
    }
    proof {
        let tail = io.trace().skip(old(io).trace().len() as int);
        assert(io.trace() =~= old(io).trace() + attempt(old(io).environ(),address,event));
        assert(address == override_used(tail,borrowed(env)));
        assert(exec_event(tail,address) == event);
        assert(tail =~= attempt(old(io).environ(),address,event));
        reveal(command_attempt);
        assert(command_attempt::<C::Task>(tail,(program@,execvp::argv_words(argv)),borrowed(env),reply));
    }
    reply
}

// The child can run a strict prefix of these phases. A returning failure
// preserves earlier effects and never starts a later phase.
spec fn staged<T:Execution>(t:Seq<Effect>,command:&Command,env:Option<Env>,result:Result<(),i32>) -> bool {
    let cwd = command.cwd_bytes();
    let credentials = command.credentials;
    let n = if cwd is Some { 2int } else { 1int };
    &&& t.len() > 0
    &&& match t[0] {
        Effect::Credentials(log,Err(e)) => command_setup::completed(credentials,log,Err(e))
            && t.len() == 1 && result == Err(e),
        Effect::Credentials(log,Ok(())) => command_setup::completed(credentials,log,Ok(()))
            && match cwd {
            Some(path) => t.len() > 1 && match t[1] {
                Effect::ChangeDirectory(p,Err(e)) => p == path && t.len() == 2 && result == Err(e),
                Effect::ChangeDirectory(p,Ok(_)) => p == path && after_cwd::<T>(t.skip(n),command,env,result),
                _ => false,
            },
            None => after_cwd::<T>(t.skip(n),command,env,result),
        },
        _ => false,
    }
}

spec fn after_cwd<T:Execution>(t:Seq<Effect>,command:&Command,env:Option<Env>,result:Result<(),i32>) -> bool {
    let hooks = command.hooks.len();
    let group = command.pgroup;
    &&& t.len() > 0
    &&& match t[0] {
        Effect::BeforeHooks(pgroup,Err(e),None) => pgroup == group && t.len() == 1 && result == Err(e),
        Effect::BeforeHooks(pgroup,Ok(()),Some(Err(e))) => pgroup == group && t.len() == 1 && result == Err(e),
        Effect::BeforeHooks(pgroup,Ok(()),Some(Ok(()))) => pgroup == group &&
            if t.len() <= hooks + 1 {
                result is Err && hook_run(t.skip(1),hooks,result)
            } else {
                hook_run(t.subrange(1,1 + hooks as int),hooks,Ok(()))
                && command_attempt::<T>(t.skip(1 + hooks as int),(command.line.program(),command.line.argv()),env,result)
            },
        _ => false,
    }
}

// The entire suffix belongs to the requested lookup. A returning failure
// restores the very pointer replaced by the optional environment override.
#[verifier::opaque]
pub(super) closed spec fn command_attempt<T:Execution>(tail:Seq<Effect>,requested:(Seq<u8>,execvp::Words),
    env:Option<Env>,result:Result<(),i32>) -> bool {
    let call = tail[if env is Some { 1 } else { 0 }];
    &&& tail.len() > if env is Some { 1nat } else { 0nat }
    &&& call matches Effect::Exec(file,args,lookup,outcome)
        && (file,args) == requested
        && lookup.reports::<T>(file,args,outcome)
        && transfer(outcome,result,lookup.context.ready.0)
        && match env {
            None => tail == seq![call],
            Some(rows) => lookup.context.envp != 0
                && lookup.context.environment == rows@.map_values(|row:Bytes|row@)
                && tail == attempt(tail.first()->InstallEnvironment_0,Some(lookup.context.envp),call),
        }
}

proof fn join_stages<T:Execution>(prefix:Seq<Effect>,steps:Seq<Effect>,tail:Seq<Effect>,
    command:&Command,env:Option<Env>,result:Result<(),i32>)
    requires
        prefix.len() == if command.cwd_bytes() is Some { 3nat } else { 2nat },
        prefix[0] matches Effect::Credentials(log,Ok(()))
            && command_setup::completed(command.credentials,log,Ok(())),
        prefix.last() == Effect::BeforeHooks(command.pgroup,Ok(()),Some(Ok(()))),
        command.cwd_bytes() matches Some(path) ==> (prefix[1] matches
            Effect::ChangeDirectory(p,Ok(_)) && p == path),
        if tail.len() == 0 {
            result is Err && hook_run(steps,command.hooks.len(),result)
        } else {
            hook_run(steps,command.hooks.len(),Ok(())) && command_attempt::<T>(tail,(command.line.program(),command.line.argv()),env,result)
        },
    ensures staged::<T>(prefix + steps + tail,command,env,result),
        (prefix+steps+tail).skip(prefix.len() as int) == steps + tail,
        (steps+tail).take(steps.len() as int) == steps,
        (steps+tail).skip(steps.len() as int) == tail,
{
    assert((prefix+steps+tail).skip(prefix.len() as int) =~= steps + tail);
    assert((steps+tail).take(steps.len() as int) =~= steps);
    assert((steps+tail).skip(steps.len() as int) =~= tail);
    let events = (prefix + steps + tail).skip(prefix.len() - 1);
    assert(events =~= seq![prefix.last()] + steps + tail);
    if tail.len() == 0 {
        assert(events.skip(1) =~= steps);
    } else {
        let cut = 1 + command.hooks.len() as int;
        assert(events.subrange(1,cut) =~= steps);
        assert(events.skip(cut) =~= tail);
    }
}

enum StageError {
    Native(i32),
    Hook(i32),
}

spec fn code(result: Result<(),StageError>) -> Result<(),i32> {
    match result {
        Ok(()) => Ok(()),
        Err(StageError::Native(e)) | Err(StageError::Hook(e)) => Err(e),
    }
}

fn configure_streams<C:DirectTail>(io:&mut C,streams:&ChildPipes) -> (r:Result<(),i32>)
    ensures final(io).pid() == old(io).pid(), final(io).directory() == old(io).directory(),
        final(io).environ() == old(io).environ(),
        final(io).trace() == old(io).trace().push(Effect::StreamRemap(
            streams.sources(),final(io).moves().skip(old(io).moves().len() as int),r)),
        native_pipes::routes(streams.sources(),native_pipes::recorded(old(io)),
            native_pipes::recorded(final(io)),r),
{
    let ghost before = io.moves().len();
    let reply = native_pipes::remap(io,streams);
    let ghost moved = *io;
    io.remap_effect(Ghost(streams.sources()),Ghost(io.moves().skip(before as int)),reply);
    proof { native_pipes::preserves_remap(&moved,io); }
    reply
}

// Credentials, cwd, group and signal setup leave the remapped slots
// alone. Returning callbacks are the only possible changes before libc.
spec fn after_setup(before:DescriptorTable, after:DescriptorTable, command:&Command, env:Option<Env>,
    log:Seq<Effect>, calls:Seq<execvp::Call>) -> bool {
    let n = if command.cwd_bytes() is Some { 3int } else { 2int };
    if log.len() <= n { after == before } else {
        let rest = log.skip(n);
        let count = command.hooks@.len() as int;
        let k = if rest.len() < count { rest.len() as int } else { count };
        let hooks = rest.take(k);
        let tail = rest.skip(k);
        &&& if k == 0 { after == before } else {
            hooks[0]->Hook_3.0 == (before,libc::SIG_DFL)
                && hooks.last()->Hook_3.1.0 == after
                && native_parent::restore_history(command.fork_fields().1,hooks,hooks.last()->Hook_3.1)
        }
        &&& tail.len() > 0 ==> (exec_event(tail,override_used(tail,env)) matches Effect::Exec(_,_,lookup,_)
            && lookup.context.ready == (after,if k == 0 { libc::SIG_DFL } else { hooks.last()->Hook_3.1.1 })
            && lookup.calls.len() <= calls.len()
            && lookup.calls == calls.skip(calls.len()-lookup.calls.len()))
    }
}

spec fn routed<C:DirectTail>(before:DescriptorTable, after:DescriptorTable, streams:&ChildPipes, command:&Command,
    env:Option<Env>, log:Seq<Effect>, calls:Seq<execvp::Call>) -> bool {
    log.len() > 0 && (log[0] matches Effect::StreamRemap(sources,moves,reply)
        && sources == streams.sources() && exists|incoming:C,remapped:C|
            #[trigger] native_pipes::routes(sources,native_pipes::recorded(&incoming),native_pipes::recorded(&remapped),reply)
            && incoming.table() == before && moves == remapped.moves().skip(incoming.moves().len() as int)
            && after_setup(remapped.table(),after,command,env,log.skip(1),calls))
}

spec fn after_remapping<T:Execution>(t:Seq<Effect>,streams:&ChildPipes,command:&Command,env:Option<Env>,
    result:Result<(),i32>) -> bool {
    &&& t.len() > 0
    &&& t[0] matches Effect::StreamRemap(sources,_,reply) && sources == streams.sources()
        && match reply {
            Ok(()) => staged::<T>(t.skip(1),command,env,result),
            Err(err) => t.len() == 1 && result == Err(err),
        }
}

proof fn join_remapping<T:Execution>(original: Seq<Effect>, ready: Seq<Effect>, end: Seq<Effect>,
    streams:&ChildPipes,command:&Command,env:Option<Env>,r:Result<(),i32>)
    requires ready.len() == original.len() + 1,
        ready.is_prefix_of(end),
        ready.last() matches Effect::StreamRemap(sources,_,Ok(())) && sources == streams.sources(),
        staged::<T>(end.skip(ready.len() as int),command,env,r),
    ensures after_remapping::<T>(end.skip(original.len() as int),streams,command,env,r),
{
    let all = end.skip(original.len() as int);
    assert(all[0] == ready.last());
    assert(all.skip(1) =~= end.skip(ready.len() as int));
}

// These verification views thread the same command and process to expose
// Rust's mutable borrow of the callback vector to the common visitor.
#[verifier::spinoff_prover]
fn after_streams<C: DirectTail>(mut io:C, command:Command, env:Option<&Env>)
    -> (r:(C,Command,Result<(),StageError>))
    requires io.pid() > 0, admissible_native(&command), !command.saw_nul, live_override(env),
    ensures io.trace().is_prefix_of(r.0.trace()), r.0.pid() == io.pid(),
        after_setup(io.table(),r.0.table(),&command,borrowed(env),
            r.0.trace().skip(io.trace().len() as int),r.0.native_calls()),
        same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        native_parent::armed_after(&command,&r.1,r.0.trace().skip(io.trace().len() as int)),
        staged::<C::Task>(r.0.trace().skip(io.trace().len() as int),&command,borrowed(env),code(r.2)),
        r.2 is Ok ==> native_parent::direct_enabled(&command,r.0.table()),
        r.2 is Ok ==> successful_replacement(&r.0,command.line.argv())
            && r.0.trace().last()->Exec_0 == command.line.program(),
        r.2 is Ok ==> (env matches Some(rows) ==> environment_replaced(installed_image(&r.0),rows@)),
        r.2 matches Err(StageError::Hook(e)) ==> (
            r.0.trace().last() matches Effect::Hook(_,_,_,_,Err(observed)) && observed == e
                && caller_receipt(&command,r.0.trace(),r.0.hook_end())),
        r.2 matches Err(StageError::Native(_)) ==> !(r.0.trace().last() is Hook),
{
    let ghost start = io.trace();
    let ghost original = command;
    let cwd = command.get_cwd();
    let credentials = command.credentials;
    macro_rules! native {
        ($effect:expr) => {
            match $effect {
                Ok(unit) => { proof! { assert(unit == ()); } },
                Err(error) => {
                    proof! {
                        let prefix = io.trace().skip(start.len() as int);
                        native_parent::no_hooks(&command,&command);
                        assert(native_parent::no_hook_events(prefix));
                        native_parent::retain_hooks(&command,&command,Seq::empty(),prefix,Seq::empty());
                    }
                    return (io,command,Err(StageError::Native(error)));
                },
            }
        };
    }
    pinned!("child")
}

fn child<C: DirectTail>(mut io:C, streams:&ChildPipes, command:Command, env:Option<&Env>)
    -> (r:(C,Command,Result<(),StageError>))
    requires io.pid() > 0, admissible_native(&command), !command.saw_nul, live_override(env),
    ensures io.trace().is_prefix_of(r.0.trace()), r.0.pid() == io.pid(),
        routed::<C>(io.table(),r.0.table(),streams,&command,borrowed(env),
            r.0.trace().skip(io.trace().len() as int),r.0.native_calls()),
        same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        native_parent::armed_after(&command,&r.1,r.0.trace().skip(io.trace().len() as int)),
        after_remapping::<C::Task>(r.0.trace().skip(io.trace().len() as int),streams,&command,borrowed(env),code(r.2)),
        r.2 is Ok ==> native_parent::direct_enabled(&command,r.0.table()),
        r.2 is Ok ==> successful_replacement(&r.0,command.line.argv())
            && r.0.trace().last()->Exec_0 == command.line.program(),
        r.2 is Ok ==> (env matches Some(rows) ==> environment_replaced(installed_image(&r.0),rows@)),
        r.2 matches Err(StageError::Hook(e)) ==> (
            r.0.trace().last() matches Effect::Hook(_,_,_,_,Err(observed)) && observed == e
                && caller_receipt(&command,r.0.trace(),r.0.hook_end())),
        r.2 matches Err(StageError::Native(_)) ==> !(r.0.trace().last() is Hook),
{
    let ghost original = io.trace();
    let remapped = pinned!("remap");
    if let Err(error) = remapped {
        proof {
            let prefix = io.trace().skip(original.len() as int);
            native_parent::no_hooks(&command,&command);
            assert(prefix =~= seq![io.trace().last()]);
            assert(prefix.skip(1).len() == 0);
            native_parent::retain_hooks(&command,&command,Seq::empty(),prefix,Seq::empty());
        }
        return (io,command,Err(StageError::Native(error)));
    }
    let ghost ready = io.trace();
    let ghost configured = command;
    let (io,command,reply) = after_streams(io,command,env);
    proof {
        join_remapping::<C::Task>(original,ready,io.trace(),streams,&configured,borrowed(env),code(reply));
        let prefix = seq![ready.last()];
        let remainder = io.trace().skip(ready.len() as int);
        assert(io.trace().skip(original.len() as int) =~= prefix + remainder + Seq::empty());
        assert(io.trace().skip(original.len() as int).skip(1) =~= remainder);
        native_parent::retain_hooks(&configured,&command,remainder,prefix,Seq::empty());
    }
    (io,command,reply)
}

type CredentialFrame = (i32,DescriptorTable,usize,usize,Seq<Effect>,Seq<native_pipes::Move>);

pub(super) closed spec fn credential_frame<C:Child + ?Sized>(io:&C) -> CredentialFrame {
    (io.pid(),io.table(),io.directory(),io.environ(),io.trace(),io.moves())
}

fn configure_credentials<C:DirectTail>(io:&mut C, credentials:Credentials) -> (r:Result<(),i32>)
    ensures final(io).pid() == old(io).pid(), final(io).table() == old(io).table(),
        final(io).directory() == old(io).directory(), final(io).environ() == old(io).environ(),
        final(io).moves() == old(io).moves(),
        {
            let observed = final(io).credential_log().skip(old(io).credential_log().len() as int);
            &&& command_setup::completed(credentials,observed,r)
            &&& final(io).trace() == old(io).trace().push(Effect::Credentials(observed,r))
        },
{
    io.observe_credential_frame();
    let ghost start = io.credential_log();
    let reply = credentials.apply(io);
    io.observe_credential_frame();
    io.record_credentials(Ghost(io.credential_log().skip(start.len() as int)),reply);
    reply
}

pub(super) type GroupFrame = (CredentialFrame,native_invocation::Image,native_invocation::ProcessContext,
    Option<InstalledImage>,Seq<(usize,usize)>);
pub(super) type SignalFrame = (Seq<Effect>,usize,Seq<native_pipes::Move>,i32,Seq<native_group::Assignment>);

fn configure_final<C:DirectTail>(io:&mut C,command:&native_pipes::Command) -> (r:Result<(),i32>)
    requires old(io).pid() > 0,
    ensures final(io).pid() == old(io).pid(), final(io).table() == old(io).table(),
        final(io).directory() == old(io).directory(), final(io).environ() == old(io).environ(),
        final(io).moves() == old(io).moves(), final(io).frame().0 == old(io).frame().0,
        final(io).installed() == old(io).installed(),
        native_group::assigned(old(io),final(io),command.pgroup,final(io).trace().last()->BeforeHooks_1),
        match final(io).trace().last()->BeforeHooks_2 {
            None => final(io).pipe_calls() == old(io).pipe_calls(),
            Some(reply) => native_invocation::pipe_effect(old(io),final(io),libc::SIG_DFL,reply),
        },
        match r {
            Ok(()) => final(io).image().0 == old(io).table() && final(io).image().1 == libc::SIG_DFL && !(final(io).errno_state() is Pending)
                && final(io).trace() == old(io).trace().push(
                    Effect::BeforeHooks(command.pgroup,Ok(()),Some(Ok(())))),
            Err(e) => final(io).image().1 == old(io).image().1
                && (final(io).trace() == old(io).trace().push(
                    Effect::BeforeHooks(command.pgroup,Err(e),None))
                    || final(io).trace() == old(io).trace().push(
                        Effect::BeforeHooks(command.pgroup,Ok(()),Some(Err(e))))),
        },
{
    io.observe_group_frame();
    let group = native_group::child_configure(io,command);
    proof { if let Ok(unit) = group { assert(unit == ()); } }
    io.observe_group_frame();
    if let Err(error) = group {
        io.record_final(command.pgroup,Err(error),None);
        return Err(error);
    }

    io.observe_signal_frame();
    let pipe = native_invocation::default_pipe(io);
    io.observe_signal_frame();
    io.record_final(command.pgroup,Ok(()),Some(pipe));
    if let Ok(unit) = pipe {
        proof { assert(unit == ()); }
    }
    pipe
}

pub(super) trait DirectTail: Child + native_pipes::ForkChild + command_setup::Linux<Frame=CredentialFrame>
    + native_group::Child<Frame=GroupFrame>
    + native_parent::CallerHooks
{
    fn observe_group_frame(&self)
        ensures self.group_frame() == (credential_frame(self),self.image(),self.frame().0,self.installed(),self.pipe_calls());

    fn observe_signal_frame(&self)
        ensures self.image().0 == self.table(), self.frame().0.0 == self.pid(),
            self.frame().0.1 == self.directory(), self.image().1 != libc::SIG_ERR,
            self.frame().1 == (self.trace(),self.environ(),self.moves(),self.group(),self.assignments());

    fn record_final(&mut self,group:Option<i32>,configured:Result<(),i32>,signal:Option<Result<(),i32>>)
        ensures final(self).pid() == old(self).pid(), final(self).table() == old(self).table(),
            final(self).directory() == old(self).directory(), final(self).environ() == old(self).environ(),
            final(self).moves() == old(self).moves(), final(self).group() == old(self).group(),
            final(self).assignments() == old(self).assignments(), final(self).image() == old(self).image(),
            final(self).errno_state() == old(self).errno_state(), final(self).pipe_calls() == old(self).pipe_calls(),
            final(self).frame().0 == old(self).frame().0, final(self).installed() == old(self).installed(),
            final(self).trace() == old(self).trace().push(Effect::BeforeHooks(group,configured,signal));

    fn observe_credential_frame(&self)
        ensures self.credential_frame() == credential_frame(self);

    fn record_credentials(&mut self,calls:Ghost<Seq<command_setup::Receipt>>,reply:Result<(),i32>)
        ensures final(self).pid() == old(self).pid(), final(self).table() == old(self).table(),
            final(self).directory() == old(self).directory(), final(self).environ() == old(self).environ(),
            final(self).moves() == old(self).moves(), final(self).credentials() == old(self).credentials(),
            final(self).credential_log() == old(self).credential_log(),
            final(self).trace() == old(self).trace().push(Effect::Credentials(calls@,reply));

    // Record the completed remap without making another native call.
    fn remap_effect(&mut self,sources:Ghost<Seq<Option<i32>>>,moves:Ghost<Seq<native_pipes::Move>>,
        reply:Result<(),i32>)
        ensures final(self).pid() == old(self).pid(), final(self).table() == old(self).table(),
            final(self).directory() == old(self).directory(), final(self).environ() == old(self).environ(),
            final(self).moves() == old(self).moves(),
            final(self).trace() == old(self).trace().push(Effect::StreamRemap(sources@,moves@,reply));

    // Record the actual visited prefix on the current process without a syscall.
    fn record_hooks(&mut self, ready:Ghost<Seq<Effect>>, visited:Ghost<Seq<Effect>>)
        ensures final(self).pid() == old(self).pid(), final(self).table() == old(self).table(),
            final(self).directory() == old(self).directory(), final(self).environ() == old(self).environ(),
            final(self).moves() == old(self).moves(),
            final(self).exec_context().ready.1 == old(self).exec_context().ready.1,
            final(self).trace() == ready@ + visited@, final(self).hook_end() == old(self).hook_end();

    // Observe Rust's whole error at the failed closure. Only a caller
    // callback may have an outcome other than the operation's OS error.
    fn callback_end(&self,errno:i32, command:&Command) -> (r: End<Self::Error>)
        requires self.trace().last() matches Effect::Hook(_,_,_,_,Err(e)) && e == errno,
        ensures if failed_caller(command,self.trace()) {
            r == self.hook_end()
        } else { r matches End::Failure(Failure::Native(error)) && error == Self::Error::os(errno) && error.os_errno() == Some(errno) };
}

pub(super) open spec fn failed_caller(command:&Command, effects:Seq<Effect>) -> bool {
    let hooks = command.fork_fields().1;
    &&& effects.len() > 0
    &&& effects.last() matches Effect::Hook(index,_,_,_,Err(_))
        && index < hooks.len() && hooks[index as int] is Caller
}

// A failed user callback can have a non-OS cause. The fork channel
// uses EINVAL in this case, while direct execution retains the whole error.
pub(super) open spec fn caller_receipt<E:LaunchError>(command:&Command,log:Seq<Effect>,end:End<E>) -> bool {
    failed_caller(command,log) ==> match end {
        End::Failure(Failure::Native(error)) => log.last()->Hook_4 == Err(crate::pre_exec::os_errno(error.os_errno())),
        End::Failure(Failure::Nul) => false,
        _ => true,
    }
}

pub(super) open spec fn os_failure<T:DirectTail + ?Sized>(end:End<T::Error>, errno:i32) -> bool {
    end matches End::Failure(Failure::Native(error))
        && error == T::Error::os(errno) && error.os_errno() == Some(errno)
}

spec fn tail_failure<T:DirectTail>(observed_end:End<T::Error>, command:&Command, effects:Seq<Effect>, end:End<T::Error>, errno:i32) -> bool {
    if failed_caller(command,effects) {
        effects.last() matches Effect::Hook(_,_,_,_,Err(observed)) && observed == errno
            && end == observed_end && caller_receipt(command,effects,end)
    } else { os_failure::<T>(end,errno) }
}

pub(crate) open spec fn direct_inputs(command:&Command,image:InstalledImage) -> bool {
    command.lease_hook(0) matches Some(owners) ==> forall|i:int| 0 <= i < owners.len() ==> {
        let owner = #[trigger] owners[i];
        crate::exec_runtime::installed_fd(image.3,owner.slot()) == Some(owner.description())
    }
}

proof fn install_direct(command:&Command,table:DescriptorTable,image:InstalledImage)
    requires native_parent::direct_enabled(command,table), transfer(Ok(image),Ok(()),table),
    ensures direct_inputs(command,image),
{
    if let Some(owners) = command.lease_hook(0) {
        assert forall|i:int| 0 <= i < owners.len() implies {
            let owner = #[trigger] owners[i];
            crate::exec_runtime::installed_fd(image.3,owner.slot()) == Some(owner.description())
        } by {
            crate::exec_runtime::installed_descriptor(image,(table,image.4),image.5,owners[i].slot());
        }
    }
}

spec fn matching_end<T:DirectTail>(observed:End<T::Error>, pid:i32, command:&Command, streams:&ChildPipes, env:Option<Env>, effects:Seq<Effect>, end:End<T::Error>) -> bool {
    ||| (end matches End::Replaced(image) && after_remapping::<T::Task>(effects,streams,command,env,Ok(()))
        && (effects.last() matches Effect::Exec(program,argv,lookup,Ok(installed))
            && lookup.reports::<T::Task>(program,argv,Ok(installed))
            && (program,argv) == (command.line.program(),command.line.argv())
            && installed == image@ && installed.5.0 == pid && direct_inputs(command,installed)
            && (env matches Some(rows) ==> environment_replaced(installed,rows@))))
    ||| exists|errno:i32| #[trigger] tail_failure::<T>(observed,command,effects,end,errno)
        && after_remapping::<T::Task>(effects,streams,command,env,Err(errno))
}

pub(crate) proof fn early_nul<L:InPlace>(before:&L,after:&L,command:Command,
    steps:Seq<ExecStep<L::Error>>,failure:Failure<L::Error>)
    requires command.saw_nul, in_place(before,after,command,steps,End::Failure(failure)),
    ensures steps.len() == 0, failure is Nul, after == before,
{}

pub(crate) open spec fn image_arguments<T:Execution>(program:Seq<u8>,argv:execvp::Words,
    image:InstalledImage,lookup:Lookup) -> bool {
    &&& lookup.reports::<T>(program,argv,Ok(image))
    &&& if lookup.calls.last().origin is Shell {
        let previous = lookup.calls[lookup.calls.len()-2];
        &&& family::<T>() is Gnu && lookup.calls.len() >= 2
        &&& previous.reply() == Err(execvp::ENOEXEC) && image.0 == b"/bin/sh"@
        &&& crate::quoting::word_bytes(image.1) == seq![b"/bin/sh"@,previous.path] + execvp::remaining_args(argv)
    } else { crate::quoting::word_bytes(image.1) == argv }
}

// The built-in Tool command has no caller closure capable of reporting a
// non-returning hook result. Its only non-returning branch installs the image.
pub(crate) proof fn direct_replacement<L:InPlace>(before:&L,after:&L,command:&Command,
    steps:Seq<ExecStep<L::Error>>,end:End<L::Error>,restore:Option<crate::caller::CallerState>)
    requires in_place(before,after,*command,steps,end), !(end is Failure), command.tool_caller(restore),
    ensures !command.saw_nul, end is Replaced, steps.len() >= 3, steps[2] is Run,
        ({
            let image = end->Replaced_0@;
            let effects = steps[2]->Run_3@;
            &&& image.5.0 == before.tail().pid() && direct_inputs(command,image)
            &&& effects.len() > 0
            &&& effects.last() matches Effect::Exec(program,argv,lookup,Ok(installed))
                && installed == image && (program,argv) == (command.line.program(),command.line.argv())
                && image_arguments::<L::Task>(program,argv,image,lookup)
        }),
{
    assert(steps[0] is Prepare && steps[0]->Prepare_0 is Ok);
    let effects = steps[2]->Run_3@;
    if failed_caller(command,effects) {
        let i = effects.last()->Hook_0 as int;
        let first = if restore is Some {1int} else {0int};
        if i >= first { assert(command.fork_fields().1[i] == native_pipes::Capture::Lease(command.captures()[i-first])); }
        assert(false);
    }
    assert(end is Replaced);
    let lookup = effects.last()->Exec_2;
    let source = lookup.source;
    execvp::transferred(source.abi,source.observed_path(),command.line.program(),command.line.argv(),
        lookup.context,execvp::stack_limit(source.stackblock_bytes),source.errno,lookup.calls);
}

fn run_in_place<L:InPlace>(io:&mut L, command:Command, prepared:ChildPipes, rows:Option<&Env>,
    guard:&usize) -> (r:(End<L::Error>,Command))
    requires old(io).history().last() == ExecStep::Lock(*guard), admissible_native(&command), !command.saw_nul, old(io).tail().pid() > 0,
        live_override(rows),
    ensures final(io).stdio_cut() == old(io).stdio_cut(),
        final(io).tail().trace() == old(io).tail().trace()
            + final(io).tail().trace().skip(old(io).tail().trace().len() as int),
        final(io).history() == old(io).history().push(
            ExecStep::Run(prepared,match rows { Some(env)=>Some(*env),None=>None },*guard,
                Ghost(final(io).tail().trace().skip(old(io).tail().trace().len() as int)),r.0)),
        final(io).tail().pid() == old(io).tail().pid(),
        same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        exists|terminal:DescriptorTable| #[trigger] routed::<L::Tail>(old(io).tail().table(),terminal,&prepared,&command,borrowed(rows),
            final(io).tail().trace().skip(old(io).tail().trace().len() as int),final(io).tail().native_calls())
            && final(io).tail().table() == child_return(terminal,&prepared,r.0),
        native_parent::armed_after(&command,&r.1,final(io).tail().trace().skip(old(io).tail().trace().len() as int)),
        matching_end::<L::Tail>(final(io).tail().hook_end(),final(io).tail().pid(),&command,&prepared,borrowed(rows),
            final(io).tail().trace().skip(old(io).tail().trace().len() as int),r.0),
{
    let ghost original = command;
    let tail = io.scope(&prepared,guard);
    let ghost before = tail.trace();
    let (tail,command,reply) = child(tail,&prepared,command,rows);
    let end = match reply {
        Ok(()) => End::Replaced(Ghost(installed_image(&tail))),
        Err(StageError::Native(error)) => End::Failure(Failure::Native(L::Error::from_errno(error))),
        Err(StageError::Hook(error)) =>
            tail.callback_end(error,&command),
    };
    proof {
        let seen = tail.trace().skip(before.len() as int);
        assert(tail.trace() =~= before + seen);
        let env = borrowed(rows);
        assert(after_remapping::<L::Task>(seen,&prepared,&original,env,code(reply)));
        assert(seen.len() > 0);
        assert(seen.last() == tail.trace().last());
        match reply {
            Ok(()) => {
                assert(successful_replacement(&tail,command.line.argv()));
                assert(end->Replaced_0@ == installed_image(&tail));
                install_direct(&original,tail.table(),installed_image(&tail));
                assert(tail.trace().last()->Exec_0 == command.line.program());
                assert(matching_end::<L::Tail>(tail.hook_end(),tail.pid(),&original,&prepared,borrowed(rows),seen,end));
            },
            Err(StageError::Native(error)) | Err(StageError::Hook(error)) => {
                assert(after_remapping::<L::Task>(seen,&prepared,&original,env,Err(error)));
                assert(failed_caller(&original,seen) == failed_caller(&command,tail.trace()));
                assert(tail_failure::<L::Tail>(tail.hook_end(),&original,seen,end,error));
                assert(exists|n:i32| #[trigger] tail_failure::<L::Tail>(tail.hook_end(),&original,seen,end,n)
                    && after_remapping::<L::Task>(seen,&prepared,&original,env,Err(n)));
            },
        }
        assert(matching_end::<L::Tail>(tail.hook_end(),tail.pid(),&original,&prepared,borrowed(rows),seen,end));
    }
    io.record(&prepared,rows,guard,tail,&end);
    (end,command)
}

}
