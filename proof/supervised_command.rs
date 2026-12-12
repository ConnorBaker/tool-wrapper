//! Refine the pinned Rust launcher's caller-supplied cwd and environment.

use crate::command_runtime::{CStringArray, os2c as checked};
use crate::command_setup::{self, Credentials};
use crate::exec_runtime::install_effects;
use crate::execvp;
use crate::inheritance::{DescriptorTable, Table};
use crate::native_group;
use crate::native_invocation::{self, Errno, InstalledImage, Running, libc};
use crate::native_pipes::{self, ChildPipes, Command, Prepare, Stdio, StdioPipes, native_parent};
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
    ($trace:expr, $ready:expr, $start:expr, $cwd:expr, $credentials:expr, $group:expr, $hooks:expr,
        $reply:expr, $initial:expr, $current:expr, $visited:expr) => {
        proof! {
            let setup = $ready@.skip($start.len() as int);
            let steps = $trace.skip($ready@.len() as int);
            assert($trace.skip($start.len() as int) =~= setup + steps + Seq::empty());
            if $reply is Err {
                join_stages(setup, steps, Seq::empty(), $cwd, $credentials, $group, $hooks, $reply);
                assert(steps == $visited@);
                native_parent::retain_hooks(&$initial,&$current,steps,setup,Seq::empty());
            }
        }
    };
}

macro_rules! check_exec_attempt {
    ($trace:expr, $ready:expr, $before:expr, $start:expr, $cwd:expr,
        $credentials:expr, $group:expr, $hooks:expr, $program:expr, $argv:expr, $env:expr, $reply:expr,
        $initial:expr, $current:expr, $visited:expr) => {
        proof! {
            let setup = $ready@.skip($start.len() as int);
            let steps = $before@.0.skip($ready@.len() as int);
            let tail = $trace.skip($before@.0.len() as int);
            let address = override_used(tail,$env);
            assert(tail =~= attempt($program@, $argv@, $before@.1, $before@.2, address, exec_outcome(tail,address)));
            let index = if $env is Some { 1int } else { 0int };
            assert(0 <= index < tail.len());
            assert(is_exec(tail[index],$reply));
            assert($before@.0.is_prefix_of($trace));
            assert($trace.skip($start.len() as int) =~= setup + steps + tail);
            assert(steps == $visited@);
            assert(native_parent::no_hook_events(tail)) by {
                assert forall|i:int| 0 <= i < tail.len() implies !(#[trigger] tail[i] is Hook) by {
                    native_tail_has_no_hooks($program@,$argv@,$before@.1,$before@.2,address,exec_outcome(tail,address),i);
                }
            }
            native_parent::retain_hooks(&$initial,&$current,steps,setup,tail);
            join_stages(setup, steps, tail, $cwd, $credentials, $group, $hooks, $reply);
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
    let mut i = 0;
    while i < s.len()
        invariant i <= s@.len(), forall|j: int| 0 <= j < i ==> #[trigger] s@[j] != 0,
        decreases s.len() - i,
    {
        if s[i] == 0 {
            proof { assert(s@[i as int] == 0); }
            return false;
        }
        i += 1;
    }
    true
}

fn append(to: &mut Bytes, from: &[u8])
    ensures final(to)@ == old(to)@ + from@,
{
    let ghost previous = to@;
    let mut i = 0;
    while i < from.len()
        invariant i <= from@.len(), to@ =~= previous + from@.take(i as int),
        decreases from.len() - i,
    {
        to.push(from[i]);
        i += 1;
        proof { assert(from@.take(i as int) =~= from@.take(i as int - 1).push(from@[i as int - 1])); }
    }
    proof { assert(from@.take(i as int) =~= from@); }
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
    let mut result = Vec::new();
    let mut i = start;
    while i < end
        invariant start <= i <= end <= input@.len(),
            result@ == input@.subrange(start as int, i as int),
        decreases end - i,
    {
        result.push(input[i]);
        i += 1;
        proof {
            assert(input@.subrange(start as int, i as int) =~=
                input@.subrange(start as int, i as int - 1).push(input@[i as int - 1]));
        }
    }
    result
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

spec fn lookup<T>(rows: Seq<(Bytes,T)>, key: Seq<u8>) -> Option<T>
    decreases rows.len(),
{
    if rows.len() == 0 { None }
    else if rows.last().0@ == key { Some(rows.last().1) }
    else { lookup(rows.drop_last(), key) }
}

spec fn lookup_in(rows: Seq<Entry>, key: Seq<u8>) -> Option<Seq<u8>> {
    match lookup(rows, key) { Some(value) => Some(value@), None => None }
}

spec fn lookup_after(rows: Seq<Entry>, edits: Seq<Edit>, key: Seq<u8>) -> Option<Seq<u8>> {
    match lookup(edits, key) {
        Some(Some(value)) => Some(value@),
        Some(None) => None,
        None => lookup_in(rows, key),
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

fn capture_inherited<M: Ordered>(result: &mut M, inherited: &[Entry])
    requires forall|key: Seq<u8>| #[trigger] old(result).binding(key) == None,
    ensures forall|key: Seq<u8>| #[trigger] final(result).binding(key) == lookup_in(inherited@, key),
{
    let mut i = 0;
    while i < inherited.len()
        invariant i <= inherited@.len(),
            forall|key: Seq<u8>| #[trigger] result.binding(key) == lookup_in(inherited@.take(i as int), key),
        decreases inherited.len() - i,
    {
        let (k, v) = &inherited[i];
        pinned!("inherited");
        proof {
            let prior = inherited@.take(i as int);
            let next = inherited@.take(i as int + 1);
            assert(next.drop_last() =~= prior);
            assert(next.last() == inherited@[i as int]);
            assert forall|key: Seq<u8>| #[trigger] result.binding(key) == lookup_in(next, key) by {
                reveal_with_fuel(lookup, 2);
            }
        }
        i += 1;
    }
    proof { assert(inherited@.take(i as int) =~= inherited@); }
}

fn apply_edits<M: Ordered>(result: &mut M, edits: &[Edit], Ghost(base): Ghost<Seq<Entry>>)
    requires forall|key: Seq<u8>| #[trigger] old(result).binding(key) == lookup_in(base, key),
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
    inherited: Vec<Entry>,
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
        let mut k = Vec::new();
        append(&mut k, &env[i].0);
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

pub(super) closed spec fn environment(env: &Environment, native: Option<Env>) -> bool {
    match native {
        None => !env.overrides(),
        Some(values) => env.overrides() && values.terminated() && exists|rows: Seq<Entry>|
            captured(env, rows) && serialized(values, rows),
    }
}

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

pub(super) trait InPlace {
    type Error;
    type Tail: DirectTail<Error=Self::Error>;
    type Stdio: Prepare<Error=Self::Error>;
    spec fn tail(&self) -> Self::Tail;
    spec fn history(&self) -> Seq<ExecStep<Self::Error>>;

    fn stdio_scope(&self) -> (r: Self::Stdio)
        ensures r.table() == self.tail().table();

    fn record_stdio(&mut self, scope:Self::Stdio, reply:&Result<(StdioPipes,ChildPipes),Self::Error>)
        ensures final(self).history() == old(self).history().push(ExecStep::Prepare(*reply,Ghost(scope.table()))),
            final(self).tail().table() == scope.table(),
            final(self).tail().pid() == old(self).tail().pid(),
            final(self).tail().trace() == old(self).tail().trace(),
            final(self).tail().directory() == old(self).tail().directory(),
            final(self).tail().environ() == old(self).tail().environ();

    fn lock(&mut self) -> (out: usize)
        ensures final(self).history() == old(self).history().push(ExecStep::Lock(out)),
            final(self).tail() == old(self).tail();

    // View the same current process while its read guard lives.
    fn scope(&self, prepared: &ChildPipes, guard: &usize) -> (r: Self::Tail)
        requires self.history().last() == ExecStep::Lock(*guard),
        ensures r == self.tail();

    fn record(&mut self, prepared:&ChildPipes, rows: Option<&Env>, guard: &usize,
        operations: Self::Tail, end: &End<Self::Error>)
        requires old(self).history().last() == ExecStep::Lock(*guard),
            old(self).tail().trace().is_prefix_of(operations.trace()),
        ensures final(self).tail().pid() == operations.pid(),
            final(self).tail().trace() == operations.trace(),
            final(self).tail().hook_end() == operations.hook_end(),
            final(self).tail().table() == if *end is Failure || *end is Unwound {
                native_pipes::retire_child(operations.table(),prepared)
            } else { operations.table() },
            final(self).history() == old(self).history().push(ExecStep::Run(
                *prepared,match rows { Some(env) => Some(*env), None => None },*guard,
                Ghost(operations.trace().skip(old(self).tail().trace().len() as int)),*end));

    fn unlock(&mut self, guard: usize)
        ensures final(self).history() == old(self).history().push(ExecStep::Unlock(guard)),
            final(self).tail() == old(self).tail();

    fn drop_streams(&mut self, parent: StdioPipes)
        ensures final(self).history() == old(self).history().push(ExecStep::DropStreams(parent)),
            final(self).tail().table() == native_pipes::retire_parent(old(self).tail().table(),&parent),
            final(self).tail().pid() == old(self).tail().pid(),
            final(self).tail().hook_end() == old(self).tail().hook_end();
}

fn prepare<L:InPlace>(io:&mut L,command:&Command,default:Stdio,needs_stdin:bool)
    -> (r:Result<(StdioPipes,ChildPipes),L::Error>)
    requires default is Inherit, needs_stdin,
    ensures final(io).history() == old(io).history().push(ExecStep::Prepare(r,Ghost(final(io).tail().table()))),
        final(io).tail().pid() == old(io).tail().pid(),
        native_pipes::in_place_prepared(command,old(io).tail().table(),final(io).tail().table(),r),
{
    let mut scope = io.stdio_scope();
    let r = scope.prepare(command,default,needs_stdin);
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
    ensures out == end, final(io).tail().hook_end() == old(io).tail().hook_end(),
        final(io).history() == old(io).history() + cleanup(end,guard,parent),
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

pub(super) closed spec fn in_place<T:DirectTail>(tail:&T, command: Command,initial: DescriptorTable,
    steps: Seq<ExecStep<T::Error>>,end: End<T::Error>) -> bool {
    if rejected(command) {
        steps.len() == 0 && end == End::Failure(Failure::Nul)
    } else {
        &&& steps.len() > 0
        &&& match steps[0] {
            ExecStep::Prepare(r,prepared) =>
                native_pipes::in_place_prepared(&command,initial,prepared@,r)
                    && match r {
                        Err(error) => steps.len() == 1 && end == End::Failure(Failure::Native(error)),
                        Ok((parent,child)) =>
                            exists|guard:usize, env:Option<Env>, effects:Seq<Effect>| environment(&command.env,env)
                                && matching_end::<T>(tail.hook_end(),&command,&child,env,effects,end)
                                && steps == seq![steps[0],ExecStep::Lock(guard),
                                    ExecStep::Run(child,env,guard,Ghost(effects),end)] + cleanup(end,guard,parent),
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
            in_place(&final(io).tail(),self,old(io).tail().table(),final(io).history().skip(old(io).history().len() as int),r.0),
            refreshed(self,r.1,final(io).history().skip(old(io).history().len() as int)),
    {
        let ghost start = io.history();
        let ghost initial = self;
        pinned!("in-place")
    }
}

pub(super) closed spec fn admissible_native(command:&Command) -> bool {
    &&& (command.cwd_bytes() matches Some(path) ==> !nul(path))
    &&& command.line.live()
    &&& native_parent::direct_captures(command)
}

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
        in_place(&final(io).tail(),command,old(io).tail().table(),final(io).history().skip(old(io).history().len() as int),r.0),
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
    Hook(usize, usize, usize, (native_invocation::Image,native_invocation::Image), Result<(), i32>),
    InstallEnvironment(usize),
    Exec(Seq<u8>, Seq<Seq<u8>>, usize, usize, Result<InstalledImage,i32>),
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

pub(super) trait Child: ChildState {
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
            final(self).trace() == old(self).trace().push(Effect::InstallEnvironment(value));


    spec fn exec_context(&self) -> execvp::Context;
    spec fn native_calls(&self) -> Seq<execvp::Call>;
    spec fn libc(&self) -> execvp::Abi;

    // Read the live C array and the selected libc's thread-local state.
    fn exec_source(&self) -> (source: execvp::Source)
        ensures source.live(self.exec_context()), source.abi == self.libc(),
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
    fn record_exec(&mut self,program: &[u8],argv: &[Bytes],outcome: Ghost<Result<InstalledImage,i32>>)
        ensures final(self).directory() == old(self).directory(),
            final(self).pid() == old(self).pid(),
            final(self).environ() == old(self).environ(),
            final(self).table() == old(self).table(),
            final(self).trace() == old(self).trace().push(
                Effect::Exec(program@,execvp::argv_words(argv),
                    old(self).directory(),old(self).environ(),outcome@));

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
            &&& final(io).trace().last() is Exec
            &&& { let outcome = final(io).trace().last()->Exec_4;
            final(io).trace() == old(io).trace().push(
                Effect::Exec(program@,execvp::argv_words(argv),old(io).directory(),old(io).environ(),outcome))
            && transfer(outcome,r,old(io).table())
            && (outcome matches Ok(image) ==> image.5.0 == old(io).pid()
                && image.4 == execvp::installed_pipe(old(io).exec_context().ready.1)
                && environment_replaced(image,old(io).environment_at(old(io).environ()))) }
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
    io.record_exec(program,argv,installed);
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
    spec fn last_ok(&self,index:usize) -> bool;

    fn visit(&mut self, index:usize) -> (r: Result<(),i32>)
        requires index < old(self).limit(), old(self).valid(),
        ensures final(self).basis() == old(self).basis(), final(self).limit() == old(self).limit(), final(self).valid(),
            final(self).hook_log() == old(self).hook_log().push(final(self).hook_log().last()),
            r is Ok ==> final(self).last_ok(index),
            final(self).hook_log().last() matches Effect::Hook(observed,_,_,_,reply)
                && observed == index && reply == r;
}

pub(super) fn run_hooks<C: HookBatch>(io: &mut C, count: usize) -> (r: Result<(), i32>)
    requires count <= old(io).limit(), old(io).valid(),
    ensures final(io).basis() == old(io).basis(), final(io).limit() == old(io).limit(), final(io).valid(),
        old(io).hook_log().is_prefix_of(final(io).hook_log()),
        r is Ok && count > 0 ==> final(io).last_ok((count - 1) as usize),
        hook_run(final(io).hook_log().skip(old(io).hook_log().len() as int),count,r),
{
    let ghost start = io.hook_log();
    let mut index = 0;
    while index < count
        invariant index <= count <= io.limit(), io.limit() == old(io).limit(), io.basis() == old(io).basis(), io.valid(), start == old(io).hook_log(), start.is_prefix_of(io.hook_log()),
            io.hook_log().len() == start.len() + index,
            index > 0 ==> io.last_ok((index - 1) as usize),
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

pub(super) open spec fn used_rows<C:Child>(io:&C, env:Option<&Env>) -> Seq<Bytes> {
    match env { Some(rows) => rows@, None => io.environment_at(io.environ()) }
}

fn install<C: Child>(io: &mut C, maybe_envp: Option<&Env>) -> (saved: Option<usize>)
    requires live_override(maybe_envp),
    ensures final(io).directory() == old(io).directory(),
        final(io).pid() == old(io).pid(),
        final(io).table() == old(io).table(),
        final(io).environment_at(final(io).environ()) == used_rows(old(io),maybe_envp),
        final(io).exec_context().ready.1 == old(io).exec_context().ready.1,
        match maybe_envp {
            Some(_) => saved == Some(old(io).environ()) && final(io).environ() != 0
                && final(io).trace() == old(io).trace().push(Effect::InstallEnvironment(final(io).environ())),
            None => saved == None && final(io).environ() == old(io).environ()
                && final(io).trace() == old(io).trace(),
        },
{
    pinned!("install")
}

pub(super) closed spec fn attempt(program: Seq<u8>, argv: Seq<Bytes>, cwd: usize, inherited: usize,
    override_env: Option<usize>, outcome: Result<InstalledImage,i32>) -> Seq<Effect>
{
    let before = match override_env {
        Some(addr) => seq![Effect::InstallEnvironment(addr)],
        None => Seq::empty(),
    };
    let environ = override_env.unwrap_or(inherited);
    let call = Effect::Exec(program, argv.map_values(|word: Bytes| word@), cwd, environ, outcome);
    before.push(call) + if override_env is Some && outcome is Err {
        seq![Effect::InstallEnvironment(inherited)]
    } else { Seq::empty() }
}

proof fn native_tail_has_no_hooks(program:Seq<u8>,argv:Seq<Bytes>,cwd:usize,inherited:usize,
    address:Option<usize>, outcome:Result<InstalledImage,i32>,i:int)
    requires 0 <= i < attempt(program,argv,cwd,inherited,address,outcome).len(),
    ensures !(attempt(program,argv,cwd,inherited,address,outcome)[i] is Hook),
{}

pub(super) open spec fn exec_outcome(log:Seq<Effect>, env:Option<usize>) -> Result<InstalledImage,i32> {
    log[if env is Some { 1 } else { 0 }]->Exec_4
}

pub(super) closed spec fn override_used(log:Seq<Effect>, env:Option<&Env>) -> Option<usize> {
    if env is Some { Some(log.first()->InstallEnvironment_0) } else { None }
}

pub(super) open spec fn successful_replacement<C:Child>(child:&C,argv:execvp::Words) -> bool {
    child.trace().last() matches Effect::Exec(_,requested,_,_,outcome)
        && requested == argv
        && transfer(outcome,Ok(()),child.table())
        && outcome->Ok_0.5.0 == child.pid()
}

pub(super) open spec fn installed_image<C:Child>(child:&C) -> InstalledImage
    recommends child.trace().last() matches Effect::Exec(_,_,_,_,Ok(_)),
{
    child.trace().last()->Exec_4->Ok_0
}

pub(super) fn child_exec<C: Child>(io: &mut C, program: &[u8], argv: &[Bytes], env: Option<&Env>)
    -> (r: Result<(), i32>)
    requires execvp::live_arguments(program@,execvp::argv_words(argv)), live_override(env),
    ensures old(io).trace().is_prefix_of(final(io).trace()),
        final(io).directory() == old(io).directory(),
        final(io).pid() == old(io).pid(),
        final(io).table() == old(io).table(),
        r is Ok ==> successful_replacement(final(io),execvp::argv_words(argv)) && final(io).trace().last()->Exec_0 == program@,
        r is Ok ==> environment_replaced(installed_image(final(io)),used_rows(old(io),env)),
        r is Ok ==> installed_image(final(io)).4 == execvp::installed_pipe(old(io).exec_context().ready.1),
        {
            let tail = final(io).trace().skip(old(io).trace().len() as int);
            let address = override_used(tail,env);
            let outcome = exec_outcome(tail,address);
            &&& (address matches Some(pointer) ==> pointer != 0)
            &&& final(io).trace() == old(io).trace() + attempt(program@,argv@,old(io).directory(),
                old(io).environ(),address,outcome)
            &&& transfer(outcome,r,old(io).table())
        },
        r is Err ==> final(io).environ() == old(io).environ(),
        !(final(io).trace().last() is Hook),
{
    let saved = install(io, env);
    let ghost address = if env is Some { Some(io.environ()) } else { None };
    let reply = pinned!("exec");
    let ghost outcome = io.trace().last()->Exec_4;
    if let Err(_) = reply {
        if let Some(previous) = saved {
            io.write_environ(previous);
        }
    }
    proof {
        let tail = io.trace().skip(old(io).trace().len() as int);
        assert(io.trace() =~= old(io).trace() + attempt(
            program@, argv@, old(io).directory(), old(io).environ(), address, outcome));
        assert(address == override_used(tail,env));
        assert(exec_outcome(tail,address) == outcome);
    }
    reply
}

// The child can run a strict prefix of these phases. A returning failure
// preserves earlier effects and never starts a later phase.
spec fn staged(t: Seq<Effect>, cwd: Option<Seq<u8>>, credentials:Credentials, group:Option<i32>, hooks: usize, result: Result<(),i32>) -> bool {
    let n = if cwd is Some { 2int } else { 1int };
    &&& t.len() > 0
    &&& match t[0] {
        Effect::Credentials(log,Err(e)) => command_setup::completed(credentials,log,Err(e))
            && t.len() == 1 && result == Err(e),
        Effect::Credentials(log,Ok(())) => command_setup::completed(credentials,log,Ok(()))
            && match cwd {
            Some(path) => t.len() > 1 && match t[1] {
                Effect::ChangeDirectory(p,Err(e)) => p == path && t.len() == 2 && result == Err(e),
                Effect::ChangeDirectory(p,Ok(_)) => p == path && after_cwd(t.skip(n),group,hooks,result),
                _ => false,
            },
            None => after_cwd(t.skip(n),group,hooks,result),
        },
        _ => false,
    }
}

spec fn after_cwd(t: Seq<Effect>, group:Option<i32>, hooks: usize, result: Result<(),i32>) -> bool {
    &&& t.len() > 0
    &&& match t[0] {
        Effect::BeforeHooks(pgroup,Err(e),None) => pgroup == group && t.len() == 1 && result == Err(e),
        Effect::BeforeHooks(pgroup,Ok(()),Some(Err(e))) => pgroup == group && t.len() == 1 && result == Err(e),
        Effect::BeforeHooks(pgroup,Ok(()),Some(Ok(()))) => pgroup == group &&
            if t.len() <= hooks + 1 {
                result is Err && hook_run(t.skip(1),hooks,result)
            } else {
                hook_run(t.subrange(1,1 + hooks as int),hooks,Ok(()))
                && exists|i: int| 1 + hooks <= i < t.len() && is_exec(#[trigger] t[i], result)
            },
        _ => false,
    }
}

spec fn is_exec(event: Effect, result: Result<(),i32>) -> bool {
    event matches Effect::Exec(_, _, _, _, outcome) && match outcome {
        Ok(_) => result == Ok(()), Err(e) => result == Err(e),
    }
}

proof fn join_stages(prefix: Seq<Effect>, steps: Seq<Effect>, tail: Seq<Effect>,
    cwd: Option<&[u8]>, credentials:Credentials, group:Option<i32>, hooks: usize, result: Result<(),i32>)
    requires
        prefix.len() == if cwd is Some { 3nat } else { 2nat },
        prefix[0] matches Effect::Credentials(log,Ok(()))
            && command_setup::completed(credentials,log,Ok(())),
        prefix.last() == Effect::BeforeHooks(group,Ok(()),Some(Ok(()))),
        cwd matches Some(path) ==> (prefix[1] matches
            Effect::ChangeDirectory(p,Ok(_)) && p == path@),
        if tail.len() == 0 {
            result is Err && hook_run(steps,hooks,result)
        } else {
            hook_run(steps,hooks,Ok(())) &&
                exists|i: int| 0 <= i < tail.len() && is_exec(#[trigger] tail[i], result)
        },
    ensures staged(prefix + steps + tail,match cwd { Some(path) => Some(path@), None => None },credentials,group,hooks,result),
{
    let n = prefix.len() - 1;
    let events = (prefix + steps + tail).skip(n);
    let combined = prefix + steps + tail;
    assert(events =~= seq![prefix.last()] + steps + tail);
    if tail.len() == 0 {
        assert(events.skip(1) =~= steps);
    } else {
        assert(events.subrange(1,1 + hooks as int) =~= steps);
        let i = choose|i: int| 0 <= i < tail.len() && is_exec(#[trigger] tail[i], result);
        assert(events[i + hooks as int + 1] == tail[i]);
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

spec fn after_remapping(t:Seq<Effect>, streams:&ChildPipes, cwd:Option<Seq<u8>>, credentials:Credentials, group:Option<i32>, hooks:usize,
    result:Result<(),i32>) -> bool {
    &&& t.len() > 0
    &&& t[0] matches Effect::StreamRemap(sources,_,reply) && sources == streams.sources()
        && match reply {
            Ok(()) => staged(t.skip(1),cwd,credentials,group,hooks,result),
            Err(err) => t.len() == 1 && result == Err(err),
        }
}

proof fn join_remapping(original: Seq<Effect>, ready: Seq<Effect>, end: Seq<Effect>,
    streams: &ChildPipes, cwd: Option<Seq<u8>>, credentials: Credentials, group: Option<i32>, hooks: usize, r: Result<(),i32>)
    requires ready.len() == original.len() + 1,
        ready.is_prefix_of(end),
        ready.last() matches Effect::StreamRemap(sources,_,Ok(())) && sources == streams.sources(),
        staged(end.skip(ready.len() as int),cwd,credentials,group,hooks,r),
    ensures after_remapping(end.skip(original.len() as int),streams,cwd,credentials,group,hooks,r),
{
    let all = end.skip(original.len() as int);
    assert(all[0] == ready.last());
    assert(all.skip(1) =~= end.skip(ready.len() as int));
}

// These verification views thread the same command and process to expose
// Rust's mutable borrow of the callback vector to the common visitor.
fn after_streams<C: DirectTail>(mut io:C, command:Command, env:Option<&Env>)
    -> (r:(C,Command,Result<(),StageError>))
    requires io.pid() > 0, admissible_native(&command), live_override(env),
    ensures io.trace().is_prefix_of(r.0.trace()), r.0.pid() == io.pid(),
        same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        native_parent::armed_after(&command,&r.1,r.0.trace().skip(io.trace().len() as int)),
        staged(r.0.trace().skip(io.trace().len() as int),command.cwd_bytes(),
            command.credentials,command.pgroup,command.hooks.len(),code(r.2)),
        r.2 is Ok ==> successful_replacement(&r.0,command.line.argv())
            && r.0.trace().last()->Exec_0 == command.line.program(),
        r.2 is Ok ==> (env matches Some(rows) ==> environment_replaced(installed_image(&r.0),rows@)),
        r.2 matches Err(StageError::Hook(e)) ==> (
            r.0.trace().last() matches Effect::Hook(_,_,_,_,Err(observed)) && observed == e),
        r.2 matches Err(StageError::Native(_)) ==> !(r.0.trace().last() is Hook),
{
    let ghost start = io.trace();
    let ghost original = command;
    let cwd = command.get_cwd();
    let hooks = command.hooks.len();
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
    requires io.pid() > 0, admissible_native(&command), live_override(env),
    ensures io.trace().is_prefix_of(r.0.trace()), r.0.pid() == io.pid(),
        same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        native_parent::armed_after(&command,&r.1,r.0.trace().skip(io.trace().len() as int)),
        after_remapping(r.0.trace().skip(io.trace().len() as int),streams,command.cwd_bytes(),
            command.credentials,command.pgroup,command.hooks.len(),code(r.2)),
        r.2 is Ok ==> successful_replacement(&r.0,command.line.argv())
            && r.0.trace().last()->Exec_0 == command.line.program(),
        r.2 is Ok ==> (env matches Some(rows) ==> environment_replaced(installed_image(&r.0),rows@)),
        r.2 matches Err(StageError::Hook(e)) ==> (
            r.0.trace().last() matches Effect::Hook(_,_,_,_,Err(observed)) && observed == e),
        r.2 matches Err(StageError::Native(_)) ==> !(r.0.trace().last() is Hook),
{
    let ghost original = io.trace();
    let remapped = pinned!("remap");
    if let Err(error) = remapped {
        proof {
            let prefix = io.trace().skip(original.len() as int);
            native_parent::no_hooks(&command,&command);
            assert(prefix =~= seq![io.trace().last()]);
            native_parent::retain_hooks(&command,&command,Seq::empty(),prefix,Seq::empty());
        }
        return (io,command,Err(StageError::Native(error)));
    }
    let ghost ready = io.trace();
    let ghost configured = command;
    let (io,command,reply) = after_streams(io,command,env);
    proof {
        join_remapping(original,ready,io.trace(),streams,configured.cwd_bytes(),configured.credentials,
            configured.pgroup,configured.hooks.len(),code(reply));
        let prefix = seq![ready.last()];
        let remainder = io.trace().skip(ready.len() as int);
        assert(io.trace().skip(original.len() as int) =~= prefix + remainder + Seq::empty());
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
    Option<InstalledImage>);
pub(super) type SignalFrame = (Seq<Effect>,usize,Seq<native_pipes::Move>,i32,Seq<(i32,i32)>);

fn configure_final<C:DirectTail>(io:&mut C,command:&native_pipes::Command) -> (r:Result<(),i32>)
    requires old(io).pid() > 0,
    ensures final(io).pid() == old(io).pid(), final(io).table() == old(io).table(),
        final(io).directory() == old(io).directory(), final(io).environ() == old(io).environ(),
        final(io).moves() == old(io).moves(), final(io).frame().0 == old(io).frame().0,
        final(io).installed() == old(io).installed(),
        final(io).requests() == match command.pgroup {
            Some(pgid) => old(io).requests().push((0,pgid)), None => old(io).requests(),
        },
        match r {
            Ok(()) => final(io).image().1 == libc::SIG_DFL && !(final(io).errno_state() is Pending)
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
    + native_group::Child<Frame=GroupFrame> + native_invocation::Linux<Auxiliary=SignalFrame>
    + native_parent::CallerHooks
{
    type Error;
    spec fn error(errno:i32) -> Self::Error;
    spec fn raw_os_error(error:Self::Error) -> Option<i32>;
    // Last whole caller outcome, unchanged by recording or dropping stream owners.
    spec fn hook_end(&self) -> End<Self::Error>;

    fn observe_group_frame(&self)
        ensures self.group_frame() == (credential_frame(self),self.image(),self.frame().0,self.installed());

    fn observe_signal_frame(&self)
        ensures self.image().0 == self.table(), self.frame().0.0 == self.pid(),
            self.frame().0.1 == self.directory(), self.image().1 != libc::SIG_ERR,
            self.frame().1 == (self.trace(),self.environ(),self.moves(),self.group(),self.requests());

    fn record_final(&mut self,group:Option<i32>,configured:Result<(),i32>,signal:Option<Result<(),i32>>)
        ensures final(self).pid() == old(self).pid(), final(self).table() == old(self).table(),
            final(self).directory() == old(self).directory(), final(self).environ() == old(self).environ(),
            final(self).moves() == old(self).moves(), final(self).group() == old(self).group(),
            final(self).requests() == old(self).requests(), final(self).image() == old(self).image(),
            final(self).errno_state() == old(self).errno_state(),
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
            final(self).trace() == ready@ + visited@, final(self).hook_end() == old(self).hook_end();

    fn errno_error(&self, errno:i32) -> (r: Self::Error)
        ensures r == Self::error(errno), Self::raw_os_error(r) == Some(errno);

    // Observe Rust's whole error at the failed closure. Only a caller
    // callback may have an outcome other than the operation's OS error.
    fn callback_end(&self,errno:i32, command:&Command) -> (r: End<Self::Error>)
        requires self.trace().last() matches Effect::Hook(_,_,_,_,Err(e)) && e == errno,
        ensures if failed_caller(command,self.trace()) {
            r == self.hook_end() && r != End::Failure(Failure::Nul)
        } else { r matches End::Failure(Failure::Native(error)) && error == Self::error(errno) && Self::raw_os_error(error) == Some(errno) };
}

pub(super) open spec fn failed_caller(command:&Command, effects:Seq<Effect>) -> bool {
    let hooks = command.fork_fields().1;
    &&& effects.len() > 0
    &&& effects.last() matches Effect::Hook(index,_,_,_,Err(_))
        && index < hooks.len() && hooks[index as int] is Caller
}

pub(super) open spec fn os_failure<T:DirectTail + ?Sized>(end:End<T::Error>, errno:i32) -> bool {
    end matches End::Failure(Failure::Native(error))
        && error == T::error(errno) && T::raw_os_error(error) == Some(errno)
}

spec fn tail_failure<T:DirectTail>(observed_end:End<T::Error>, command:&Command, effects:Seq<Effect>, end:End<T::Error>, errno:i32) -> bool {
    if failed_caller(command,effects) {
        effects.last() matches Effect::Hook(_,_,_,_,Err(observed)) && observed == errno
            && end == observed_end && end != End::Failure(Failure::Nul)
    } else { os_failure::<T>(end,errno) }
}

spec fn matching_end<T:DirectTail>(observed:End<T::Error>, command:&Command, streams:&ChildPipes, env:Option<Env>, effects:Seq<Effect>, end:End<T::Error>) -> bool {
    let cwd = command.cwd_bytes();
    ||| (end matches End::Replaced(image) && after_remapping(effects,streams,cwd,command.credentials,command.pgroup,command.hooks.len(),Ok(()))
        && (effects.last() matches Effect::Exec(program,argv,_,_,Ok(installed))
            && (program,argv) == (command.line.program(),command.line.argv())
            && installed == image@
            && (env matches Some(rows) ==> environment_replaced(installed,rows@))))
    ||| exists|errno:i32| #[trigger] tail_failure::<T>(observed,command,effects,end,errno)
        && after_remapping(effects,streams,cwd,command.credentials,command.pgroup,command.hooks.len(),Err(errno))
}

fn run_in_place<L:InPlace>(io:&mut L, command:Command, prepared:ChildPipes, rows:Option<&Env>,
    guard:&usize) -> (r:(End<L::Error>,Command))
    requires old(io).history().last() == ExecStep::Lock(*guard), admissible_native(&command), old(io).tail().pid() > 0,
        live_override(rows),
    ensures final(io).history() == old(io).history().push(
            ExecStep::Run(prepared,match rows { Some(env)=>Some(*env),None=>None },*guard,
                Ghost(final(io).tail().trace().skip(old(io).tail().trace().len() as int)),r.0)),
        final(io).tail().pid() == old(io).tail().pid(),
        same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        native_parent::armed_after(&command,&r.1,final(io).tail().trace().skip(old(io).tail().trace().len() as int)),
        matching_end::<L::Tail>(final(io).tail().hook_end(),&command,&prepared,crate::launch_channel::borrowed(rows),
            final(io).tail().trace().skip(old(io).tail().trace().len() as int),r.0),
{
    let ghost original = command;
    let tail = io.scope(&prepared,guard);
    let ghost before = tail.trace();
    let (tail,command,reply) = child(tail,&prepared,command,rows);
    let end = match reply {
        Ok(()) => End::Replaced(Ghost(installed_image(&tail))),
        Err(StageError::Native(error)) => End::Failure(Failure::Native(tail.errno_error(error))),
        Err(StageError::Hook(error)) =>
            tail.callback_end(error,&command),
    };
    proof {
        let seen = tail.trace().skip(before.len() as int);
        let directory = original.cwd_bytes();
        let hooks = original.hooks.len();
        assert(after_remapping(seen,&prepared,directory,original.credentials,original.pgroup,hooks,code(reply)));
        assert(seen.len() > 0);
        assert(seen.last() == tail.trace().last());
        match reply {
            Ok(()) => {
                assert(successful_replacement(&tail,command.line.argv()));
                assert(end->Replaced_0@ == installed_image(&tail));
                assert(tail.trace().last()->Exec_0 == command.line.program());
                assert(matching_end::<L::Tail>(tail.hook_end(),&original,&prepared,crate::launch_channel::borrowed(rows),seen,end));
            },
            Err(StageError::Native(error)) | Err(StageError::Hook(error)) => {
                assert(after_remapping(seen,&prepared,directory,original.credentials,original.pgroup,hooks,Err(error)));
                assert(failed_caller(&original,seen) == failed_caller(&command,tail.trace()));
                assert(tail_failure::<L::Tail>(tail.hook_end(),&original,seen,end,error));
                assert(exists|n:i32| #[trigger] tail_failure::<L::Tail>(tail.hook_end(),&original,seen,end,n)
                    && after_remapping(seen,&prepared,directory,original.credentials,original.pgroup,hooks,Err(n)));
            },
        }
        assert(matching_end::<L::Tail>(tail.hook_end(),&original,&prepared,crate::launch_channel::borrowed(rows),seen,end));
    }
    io.record(&prepared,rows,guard,tail,&end);
    (end,command)
}

}
