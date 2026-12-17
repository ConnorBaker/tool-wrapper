//! Refine the pinned Rust launcher's caller-supplied cwd and environment.

use crate::child::WaitError;
use crate::command_runtime::{CStringArray, CommandLine, os2c as checked};
use crate::command_setup;
use crate::exec_runtime::install_effects;
use crate::execvp::{self, Observed};
use crate::inheritance::{DescriptorTable, HookTarget, Table};
use crate::launch_channel::borrowed;
use crate::native_group;
use crate::native_invocation::{self, Errno, InstalledImage, Running, libc};
use crate::native_pipes::native_parent::CallerHooks;
use crate::native_pipes::{self, ChildPipes, Command, StdioPipes, native_parent};
use crate::native_stdio_guard::LaunchError;
use crate::native_task::{Execution, Participant};
use crate::staged::OpenFile;
use vstd::prelude::*;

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

spec fn separator(word: Seq<u8>, i: int) -> bool {
    1 <= i < word.len() && word[i] == b'='
}

spec fn first_separator(word: Seq<u8>, i: int) -> bool {
    separator(word, i) && forall|j: int| 1 <= j < i ==> !separator(word, j)
}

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

pub(super) closed spec fn rejected(c: Command) -> bool {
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
    type Stdio: native_pipes::Linux<Error=Self::Error,Task=Self::Task>;
    // The stdio cut at handoff remains available after remap and cleanup.
    spec fn stdio_start(&self) -> Self::Stdio;
    spec fn stdio_cut(&self) -> Self::Stdio;
    spec fn tail(&self) -> Self::Tail;
    spec fn history(&self) -> Seq<ExecStep<Self::Error>>;

    // std captures environment edits and rejects NULs before preparing
    // streams. A ready call owns the read guard and both sets of pipes.
    fn admit_overlay(&mut self, command:Command)
        -> (r:(Command,Result<(StdioPipes,ChildPipes,Option<Env>,usize),Failure<Self::Error>>))
        where Self: Sized
        ensures r.0 == (Command { saw_nul: rejected(command), ..command }),
            old(self).stdio_start().table() == old(self).tail().table(),
            final(self).tail().pid() == old(self).tail().pid(),
            final(self).tail().trace() == old(self).tail().trace(),
            final(self).tail().native_calls() == old(self).tail().native_calls(),
            final(self).tail().directory() == old(self).tail().directory(),
            final(self).tail().environ() == old(self).tail().environ(),
            (match r.1 {
                Err(Failure::Nul) => rejected(command) && *final(self) == *old(self),
                Err(Failure::Native(error)) => !rejected(command)
                    && final(self).tail().table() == old(self).tail().table()
                    && native_pipes::in_place_prepared(&command,&old(self).stdio_start(),&final(self).stdio_cut(),Err(error))
                    && final(self).history() == old(self).history().push(ExecStep::Prepare(Err(error),Ghost(final(self).stdio_cut().table()))),
                Ok((parent,child,env,guard)) => !rejected(command) && environment(&command.env,env)
                    && final(self).stdio_cut().table() == final(self).tail().table()
                    && native_pipes::in_place_prepared(&command,&old(self).stdio_start(),&final(self).stdio_cut(),Ok((parent,child)))
                    && final(self).history() == old(self).history().push(ExecStep::Prepare(Ok((parent,child)),Ghost(final(self).tail().table())))
                        .push(ExecStep::Lock(guard)),
            });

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

    // On return or unwind std releases its env guard before its unused
    // parent endpoints. Replacement and abort have no cleanup continuation.
    fn finish(&mut self,parent:StdioPipes,guard:usize,end:&End<Self::Error>)
        ensures final(self).tail().pid() == old(self).tail().pid(),
            final(self).stdio_cut() == old(self).stdio_cut(), final(self).tail().hook_end() == old(self).tail().hook_end(),
            final(self).history() == old(self).history() + cleanup(*end,guard,parent),
            final(self).tail().trace() == old(self).tail().trace(),
            final(self).tail().native_calls() == old(self).tail().native_calls(),
            final(self).tail().table() == parent_return(old(self).tail().table(),&parent,*end);
}

pub(super) closed spec fn cleanup<E>(end: End<E>,guard: usize,parent: StdioPipes) -> Seq<ExecStep<E>> {
    match end {
        End::Failure(_) | End::Unwound => seq![ExecStep::Unlock(guard),ExecStep::DropStreams(parent)],
        _ => Seq::empty(),
    }
}

spec fn child_return<E>(table:DescriptorTable,child:&ChildPipes,end:End<E>) -> DescriptorTable {
    if end is Failure || end is Unwound { native_pipes::retire_child(table,child) } else { table }
}

pub(super) closed spec fn parent_return<E>(table:DescriptorTable,parent:&StdioPipes,end:End<E>) -> DescriptorTable {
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

pub(super) fn in_place_exec<L: InPlace>(command: Command,io: &mut L)
    -> (r: (End<L::Error>,Command))
    requires admissible_native(&command), old(io).tail().pid() > 0,
    ensures old(io).history().is_prefix_of(final(io).history()),
        in_place(old(io),final(io),command,final(io).history().skip(old(io).history().len() as int),r.0),
        refreshed(command,r.1,final(io).history().skip(old(io).history().len() as int)),
{
    let ghost start = io.history();
    let ghost initial = command;
    let (command,admitted) = io.admit_overlay(command);
    let (parent,child,env,guard) = match admitted {
        Ok(ready) => ready,
        Err(failure) => {
            proof { native_parent::no_hooks(&initial,&command); }
            return (End::Failure(failure),command);
        }
    };
    let ghost prepared = io.tail().table();
    let ghost before = io.tail().trace().len();
    let ghost captured = command;
    let (end,command) = run_in_place(io,command,child,env.as_ref(),&guard);
    let ghost effects = io.tail().trace().skip(before as int);
    io.finish(parent,guard,&end);
    proof {
        check_run(start,io.history(),&command.env,prepared,env,parent,child,guard,end,effects);
        native_parent::same_hooks(&initial,&captured,&command,effects);
    }
    (end,command)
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
    requires command.line.readable(), command.cwd is None, command.line.rejects() == command.saw_nul,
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

impl Command {
    fn cwd(&mut self, dir: &[u8])
        ensures final(self).saw_nul == (old(self).saw_nul || nul(dir@)),
            final(self).cwd matches Some(path) && path@ == crate::command_runtime::native_word(dir@),
    {
        self.cwd = Some(checked(dir,&mut self.saw_nul));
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

pub(super) trait ImageState: ChildState + Participant + execvp::Observed {
    spec fn environment_at(&self,address:usize) -> Seq<Bytes>;
    spec fn exec_context(&self) -> execvp::Context;
}

pub(super) trait Child: ImageState {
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

    // Observe std's post-hook environment substitution and the linked libc
    // call. The installed image is derived from the recorded kernel attempts.
    fn lookup(&mut self, line: &CommandLine, env: Option<&Env>) -> (r: Result<(), i32>)
        requires line.live(), live_override(env),
        ensures observed_lookup(old(self),final(self),(line.program(),line.argv()),borrowed(env),r);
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

pub(super) open spec fn hook_prefix(events: Seq<Effect>, limit: usize) -> bool {
    &&& events.len() <= limit
    &&& forall|i: int| 0 <= i < events.len() ==>
        ((#[trigger] events[i]) matches Effect::Hook(index,_, _, _, Ok(())) && index == i)
}

pub(super) open spec fn hook_run(events: Seq<Effect>, count: usize, reply: Result<(),i32>) -> bool {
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

pub(super) open spec fn live_override(env:Option<&Env>) -> bool {
    env matches Some(rows) ==> rows.terminated()
}

pub(super) open spec fn used_rows<C:ImageState + ?Sized>(io:&C, env:Option<Env>) -> Seq<Bytes> {
    match env { Some(rows) => rows@, None => io.environment_at(io.environ()) }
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

// The lookup observes the actual post-hook child. The raw suffix supplies
// the libc reply and exact errno; std restores the old pointer on failure.
pub(super) open spec fn observed_lookup<C:ImageState + ?Sized>(
    before:&C, after:&C, requested:(Seq<u8>,execvp::Words), env:Option<Env>, r:Result<(),i32>,
) -> bool {
    let tail = after.trace().skip(before.trace().len() as int);
    let address = override_used(tail,env);
    let call = exec_event(tail,address);
    &&& before.trace().is_prefix_of(after.trace())
    &&& after.directory() == before.directory() && after.pid() == before.pid()
    &&& after.table() == before.table() && after.moves() == before.moves()
    &&& after.environ() == (if r is Err { before.environ() } else { address.unwrap_or(before.environ()) })
    &&& address matches Some(pointer) ==> pointer != 0
    &&& after.trace() == before.trace() + attempt(before.environ(),address,call)
    &&& before.native_calls().is_prefix_of(after.native_calls())
    &&& call matches Effect::Exec(file,args,lookup,outcome)
        && (file,args) == requested
        && lookup.source.abi == family::<C::Task>() && lookup.source.live(lookup.context)
        && lookup.context.process.0 == before.pid() && lookup.context.process.1 == before.directory()
        && lookup.context.ready == (before.table(),before.exec_context().ready.1)
        && lookup.context.envp == address.unwrap_or(before.environ())
        && lookup.context.environment == used_rows(before,env).map_values(|row:Bytes| row@)
        && lookup.calls == after.native_calls().skip(before.native_calls().len() as int)
        && lookup.source.report(file,args,lookup.context,lookup.calls,r)
        && outcome == match r { Err(error) => Err(error), Ok(()) => lookup.calls.last().result }
}

pub(super) open spec fn lookup_from<C:Child>(
    before:&C, after:&C, requested:(Seq<u8>,execvp::Words), env:Option<Env>, r:Result<(),i32>,
) -> bool {
    let tail = after.trace().skip(before.trace().len() as int);
    let call = exec_event(tail,override_used(tail,env));
    &&& observed_lookup(before,after,requested,env,r)
    &&& (r is Err ==> after.environ() == before.environ())
    &&& !(after.trace().last() is Hook)
    &&& transfer(call->Exec_3,r,before.table())
    &&& command_attempt::<C::Task>(tail,requested,env,r)
}

pub(super) fn child_exec<C: Child>(io: &mut C, line: &CommandLine, env: Option<&Env>)
    -> (r: Result<(), i32>)
    requires line.live(), live_override(env),
    ensures lookup_from(old(io),final(io),(line.program(),line.argv()),borrowed(env),r),
        r is Ok ==> successful_replacement(final(io),line.argv()) && final(io).trace().last()->Exec_0 == line.program(),
        r is Ok ==> environment_replaced(installed_image(final(io)),used_rows(old(io),borrowed(env))),
        r is Ok ==> installed_image(final(io)).4 == execvp::installed_pipe(old(io).exec_context().ready.1),
{
    let reply = io.lookup(line,env);
    proof {
        let request = (line.program(),line.argv());
        assert(observed_lookup(old(io),io,request,borrowed(env),reply));
        let tail = io.trace().skip(old(io).trace().len() as int);
        let address = override_used(tail,borrowed(env));
        let event = exec_event(tail,address);
        assert(event matches Effect::Exec(_,_,_,_));
        let lookup = event->Exec_2;
        assert(lookup.source.report(request.0,request.1,lookup.context,lookup.calls,reply));
        assert(tail =~= attempt(old(io).environ(),address,event));
        reveal(attempt);
        reveal(environment_replaced);
        reveal(command_attempt);
        if let Ok(unit) = reply {
            assert(unit == ());
            assert(reply == Ok(()));
            let source = lookup.source;
            execvp::transferred(source.abi,source.observed_path(),line.program(),line.argv(),
                lookup.context,execvp::stack_limit(source.stackblock_bytes),source.errno,lookup.calls);
            let image = event->Exec_3->Ok_0;
            assert(install_effects(image,(lookup.context.ready.0,image.4),image.5));
        }
        assert(command_attempt::<C::Task>(tail,request,borrowed(env),reply));
        assert(lookup_from(old(io),io,request,borrowed(env),reply));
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
        Effect::BeforeHooks(pgroup,Err(e),None) => pgroup is Some && pgroup == group && t.len() == 1 && result == Err(e),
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

pub(super) closed spec fn ready_for_hooks(prefix:Seq<Effect>,command:&Command) -> bool {
    &&& prefix.len() == if command.cwd_bytes() is Some { 3nat } else { 2nat }
    &&& prefix[0] matches Effect::Credentials(log,Ok(()))
        && command_setup::completed(command.credentials,log,Ok(()))
    &&& prefix.last() == Effect::BeforeHooks(command.pgroup,Ok(()),Some(Ok(())))
    &&& command.cwd_bytes() matches Some(path) ==> (prefix[1] matches
        Effect::ChangeDirectory(p,Ok(_)) && p == path)
}

proof fn join_stages<T:Execution>(prefix:Seq<Effect>,steps:Seq<Effect>,tail:Seq<Effect>,
    command:&Command,env:Option<Env>,result:Result<(),i32>)
    requires
        ready_for_hooks(prefix,command),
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

pub(super) closed spec fn after_remapping<T:Execution>(t:Seq<Effect>,streams:&ChildPipes,command:&Command,env:Option<Env>,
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
fn after_preparation<C: DirectTail>(mut io:C, command:Command, env:Option<&Env>, start:Ghost<Seq<Effect>>)
    -> (r:(C,Command,Result<(),StageError>))
    requires io.pid() > 0, admissible_native(&command), !command.saw_nul, live_override(env),
        start@.is_prefix_of(io.trace()), ready_for_hooks(io.trace().skip(start@.len() as int),&command),
        native_parent::no_hook_events(io.trace().skip(start@.len() as int)),
        !(io.errno_state() is Pending), io.image() == (io.table(),libc::SIG_DFL),
    ensures io.trace().is_prefix_of(r.0.trace()), r.0.pid() == io.pid(),
        after_setup(io.table(),r.0.table(),&command,borrowed(env),
            r.0.trace().skip(start@.len() as int),r.0.native_calls()),
        same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        native_parent::armed_after(&command,&r.1,r.0.trace().skip(start@.len() as int)),
        staged::<C::Task>(r.0.trace().skip(start@.len() as int),&command,borrowed(env),code(r.2)),
        r.2 is Ok ==> native_parent::direct_enabled(&command,r.0.table()),
        r.2 is Ok ==> successful_replacement(&r.0,command.line.argv())
            && r.0.trace().last()->Exec_0 == command.line.program(),
        r.2 is Ok ==> (env matches Some(rows) ==> environment_replaced(installed_image(&r.0),rows@)),
        r.2 matches Err(StageError::Hook(e)) ==> (
            r.0.trace().last() matches Effect::Hook(_,_,_,_,Err(observed)) && observed == e
                && caller_receipt(&command,r.0.trace(),r.0.hook_end())),
        r.2 matches Err(StageError::Native(_)) ==> !(r.0.trace().last() is Hook),
{
    hide(crate::inheritance::batch_owners);
    let ghost start = start@;
    let ghost original = command;
    let ready = Ghost(io.trace());
    proof { assert(native_parent::no_hook_events(ready@.skip(start.len() as int))); }
    let (hook_reply,command,mut io,visited) = native_parent::run_native_hooks::<_,false>(command,io,Ghost(None));
    io.record_hooks(ready,visited);
    proof { assert(io.trace().skip(ready@.len() as int) =~= visited@); }
    check_hook_failure!(io.trace(), ready, start, env, hook_reply, original, command, visited);
    if let Err(error) = hook_reply {
        proof { assert(io.trace().last() == io.trace().skip(ready@.len() as int).last()); }
        return (io,command,Err(StageError::Hook(error)));
    }
    let before = Ghost((io.trace(), io.environ()));
    let reply = child_exec(&mut io, &command.line, env);
    check_exec_attempt!(io.trace(), ready, before, start, env, reply, original, command, visited);
    (io,command,match reply { Ok(()) => Ok(()), Err(error) => Err(StageError::Native(error)) })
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
    let ghost incoming = io;
    let ghost original = io.trace();
    let prepared = io.prepare_overlay(streams,&command,Ghost(borrowed(env)));
    let ghost ready = io;
    let ghost prefix = ready.trace().skip(original.len() as int);
    let ghost route = prefix[0];
    let ghost remapped = original.push(route);
    if let Err(error) = prepared {
        proof {
            native_parent::no_hooks(&command,&command);
            assert(after_setup(ready.table(),io.table(),&command,borrowed(env),prefix.skip(1),io.native_calls()));
            assert(routed::<C>(incoming.table(),io.table(),streams,&command,borrowed(env),prefix,io.native_calls())) by {
                assert(exists|before:C, after:C| #[trigger] native_pipes::routes(streams.sources(),
                    native_pipes::recorded(&before),native_pipes::recorded(&after),route->StreamRemap_2)
                    && before.table() == incoming.table()
                    && route->StreamRemap_1 == after.moves().skip(before.moves().len() as int)
                    && after_setup(after.table(),io.table(),&command,borrowed(env),prefix.skip(1),io.native_calls()));
            }
            native_parent::retain_hooks(&command,&command,Seq::empty(),prefix,Seq::empty());
        }
        return (io,command,Err(StageError::Native(error)));
    }
    let ghost configured = command;
    proof {
        assert(prepared is Ok);
        assert(route matches Effect::StreamRemap(sources,_,Ok(())) && sources == streams.sources());
        assert(route->StreamRemap_2 == Ok(()));
        assert(native_pipes::routes(streams.sources(),native_pipes::recorded(&incoming),native_pipes::recorded(&ready),route->StreamRemap_2));
        assert(ready.trace().skip(remapped.len() as int) =~= prefix.skip(1));
    }
    let (io,command,reply) = after_preparation(io,command,env,Ghost(remapped));
    proof {
        let log = io.trace().skip(original.len() as int);
        let remainder = io.trace().skip(remapped.len() as int);
        assert(log =~= seq![route] + remainder);
        assert(log.skip(1) =~= remainder);
        join_remapping::<C::Task>(original,remapped,io.trace(),streams,&configured,borrowed(env),code(reply));
        assert(routed::<C>(incoming.table(),io.table(),streams,&configured,borrowed(env),log,io.native_calls())) by {
            assert(after_setup(ready.table(),io.table(),&configured,borrowed(env),remainder,io.native_calls()));
            assert(route->StreamRemap_1 == ready.moves().skip(incoming.moves().len() as int));
            assert(exists|before:C, after:C| #[trigger] native_pipes::routes(streams.sources(),
                native_pipes::recorded(&before),native_pipes::recorded(&after),Ok(()))
                && before.table() == incoming.table()
                && route->StreamRemap_1 == after.moves().skip(before.moves().len() as int)
                && after_setup(after.table(),io.table(),&configured,borrowed(env),remainder,io.native_calls()));
        }
        native_parent::retain_hooks(&configured,&command,remainder,seq![route],Seq::empty());
    }
    (io,command,reply)
}

pub(super) type SignalFrame = (Seq<Effect>,usize,Seq<native_pipes::Move>,i32,Seq<native_group::Assignment>);

pub(super) trait DirectTail: Child + CallerHooks {
    // std's pre-callback setup in CommandExt::exec. A failure ends the
    // prefix before a callback runs. App-owned callbacks are checked below.
    fn prepare_overlay(&mut self, streams:&ChildPipes, command:&Command, env:Ghost<Option<Env>>)
        -> (r:Result<(),i32>)
        requires old(self).pid() > 0, admissible_native(command), !command.saw_nul,
        ensures final(self).pid() == old(self).pid(), final(self).environ() == old(self).environ(),
            final(self).native_calls() == old(self).native_calls(),
            old(self).trace().is_prefix_of(final(self).trace()),
            ({
                let log = final(self).trace().skip(old(self).trace().len() as int);
                let setup = log.skip(1);
                &&& log.len() > 0
                &&& log[0] matches Effect::StreamRemap(sources,moves,reply)
                    && sources == streams.sources()
                    && moves == final(self).moves().skip(old(self).moves().len() as int)
                    && native_pipes::routes(sources,native_pipes::recorded(old(self)),native_pipes::recorded(final(self)),reply)
                    && (r is Ok ==> reply == Ok(()))
                &&& final(self).directory() == if command.cwd_bytes() is Some && setup.len() >= 2
                    && setup[1] matches Effect::ChangeDirectory(_,Ok(_)) {
                    setup[1]->ChangeDirectory_1->Ok_0
                } else { old(self).directory() }
                &&& native_parent::no_hook_events(log) && native_parent::no_hook_events(setup)
                &&& match r {
                    Ok(()) => ready_for_hooks(setup,command)
                        && final(self).image() == (final(self).table(),libc::SIG_DFL)
                        && !(final(self).errno_state() is Pending),
                    Err(e) => final(self).image().1 == old(self).image().1
                        && setup.len() <= (if command.cwd_bytes() is Some { 3nat } else { 2nat })
                        && after_remapping::<Self::Task>(log,streams,command,env@,Err(e)),
                }
            });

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

// A Tool with no stream redirections enters std's Unix exec setup without
// allocating descriptors. Built-in restoration is its only callback.
pub(super) open spec fn plain(command:&Command, restore:Option<crate::caller::CallerState>) -> bool {
    &&& !rejected(*command)
    &&& command.stdin is None && command.stdout is None && command.stderr is None
    &&& command.cwd is None && command.pgroup is None
    &&& command.credentials.uid is None && command.credentials.gid is None
    &&& environment(&command.env,None)
    &&& command.tool_caller(restore) && command.captures().len() == 0
}

pub(super) proof fn accept_inherited(command:&Command)
    requires !command.saw_nul, environment(&command.env,None),
    ensures !rejected(*command),
{}

pub(super) open spec fn overlay_reply<E:LaunchError>(end:End<E>) -> Option<Result<(),i32>> {
    match end {
        End::Replaced(_) => Some(Ok(())),
        End::Failure(Failure::Native(error)) => match error.os_errno() { Some(e) => Some(Err(e)), None => None },
        _ => None,
    }
}

pub(super) proof fn plain_prefix<L:InPlace>(before:&L,after:&L,command:&Command,
    steps:Seq<ExecStep<L::Error>>,end:End<L::Error>,restore:Option<crate::caller::CallerState>)
    requires plain(command,restore), in_place(before,after,*command,steps,end),
    ensures overlay_reply(end) is Some,
        steps.len() >= 3 && steps[2] is Run && steps[2]->Run_1 is None,
        end matches End::Failure(Failure::Native(error)) ==> error == L::Error::os(error.os_errno().unwrap()),
        {
            let effects = steps[2]->Run_3@;
            let reply = overlay_reply(end).unwrap();
            let count = if restore is Some { 1int } else { 0int };
            &&& effects.len() >= 3
            &&& effects.len() > 3 && effects[3] is Hook ==> {
                let observed = effects[3];
                &&& observed->Hook_3.0 == (before.tail().table(),libc::SIG_DFL)
                &&& native_parent::matching_capture(command.fork_fields().1,observed)
                &&& native_parent::callback_effect(command.fork_fields().1[0],observed->Hook_3.0,
                    observed->Hook_3.1,observed->Hook_4)
            }
            &&& effects[2] matches Effect::BeforeHooks(None,Ok(()),Some(reset)) && {
                &&& if reset is Err { effects.len() == 3 && reply == reset }
                    else if effects.len() == 3 + count && count > 0 {
                        effects[3] matches Effect::Hook(0,_,_,images,hook) && hook is Err && reply == hook
                    } else {
                        effects.len() == 4 + count && (count == 0 ||
                            (effects[3] matches Effect::Hook(0,_,_,_,Ok(()))))
                        && (effects.last() matches Effect::Exec(file,words,lookup,reported) &&
                            (file,words) == (command.line.program(),command.line.argv())
                            && lookup.reports::<L::Task>(file,words,reported)
                            && reply == (match reported { Ok(_) => Ok(()), Err(e) => Err(e) })
                            && (end matches End::Replaced(image) ==> reported == Ok(image@)))
                    }
            }
        },
{
    reveal(plain);
    let preparation = steps[0]->Prepare_0;
    native_pipes::inherit_stdio(command,&before.stdio_start(),&after.stdio_cut(),preparation);
    let (parent,child) = preparation->Ok_0;
    let effects = steps[2]->Run_3@;
    let env = steps[2]->Run_1;
    inherited_only(&command.env,env);
    let reply = if let End::Replaced(_) = end {
        Ok(())
    } else {
        let errno = choose|errno:i32| #[trigger] tail_failure::<L::Tail>(after.tail().hook_end(),
            command,effects,end,errno) && after_remapping::<L::Task>(effects,&child,command,env,Err(errno));
        if failed_caller(command,effects) {
            let i = effects.last()->Hook_0 as int;
            let hooks = command.fork_fields().1;
            assert(hooks.len() == if restore is Some { 1nat } else { 0nat });
            if restore is Some && i < hooks.len() { assert(hooks[i] is Restore); }
            assert(false);
        }
        Err(errno)
    };
    assert(overlay_reply(end) == Some(reply));
    assert(after_remapping::<L::Task>(effects,&child,command,env,reply));
    let calls = after.tail().native_calls();
    let terminal = choose|table:DescriptorTable| #[trigger] routed::<L::Tail>(
        steps[0]->Prepare_1@,table,&child,command,env,effects,calls)
        && after.tail().table() == parent_return(child_return(table,&child,end),&parent,end);
    let sources = child.sources();
    let (incoming,remapped) = choose|incoming:L::Tail,remapped:L::Tail|
        native_pipes::routes(sources,native_pipes::recorded(&incoming),native_pipes::recorded(&remapped),effects[0]->StreamRemap_2)
        && incoming.table() == steps[0]->Prepare_1@
        && effects[0]->StreamRemap_1 == remapped.moves().skip(incoming.moves().len() as int)
        && after_setup(remapped.table(),terminal,command,env,effects.skip(1),calls);
    native_pipes::inherited_route(&incoming,&remapped,effects[0]->StreamRemap_2);
    if effects.len() > 3 && effects[3] is Hook {
        let k = command.hooks@.len() as int;
        let visited = effects.skip(1).skip(2).take(if effects.len() - 3 < k { effects.len() - 3 } else { k });
        assert(visited.len() == 1 && visited[0] == effects[3]);
        reveal(native_parent::restore_history);
        assert(native_parent::matching_capture(command.fork_fields().1,effects[3]));
        assert(effects[3]->Hook_3.0 == (before.tail().table(),libc::SIG_DFL));
        assert(native_parent::callback_effect(command.fork_fields().1[0],effects[3]->Hook_3.0,
            effects[3]->Hook_3.1,effects[3]->Hook_4));
    }
    assert(effects[0]->StreamRemap_2 == Ok(()));
    let setup = effects.skip(1);
    assert(staged::<L::Task>(setup,command,env,reply));
    let cred = setup[0];
    match cred {
        Effect::Credentials(log,result) => match result {
            Ok(_) => command_setup::inherit_credentials(command.credentials,log,Ok(())),
            Err(error) => {
                command_setup::inherit_credentials(command.credentials,log,Err(error));
                assert(false);
            },
        },
        _ => assert(false),
    }
    let tail = effects.skip(2);
    assert(setup.skip(1) =~= tail);
    assert(after_cwd::<L::Task>(tail,command,env,reply));
    assert(tail[0] == effects[2]);
    let k = command.hooks@.len() as int;
    assert(k == if restore is Some { 1int } else { 0int });
    assert(tail[0] matches Effect::BeforeHooks(None,Ok(()),Some(_)));
    assert(effects.len() == tail.len() + 2);
    if let Err(errno) = tail[0]->BeforeHooks_2.unwrap() {
        assert(tail.len() == 1 && reply == Err(errno));
    } else {
        if tail.len() <= k + 1 {
            assert(tail.skip(1) =~= effects.skip(3));
            assert(hook_run(tail.skip(1),k as usize,reply));
            assert(tail.skip(1).last() == effects[3]);
            assert(k == 1 && tail.len() == 2 && reply is Err);
            assert(effects[3] matches Effect::Hook(0,_,_,_,hook) && hook == reply);
        } else {
            assert(tail.subrange(1,1+k) =~= effects.subrange(3,3+k));
            assert(hook_run(tail.subrange(1,1+k),k as usize,Ok(())));
            if k == 1 { assert(tail.subrange(1,1+k)[0] == effects[3]); }
            assert(tail.skip(1+k) =~= effects.skip(3+k));
            assert(command_attempt::<L::Task>(tail.skip(1+k),(command.line.program(),command.line.argv()),env,reply));
            reveal(command_attempt);
            assert(effects.last() == tail.skip(1+k)[0]);
            assert(effects.len() == 4 + k);
            if let End::Replaced(image) = end { assert(effects.last()->Exec_3 == Ok(image@)); }
        }
    }
}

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
