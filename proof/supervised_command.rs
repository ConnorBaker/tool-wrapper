//! Refine the pinned Rust launcher's caller-supplied cwd and environment.

use crate::child::WaitError;
use crate::child_setup;
use crate::command_runtime::{CStringArray, CommandLine};
use crate::command_setup::{self, Linux as _};
use crate::exec_runtime::install_effects;
use crate::execvp::{self, Observed};
use crate::inheritance::{DescriptorTable, Table};
use crate::launch_channel::borrowed;
use crate::native_group;
use crate::native_invocation::{self, Errno, InstalledImage, Running, libc};
use crate::native_pipes::native_parent::CallerHooks;
use crate::native_pipes::{self, ChildPipes, Command, StdioPipes, native_parent};
use crate::native_stdio_guard::LaunchError;
use crate::native_task::{Execution, Participant};
use crate::staged::OpenFile;
use vstd::prelude::*;

verus! {

pub(super) type Bytes = Vec<u8>;
type Entry = (Bytes, Bytes);
pub(super) type Env = CStringArray;

pub(super) open spec fn nul(bytes: Seq<u8>) -> bool { bytes.contains(0u8) }

spec fn entry(row: Entry) -> Seq<u8> { row.0@ + seq![b'='] + row.1@ }

spec fn serialized(env: Env, rows: Seq<Entry>) -> bool {
    &&& env@.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] env@[i])@ == entry(rows[i])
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
    rejects_environment(c.saw_nul@,&c.env)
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

pub(super) enum ExecStep<E,C> {
    Prepare(Result<(StdioPipes,ChildPipes),E>,Ghost<DescriptorTable>),
    Lock(usize),
    Run(ChildPipes, Option<Env>, usize, Ghost<Run<C>>, End<E>),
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
    spec fn history(&self) -> Seq<ExecStep<Self::Error,Self::Tail>>;

    // std captures environment edits and rejects NULs before preparing
    // streams. A ready call owns the read guard and both sets of pipes.
    fn admit_overlay(&mut self, command:Command)
        -> (r:(Command,Result<(StdioPipes,ChildPipes,Option<Env>,usize),Failure<Self::Error>>))
        where Self: Sized
        ensures r.0 == (Command { saw_nul: Ghost(rejected(command)), ..command }),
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
        operations: Self::Tail, observed:Ghost<Run<Self::Tail>>, end: &End<Self::Error>)
        requires old(self).history().last() == ExecStep::Lock(*guard),
            observed@.spans(old(self).tail(),operations),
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
                observed,*end));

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

pub(super) closed spec fn cleanup<E,C>(end: End<E>,guard: usize,parent: StdioPipes) -> Seq<ExecStep<E,C>> {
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

pub(super) closed spec fn in_place<L:InPlace + ?Sized>(before:&L, after:&L, command:Command,
    steps:Seq<ExecStep<L::Error,L::Tail>>,end:End<L::Error>) -> bool {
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
                            let run = entry->Run_3@;
                            let guard = entry->Run_2;
                            let env = entry->Run_1;
                            &&& steps.len() >= 3 && entry is Run
                            &&& entry->Run_0 == child && entry->Run_4 == end && environment(&command.env,env)
                            &&& run.entry.table() == prepared@ && run.entry.pid() == before.tail().pid()
                            &&& run.entry.trace() == before.tail().trace() && run.entry.native_calls() == before.tail().native_calls()
                            &&& run.entry.directory() == before.tail().directory() && run.entry.environ() == before.tail().environ()
                            &&& run.finished(&child,&command,env,end) && run.terminal.pid() == after.tail().pid()
                            &&& after.tail().trace() == run.terminal.trace() && after.tail().native_calls() == run.terminal.native_calls()
                            &&& after.tail().hook_end() == run.terminal.hook_end()
                            &&& after.tail().table() == parent_return(child_return(run.terminal.table(),&child,end),&parent,end)
                            &&& steps == seq![steps[0],ExecStep::Lock(guard),entry] + cleanup(end,guard,parent)
                        },
                    },
            _ => false,
        }
    }
}

proof fn check_run<E,C>(start: Seq<ExecStep<E,C>>, end: Seq<ExecStep<E,C>>, input: &Environment, prepared:DescriptorTable,
    env: Option<Env>, parent: StdioPipes, child: ChildPipes, guard: usize, out: End<E>, run:Ghost<Run<C>>)
    requires environment(input, env),
        end == start.push(ExecStep::Prepare(Ok((parent,child)),Ghost(prepared)))
            .push(ExecStep::Lock(guard)).push(ExecStep::Run(child,env,guard,run,out))
            + cleanup(out,guard,parent),
    ensures
        end.skip(start.len() as int)
            == seq![ExecStep::Prepare(Ok((parent,child)),Ghost(prepared)),ExecStep::Lock(guard),
                ExecStep::Run(child,env,guard,run,out)] + cleanup(out,guard,parent),
{}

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
    let ghost captured = command;
    let (end,command,run) = run_in_place(io,command,child,env.as_ref(),&guard);
    io.finish(parent,guard,&end);
    proof {
        check_run(start,io.history(),&command.env,prepared,env,parent,child,guard,end,run);
        native_parent::same_hooks(&initial,&captured,&command,run@.hooks);
    }
    (end,command)
}

// The getter stays readable after a rejected conversion. Only the branch
// that can reach libc requires live argument strings.
pub(super) closed spec fn admissible_native(command:&Command) -> bool {
    &&& (command.cwd_bytes() matches Some(path) ==> !nul(path))
    &&& command.line.readable()
    &&& (!command.saw_nul@ ==> command.line.live())
    &&& native_parent::direct_captures(command)
}

pub(crate) proof fn tool_admissible(command:&Command,file:Seq<u8>,first:Seq<u8>,words:Seq<Seq<u8>>,state:crate::caller::CallerState)
    requires command.line.readable(), command.cwd is None, command.line.rejects() == command.saw_nul@,
        command.saw_nul@ == crate::command_words::rejected(file,first,words),
        command.line.program() == crate::command_runtime::native_word(file),
        command.line.argv() == seq![crate::command_runtime::native_word(first)]
            + words.map_values(|w:Seq<u8>|crate::command_runtime::native_word(w)),
        command.tool_caller(if crate::caller::restore_needed(state) {Some(state)} else {None}),
    ensures admissible_native(command),
{
    if !command.saw_nul@ {
        let argv = command.line.argv();
        assert forall|i:int| 0 <= i < argv.len() implies !(#[trigger] argv[i]).contains(0u8) by {
            if i == 0 { assert(argv[i] == first); }
            if i>0 { assert(argv[i] == words[i-1]); }
        }
    }
    native_parent::direct_tool(command,if crate::caller::restore_needed(state) {Some(state)} else {None});
}

pub(crate) proof fn retained_command<E,C:DirectTail>(initial:Command, current:Command, steps:Seq<ExecStep<E,C>>)
    requires refreshed(initial,current,steps),
    ensures same_configuration(initial,current),
{}

pub(super) open spec fn same_configuration(prior:Command, current:Command) -> bool {
    current == (Command { saw_nul: current.saw_nul, hooks: current.hooks, ..prior })
        && current.fork_fields().1 == prior.fork_fields().1
        && current.hooks@.len() == prior.hooks@.len()
}

pub(super) closed spec fn refreshed<E,C:DirectTail>(old:Command, new:Command, steps:Seq<ExecStep<E,C>>) -> bool {
    let log = if steps.len() >= 3 {
        match steps[2] { ExecStep::Run(_,_,_,run,_) => run@.hooks, _ => Seq::empty() }
    } else { Seq::empty() };
    &&& same_configuration(old,new)
    &&& new.saw_nul@ == rejected(old)
    &&& native_parent::armed_after(&old,&new,log)
}

impl Command {
    fn cwd(&mut self, dir: &[u8])
        ensures final(self).saw_nul@ == (old(self).saw_nul@ || nul(dir@)),
            final(self).cwd matches Some(path) && path@ == crate::command_runtime::native_word(dir@),
    {
        let ghost invalid = self.saw_nul@ || nul(dir@);
        self.saw_nul = Ghost(invalid);
        let mut stored = Vec::new();
        if dir.contains(&0) { stored.extend_from_slice(b"<string-with-nul>"); }
        else { stored.extend_from_slice(dir); }
        self.cwd = Some(stored);
    }
}

pub(super) enum Effect {
    ChangeDirectory(Seq<u8>, Result<usize, i32>),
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

pub(super) fn child_exec<C: Child>(io: &mut C, line: &CommandLine, env: Option<&Env>)
    -> (r: Result<(), i32>)
    requires line.live(), live_override(env),
    ensures observed_lookup(old(io),final(io),(line.program(),line.argv()),borrowed(env),r),
        r is Ok ==> successful_replacement(final(io),line.argv()) && final(io).trace().last()->Exec_0 == line.program(),
        r is Ok ==> environment_replaced(installed_image(final(io)),used_rows(old(io),borrowed(env))),
        r is Ok ==> installed_image(final(io)).4 == execvp::installed_pipe(old(io).exec_context().ready.1),
{
    let reply = io.lookup(line,env);
    proof {
        let tail = io.trace().skip(old(io).trace().len() as int);
        let address = override_used(tail,borrowed(env));
        let event = exec_event(tail,address);
        assert(event matches Effect::Exec(_,_,_,_));
        let lookup = event->Exec_2;
        assert(tail =~= attempt(old(io).environ(),address,event));
        reveal(attempt);
        reveal(environment_replaced);
        if let Ok(unit) = reply {
            assert(unit == ());
            assert(reply == Ok(()));
            let source = lookup.source;
            execvp::transferred(source.abi,source.observed_path(),line.program(),line.argv(),
                lookup.context,execvp::stack_limit(source.stackblock_bytes),source.errno,lookup.calls);
            let image = event->Exec_3->Ok_0;
            assert(install_effects(image,(lookup.context.ready.0,image.4),image.5));
        }
    }
    reply
}

pub(super) type SignalFrame = (Seq<Effect>,usize,Seq<native_pipes::Move>);

pub(super) trait DirectTail: CallerHooks + command_setup::Linux + native_group::Child + Sized {
    // Observe std up to the first callback. The SIGPIPE reset is attempted
    // exactly when stream, credential, directory and group setup completed.
    fn prepare_overlay(&mut self, streams:&ChildPipes, command:&Command, stop:&mut Ghost<Option<child_setup::Failure>>)
        -> (r:Result<(),i32>)
        requires old(self).pid() > 0, admissible_native(command), !command.saw_nul@,
        ensures preparation(streams,command,old(self),final(self),final(stop)@,r);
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

// The directory change, if any, belongs to the same task as the move,
// credential and group histories. Only successful preparation reaches reset.
pub(super) closed spec fn preparation<C:CallerHooks + command_setup::Linux + native_group::Child>(streams:&ChildPipes, command:&Command, entry:&C, ready:&C,
    stop:Option<child_setup::Failure>, result:Result<(),i32>) -> bool {
    &&& child_setup::prefix(streams,command.pgroup(),command.fork_fields().3,entry,ready,stop)
    &&& ready.native_calls() == entry.native_calls()
    &&& stop matches Some((_,e)) ==> result == Err(e)
    &&& match result {
        Ok(()) => ready.image() == (ready.table(),libc::SIG_DFL) && !(ready.errno_state() is Pending),
        Err(_) => ready.image().1 == entry.image().1,
    }
}

// Keep the process at each handoff. A failure leaves every later cut at
// the failed operation. The callback interval excludes cwd and lookup.
pub(super) struct Run<C> {
    entry:C,
    ready:C,
    stop:Option<child_setup::Failure>,
    setup:Result<(),i32>,
    hooks:Seq<Effect>,
    hooked:C,
    terminal:C,
}

impl<C:DirectTail> Run<C> {
    pub(super) closed spec fn spans(&self, entry:C, terminal:C) -> bool {
        self.entry == entry && self.terminal == terminal
    }
    pub(super) closed spec fn reset(&self) -> Option<Result<(),i32>> {
        if self.stop is None { Some(self.setup) } else { None }
    }
    pub(super) closed spec fn effects(&self) -> Seq<Effect> {
        self.ready.trace().skip(self.entry.trace().len() as int)
            + self.hooks + self.terminal.trace().skip(self.hooked.trace().len() as int)
    }
    spec fn hook_reply(&self) -> Result<(),i32> {
        if self.hooks.len() > 0 && self.hooks.last()->Hook_4 is Err {
            self.hooks.last()->Hook_4
        } else { Ok(()) }
    }

    spec fn finished(&self, streams:&ChildPipes, command:&Command, env:Option<Env>, end:End<C::Error>) -> bool {
        let log = self.hooks;
        let ready = &self.ready;
        let live = &self.hooked;
        let last = &self.terminal;
        let image = live.image();
        &&& preparation(streams,command,&self.entry,ready,self.stop,self.setup)
        &&& ready.trace() == self.entry.trace() + ready.trace().skip(self.entry.trace().len() as int)
        &&& ready.trace().is_prefix_of(live.trace())
        &&& live.pid() == ready.pid() && last.pid() == live.pid()
        &&& match self.setup {
            Err(e) => log.len() == 0 && live == ready && last == ready && os_failure::<C>(end,e),
            Ok(()) => {
                &&& image == (live.table(),live.exec_context().ready.1)
                &&& hook_run(log,command.hooks.len(),self.hook_reply())
                &&& native_parent::restore_history(command.fork_fields().1,log,image)
                &&& (if log.len()==0 { image } else { log[0]->Hook_3.0 }) == ready.image()
                &&& log.len()>0 ==> log.last()->Hook_3.1 == image
                &&& match self.hook_reply() {
                    Err(e) => last == live && if failed_caller(command,log) {
                        end == live.hook_end() && caller_receipt(command,log,end)
                    } else { os_failure::<C>(end,e) },
                    Ok(()) => overlay_reply(end) matches Some(reply)
                        && observed_lookup(live,last,(command.line.program(),command.line.argv()),env,reply)
                        && match reply {
                            Err(e) => os_failure::<C>(end,e),
                            Ok(()) => end matches End::Replaced(installed)
                                && successful_replacement(last,command.line.argv())
                                && last.trace().last()->Exec_0 == command.line.program()
                                && installed@ == installed_image(last) && direct_inputs(command,installed@)
                                && (env matches Some(rows) ==> environment_replaced(installed@,rows@)),
                        },
                }
            },
        }
    }
}

pub(crate) proof fn early_nul<L:InPlace>(before:&L,after:&L,command:Command,
    steps:Seq<ExecStep<L::Error,L::Tail>>,failure:Failure<L::Error>)
    requires command.saw_nul@, in_place(before,after,command,steps,End::Failure(failure)),
    ensures steps.len() == 0, failure is Nul, after == before,
{}

// A Tool with no stream redirections enters std's Unix exec setup without
// allocating descriptors. Built-in restoration is its only callback.
pub(super) open spec fn plain(command:&Command, restore:Option<crate::caller::CallerState>) -> bool {
    &&& !rejected(*command)
    &&& command.stdin is None && command.stdout is None && command.stderr is None
    &&& command.cwd is None && command.pgroup() is None
    &&& command.credentials.uid is None && command.credentials.gid is None
    &&& environment(&command.env,None)
    &&& command.tool_caller(restore) && command.captures().len() == 0
}

pub(super) proof fn accept_inherited(command:&Command)
    requires !command.saw_nul@, environment(&command.env,None),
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
    steps:Seq<ExecStep<L::Error,L::Tail>>,end:End<L::Error>,restore:Option<crate::caller::CallerState>)
    requires plain(command,restore), in_place(before,after,*command,steps,end),
    ensures overlay_reply(end) is Some,
        steps.len() >= 3 && steps[2] is Run && steps[2]->Run_1 is None,
        end matches End::Failure(Failure::Native(error)) ==> error == L::Error::os(error.os_errno().unwrap()),
        {
            let run = steps[2]->Run_3@;
            let effects = run.effects();
            let reply = overlay_reply(end).unwrap();
            let count = if restore is Some { 1int } else { 0int };
            &&& run.reset() is Some
            &&& effects.len() > 0 && effects[0] is Hook ==> {
                let observed = effects[0];
                &&& observed->Hook_3.0 == (before.tail().table(),libc::SIG_DFL)
                &&& native_parent::matching_capture(command.fork_fields().1,observed)
                &&& native_parent::callback_effect(command.fork_fields().1[0],observed->Hook_3.0,
                    observed->Hook_3.1,observed->Hook_4)
            }
            &&& run.reset() matches Some(reset) && {
                &&& if reset is Err { effects.len() == 0 && reply == reset }
                    else if effects.len() == count && count > 0 {
                        effects[0] matches Effect::Hook(0,_,_,images,hook) && hook is Err && reply == hook
                    } else {
                        effects.len() == 1 + count && (count == 0 ||
                            (effects[0] matches Effect::Hook(0,_,_,_,Ok(()))))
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
    let run = steps[2]->Run_3@;
    let effects = run.effects();
    inherited_only(&command.env,steps[2]->Run_1);
    native_pipes::inherited_route(&run.entry,&run.ready,child_setup::reply(run.stop,child_setup::Step::Streams));
    let log = run.ready.credential_log().skip(run.entry.credential_log().len() as int);
    command_setup::inherit_credentials(command.credentials,log,child_setup::reply(run.stop,child_setup::Step::Credentials));
    assert(run.stop is None);
    assert(run.entry.trace() == run.ready.trace());
    if run.setup is Err {
        assert(effects.len() == 0);
        return;
    }
    let hooks = run.hooks;
    let k = command.hooks@.len() as int;
    assert(k == if restore is Some { 1int } else { 0int });
    assert(hooks.len() <= k);
    if hooks.len() > 0 {
        reveal(native_parent::restore_history);
        assert(native_parent::matching_capture(command.fork_fields().1,hooks[0]));
        assert(native_parent::callback_effect(command.fork_fields().1[0],hooks[0]->Hook_3.0,
            hooks[0]->Hook_3.1,hooks[0]->Hook_4));
        assert(command.fork_fields().1[0] is Restore);
    }
    if run.hook_reply() is Err {
        assert(!failed_caller(command,hooks));
        assert(effects =~= hooks);
    } else {
        reveal(attempt);
        let tail = run.terminal.trace().skip(run.hooked.trace().len() as int);
        assert(effects =~= hooks + tail);
        assert(tail.len() == 1 && effects.last() == tail[0]);
        if let End::Replaced(image) = end { assert(effects.last()->Exec_3 == Ok(image@)); }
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
    steps:Seq<ExecStep<L::Error,L::Tail>>,end:End<L::Error>,restore:Option<crate::caller::CallerState>)
    requires in_place(before,after,*command,steps,end), !(end is Failure), command.tool_caller(restore),
    ensures !command.saw_nul@, end is Replaced, steps.len() >= 3, steps[2] is Run,
        ({
            let image = end->Replaced_0@;
            let effects = steps[2]->Run_3@.effects();
            &&& image.5.0 == before.tail().pid() && direct_inputs(command,image)
            &&& effects.len() > 0
            &&& effects.last() matches Effect::Exec(program,argv,lookup,Ok(installed))
                && installed == image && (program,argv) == (command.line.program(),command.line.argv())
                && image_arguments::<L::Task>(program,argv,image,lookup)
        }),
{
    assert(steps[0] is Prepare && steps[0]->Prepare_0 is Ok);
    let effects = steps[2]->Run_3@.effects();
    let run = steps[2]->Run_3@;
    if failed_caller(command,run.hooks) {
        let i = run.hooks.last()->Hook_0 as int;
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

#[verifier::spinoff_prover]
fn run_in_place<L:InPlace>(io:&mut L, command:Command, prepared:ChildPipes, rows:Option<&Env>,
    guard:&usize) -> (r:(End<L::Error>,Command,Ghost<Run<L::Tail>>))
    requires old(io).history().len() > 0, old(io).history().last() == ExecStep::Lock(*guard), admissible_native(&command), !command.saw_nul@,
        old(io).tail().pid() > 0, live_override(rows),
    ensures final(io).stdio_cut() == old(io).stdio_cut(),
        same_configuration(command,r.1), r.1.saw_nul@ == command.saw_nul@,
        ({
            let run = r.2@;
            &&& final(io).history() == old(io).history().push(
                ExecStep::Run(prepared,borrowed(rows),*guard,r.2,r.0))
            &&& run.entry == old(io).tail()
            &&& run.finished(&prepared,&command,borrowed(rows),r.0)
            &&& run.terminal.pid() == final(io).tail().pid() && run.terminal.pid() == old(io).tail().pid()
            &&& final(io).tail().table() == child_return(run.terminal.table(),&prepared,r.0)
            &&& final(io).tail().hook_end() == run.terminal.hook_end()
            &&& final(io).tail().trace() == run.terminal.trace()
            &&& final(io).tail().native_calls() == run.terminal.native_calls()
            &&& native_parent::armed_after(&command,&r.1,run.hooks)
        }),
{
    let mut tail = io.scope(&prepared,guard);
    let ghost entry = tail;
    let ghost original = command;
    let mut stop = Ghost(None);
    let setup = tail.prepare_overlay(&prepared,&command,&mut stop);
    let ghost ready = tail;
    let (tail,command,end,cut,visited) = match setup {
        Err(e) => {
            proof { native_parent::no_hooks(&command,&command); }
            (tail,command,End::Failure(Failure::Native(L::Error::from_errno(e))),Ghost(ready),Ghost(Seq::empty()))
        },
        Ok(()) => {
            let (result,command,mut tail,visited,caller) =
                native_parent::run_native_hooks::<_,false>(command,tail,Ghost(None));
            let cut = Ghost(tail);
            proof {
                if visited@.len() > 0 && result is Ok {
                    assert(visited@[visited@.len()-1] matches Effect::Hook(_,_,_,_,Ok(())));
                }
            }
            let end = match result {
                Err(e) => match caller {
                    Some(end) => end,
                    None => End::Failure(Failure::Native(L::Error::from_errno(e))),
                },
                Ok(()) => match child_exec(&mut tail,&command.line,rows) {
                    Err(e) => End::Failure(Failure::Native(L::Error::from_errno(e))),
                    Ok(()) => {
                        proof { install_direct(&original,tail.table(),installed_image(&tail)); }
                        End::Replaced(Ghost(installed_image(&tail)))
                    },
                },
            };
            (tail,command,end,cut,visited)
        },
    };
    let run = Ghost(Run { entry, ready, setup, stop:stop@, hooks:visited@, hooked:cut@, terminal:tail });
    proof {
        assert(ready.trace() =~= entry.trace() + ready.trace().skip(entry.trace().len() as int));
        assert(entry.trace().is_prefix_of(ready.trace()));
        assert(ready.trace().is_prefix_of(cut@.trace()));
        assert(cut@.trace().is_prefix_of(tail.trace()));
        assert forall|i:int| 0 <= i < entry.trace().len() implies
            #[trigger] entry.trace()[i] == tail.trace()[i] by {
            assert(ready.trace()[i] == cut@.trace()[i]);
        }
        assert(run@.finished(&prepared,&original,borrowed(rows),end));
    }
    io.record(&prepared,rows,guard,tail,run,&end);
    (end,command,run)
}
}
