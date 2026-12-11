//! Refine the pinned Rust exec tail for the packaged pass-through command.

use vstd::prelude::*;

use crate::caller::{self, CallerState};
use crate::command_runtime::{self, caller_hooks, nul_free};
use crate::command_words::{self, Location, Standalone};
use crate::inheritance::{DescriptorTable, after_exec, after_flags};

#[verus_spec(copy => ensures copy@ == bytes@,)]
pub(super) fn copy_word(bytes: &[u8]) -> Vec<u8> {
    let mut copy = Vec::new();
    copy.extend_from_slice(bytes);
    copy
}

#[verus_spec(words =>
    requires argc <= argv.len(),
    ensures words.len() <= argc, words.len() < argc ==> argv@[words.len() as int] is None,
        forall|i: int| 0 <= i < words.len() ==> (#[trigger] argv@[i] matches Some(word) && word@ == words@[i]@),
)]
pub(super) fn pinned_args(argc: usize, argv: &[Option<Vec<u8>>]) -> Vec<Vec<u8>> {
    let mut vec: Vec<Vec<u8>> = Vec::with_capacity(argc);
    let mut i = 0;
    #[verus_spec(
        invariant i <= argc <= argv.len(), vec.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] argv@[k] matches Some(word) && word@ == vec@[k]@),
        decreases argc - i,
    )]
    while i < argc {
        proof_decl! { let ghost prior = vec@; }
        include!(concat!(env!("RUST_EXEC_TAIL"), "/args.rs"));
        proof! {
            assert(vec@.drop_last() =~= prior);
            assert forall|k: int| 0 <= k <= i implies
                (#[trigger] argv@[k] matches Some(word) && word@ == vec@[k]@) by {
                if k < i { assert(vec@[k] == prior[k]); }
            }
        }
        i += 1;
    }
    vec
}

verus! {
    pub(super) enum Attempt<E> {
        DefaultPipe(Result<(), E>),
        Hook(CallerState, Result<(), E>),
        Transfer(Seq<u8>, Seq<Vec<u8>>, Seq<Vec<u8>>, Result<(), E>),
    }

    // Transfer is reachable exactly after a successful reset and every hook.
    pub(super) open spec fn exec_prefix<E>(
        log: Seq<Attempt<E>>, hooks: Seq<CallerState>, program: Seq<u8>, argv: Seq<Vec<u8>>,
        environment: Seq<Vec<u8>>, result: Result<(), E>,
    ) -> bool {
        &&& log.len() > 0
        &&& match log.last() {
            Attempt::DefaultPipe(Err(error)) => log.len() == 1 && result == Err(error),
            Attempt::Hook(state, Err(error)) => 2 <= log.len() <= hooks.len() + 1 &&
                state == hooks[log.len() - 2] && successful_hooks(log.drop_last(), hooks) && result == Err(error),
            Attempt::Transfer(path, words, env, reply) => log.len() == hooks.len() + 2 &&
                successful_hooks(log.drop_last(), hooks) && path == program && words == argv && env == environment && result == reply,
            _ => false,
        }
    }

    pub(super) open spec fn successful_hooks<E>(log: Seq<Attempt<E>>, hooks: Seq<CallerState>) -> bool {
        &&& 1 <= log.len() <= hooks.len() + 1
        &&& log[0] == Attempt::DefaultPipe(Ok(()))
        &&& forall|i: int| 1 <= i < log.len() ==> #[trigger] log[i] == Attempt::Hook(hooks[i - 1], Ok(()))
    }
}

proof_trait! {
    trait Runtime {
        spec {
            spec fn hooks(&self) -> Seq<CallerState>;
            spec fn log(&self) -> Seq<Attempt<Self::Error>>;
        }
        type Error;
        fn hook_count(&self) -> (count: usize) {
            ensures count == self.hooks().len(),
        }
        fn reset_pipe(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).log().len() == 0,
            ensures final(self).hooks() == old(self).hooks(),
                final(self).log() == old(self).log().push(Attempt::DefaultPipe(r)),
        }
        fn callback(&mut self, index: usize) -> (r: Result<(), Self::Error>) {
            requires index < old(self).hooks().len(), old(self).log().len() == index + 1,
                successful_hooks(old(self).log(), old(self).hooks()),
            ensures final(self).hooks() == old(self).hooks(),
                final(self).log() == old(self).log().push(Attempt::Hook(old(self).hooks()[index as int], r)),
        }
        fn execve(&mut self, program: &[u8], argv: &[Vec<u8>], environment: &[Vec<u8>]) -> (r: Result<(), Self::Error>) {
            requires old(self).log().len() == old(self).hooks().len() + 1, successful_hooks(old(self).log(), old(self).hooks()),
            ensures final(self).hooks() == old(self).hooks(),
                final(self).log() == old(self).log().push(Attempt::Transfer(program@, argv@, environment@, r)),
        }
    }
}

#[verus_spec(result =>
    requires old(io).log().len() == old(io).hooks().len() + 1, successful_hooks(old(io).log(), old(io).hooks()),
        program@.contains(b'/'),
    ensures final(io).log() == old(io).log().push(Attempt::Transfer(program@, argv@, environment@, result)),
)]
fn musl_execvp<I: Runtime>(
    io: &mut I,
    program: &[u8],
    argv: &[Vec<u8>],
    environment: &[Vec<u8>],
) -> Result<(), I::Error> {
    include!(concat!(env!("RUST_EXEC_TAIL"), "/musl.rs"))
}

#[verus_spec(result =>
    requires old(io).log().len() == 0, program@.contains(b'/'),
    ensures exec_prefix(final(io).log(), old(io).hooks(), program@, argv@, environment@, result),
)]
fn pinned_exec_tail<I: Runtime>(
    io: &mut I,
    program: &[u8],
    argv: &[Vec<u8>],
    environment: &[Vec<u8>],
) -> Result<(), I::Error> {
    include!(concat!(env!("RUST_EXEC_TAIL"), "/reset.rs"))?;
    let count = io.hook_count();
    #[verus_spec(
        invariant io.hooks() == old(io).hooks(), count == io.hooks().len(),
            io.log().len() == index + 1, successful_hooks(io.log(), io.hooks()),
    )]
    for index in 0..count {
        proof_decl! { let ghost prior = io.log(); }
        let reply = include!(concat!(env!("RUST_EXEC_TAIL"), "/callback.rs"));
        proof! { assert(io.log().drop_last() =~= prior); }
        reply?;
    }
    proof_decl! { let ghost prior = io.log(); }
    let reply = include!(concat!(env!("RUST_EXEC_TAIL"), "/exec.rs"));
    proof! { assert(io.log().drop_last() =~= prior); }
    reply
}

#[verus_spec(result =>
    requires old(io).log().len() == 0, program@.contains(b'/'), nul_free(program@), nul_free(first@),
        old(io).hooks() == caller_hooks(state),
        forall|i: int| 0 <= i < tail.len() ==> nul_free((#[trigger] tail@[i])@),
    ensures exists|argv: Seq<Vec<u8>>|
        #[trigger] exec_prefix(final(io).log(), caller_hooks(state), program@, argv, environment@, result)
        && argv.map_values(|word: Vec<u8>| word@) == seq![first@] + tail@.map_values(|word: Vec<u8>| word@),
)]
fn execute_packaged<I: Runtime>(
    io: &mut I,
    program: &[u8],
    first: &[u8],
    state: CallerState,
    tail: &[Vec<u8>],
    environment: &[Vec<u8>],
) -> Result<(), I::Error> {
    let command = command_runtime::prepare(program, first, state, tail);
    command.verify_inherited_setup();
    let words = command_runtime::argv_words(
        &command,
        verus_exec_expr!(Ghost(first@)),
        verus_exec_expr!(Ghost(tail@)),
    );
    let result = pinned_exec_tail(io, program, &words, environment);
    proof! { assert(exec_prefix(io.log(), caller_hooks(state), program@, words@, environment@, result)); }
    result
}

verus! {
    spec fn invoked_words(original: Seq<Vec<u8>>, name: Seq<u8>) -> Seq<Seq<u8>> {
        if original.len() > 0 { original.map_values(|w: Vec<u8>| w@) } else { seq![name] }
    }

    // These properties are supplied by kernel C strings and the resolved
    // installed path. They exclude a NUL that would prevent a native exec.
    spec fn viable<L: Location>(path: L, name: Seq<u8>) -> bool {
        let program = command_words::vendor_path(path.base(),name);
        &&& program.len() > 0 && program[0] == b'/'
        &&& nul_free(program) && nul_free(name)
    }
}

#[verus_spec(result =>
    requires old(startup).events().len() == 0, old(io).log().len() == 0,
        old(io).hooks() == caller_hooks(old(startup).caller()),
        old(startup).executable() matches Ok(path) && path.name() matches Some(name) ==> viable(path,name),
        forall|i: int| 0 <= i < old(startup).original().len() ==> nul_free((#[trigger] old(startup).original()[i])@),
    ensures match old(startup).executable() {
        Err(error) => result is None && final(io).log().len() == 0 && final(startup).startup_error() == Some(Some(error)),
        Ok(path) => match path.name() {
            None => result is None && final(io).log().len() == 0 && final(startup).startup_error() == Some(None),
            Some(name) => result matches Some(reply) && final(startup).diagnostic_name() == name &&
                exists|argv: Seq<Vec<u8>>| #[trigger] exec_prefix(
                    final(io).log(), caller_hooks(old(startup).caller()),
                    command_words::vendor_path(path.base(),name), argv, environment@, reply,
                ) && argv.map_values(|w: Vec<u8>| w@) == invoked_words(old(startup).original(),name),
        },
    },
)]
fn execute_prepared_invocation<S: Standalone, I: Runtime>(
    startup: &mut S,
    io: &mut I,
    environment: &[Vec<u8>],
) -> Option<Result<(), I::Error>> {
    let plan = command_words::prepare_standalone(startup)?;
    proof_decl! {
        let ghost original = old(startup).original();
        let ghost name = old(startup).executable()->Ok_0.name()->Some_0;
    }
    proof! {
        assert(plan.vendor@.contains(b'/')) by { assert(plan.vendor@[0] == b'/'); }
        assert forall|i: int| 0 <= i < plan.arguments.len() implies
            nul_free((#[trigger] plan.arguments@[i])@) by {
            assert(plan.arguments@[i] == original[i + 1]);
        }
        if original.len() > 0 {
            assert(nul_free(original[0]@));
        }
        assert(seq![plan.argv0@] + plan.arguments@.map_values(|w:Vec<u8>| w@) =~= invoked_words(original,name));
    }
    Some(execute_packaged(
        io,
        &plan.vendor,
        &plan.argv0,
        plan.caller,
        &plan.arguments,
        environment,
    ))
}

verus! {
    spec fn missing(state: CallerState, slot: u32) -> bool {
        slot < 3 && state.closed_stdio@[slot as int]
    }

    // Terminal native replies identify the inherited slots when queries are
    // faithful. A failed query on an open slot can violate this premise.
    spec fn faithful(log: Seq<(caller::Probe, caller::Reading)>, ignored: usize,
        descriptors: DescriptorTable, pipe_ignored: bool) -> bool
    {
        let answers = caller::answers(log);
        &&& forall|fd: u32| fd < 3 ==> ((#[trigger] answers[fd as int]).1.result < 0) == !descriptors.contains_key(fd)
        &&& (answers[3].1.result == 0 && answers[3].1.handler == ignored) == pipe_ignored
    }

    fn decode_startup(bits: u8, Ghost(log): Ghost<Seq<(caller::Probe, caller::Reading)>>,
        Ghost(ignored): Ghost<usize>, Ghost(descriptors): Ghost<DescriptorTable>, Ghost(pipe_ignored): Ghost<bool>,
    ) -> (state: CallerState)
        requires caller::captured(log,ignored,bits), faithful(log,ignored,descriptors,pipe_ignored),
        ensures forall|fd:u32| fd < 3 ==> #[trigger] missing(state,fd) == !descriptors.contains_key(fd),
            state.sigpipe_ignored == pipe_ignored,
    {
        let state = caller::unpack(bits);
        assert forall|fd:u32| fd < 3 implies #[trigger] missing(state,fd) == !descriptors.contains_key(fd) by {
            assert(0 <= fd < 3);
        }
        state
    }

    // Runtime startup can fill absent standard slots. Existing slots retain
    // their open file description and their cleared exec flag.
    spec fn startup_stdio(entry: DescriptorTable, runtime: DescriptorTable) -> bool {
        forall|fd: u32| fd < 3 && entry.contains_key(fd) ==> #[trigger] runtime.contains_key(fd)
            && runtime[fd].description == entry[fd].description && !runtime[fd].close_on_exec
    }

    // Uses the actual successful caller::restore postcondition. The state of
    // an unmarked slot follows from its original description and flag.
    proof fn restored_at_transfer(state: CallerState, entry: DescriptorTable, runtime: DescriptorTable,
        marked: DescriptorTable, confirmed: Set<u32>,
    )
        requires
            forall|fd:u32| fd < 3 ==> #[trigger] missing(state,fd) == !entry.contains_key(fd),
            startup_stdio(entry,runtime),
            forall|fd:u32| #[trigger] confirmed.contains(fd) == missing(state,fd),
            marked == after_flags(runtime, |fd:u32| confirmed.contains(fd), true),
        ensures
            forall|fd:u32| fd < 3 ==> #[trigger] after_exec(fd,marked) ==
                if entry.contains_key(fd) { Some(entry[fd].description) } else { None },
    {
        assert forall|fd:u32| fd < 3 implies #[trigger] after_exec(fd,marked) ==
            if entry.contains_key(fd) { Some(entry[fd].description) } else { None } by {
            assert(confirmed.contains(fd) == missing(state,fd));
            if entry.contains_key(fd) {
                assert(runtime.contains_key(fd));
            }
        }
    }

    fn pass_captured_state<R: caller::RestoreIo>(
        io: &mut R, state: CallerState, Ghost(entry): Ghost<DescriptorTable>, Ghost(pipe_ignored): Ghost<bool>,
    ) -> (result: Result<(), R::Error>)
        requires
            old(io).confirmed().is_empty(), old(io).failed() is None, old(io).pipe() is None,
            forall|fd:u32| fd < 3 ==> #[trigger] missing(state,fd) == !entry.contains_key(fd),
            state.sigpipe_ignored == pipe_ignored, startup_stdio(entry,old(io).table()),
        ensures result is Ok ==> {
            &&& forall|fd:u32| fd < 3 ==> #[trigger] after_exec(fd,final(io).table()) ==
                if entry.contains_key(fd) { Some(entry[fd].description) } else { None }
            &&& (final(io).pipe() matches Some(status) && status is Ok) == pipe_ignored
        },
    {
        let ghost runtime = io.table();
        let result = caller::restore(io, state);
        if let Ok(()) = result {
            proof {
                assert(io.failed() is None);
                if state.sigpipe_ignored { assert(io.pipe() == Some(result)); } else { assert(io.pipe() is None); }
                restored_at_transfer(state, entry, runtime, io.table(), io.confirmed());
            }
        }
        result
    }
}
