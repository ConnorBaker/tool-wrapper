//! Refine the pinned Rust exec tail for the packaged pass-through command.

use vstd::prelude::*;

use crate::caller::{self, CallerState};
use crate::command_runtime::{self, caller_hooks, nul_free};
use crate::command_words::{self, Location, Standalone};
use crate::inheritance::{DescriptorTable, after_exec, after_flags};
use crate::native_invocation::{self, Errno, Image, Linux, libc};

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
            spec fn context(&self) -> (CallerState,Image);
            spec fn ready(&self) -> bool;
        }
        type Error;
        fn hook_count(&self) -> (count: usize) {
            requires self.ready(),
            ensures count == self.hooks().len(),
        }
        fn reset_pipe(&mut self) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(), old(self).log().len() == 0,
            ensures final(self).hooks() == old(self).hooks(),
                final(self).ready(),
                final(self).context() == old(self).context(),
                final(self).log() == old(self).log().push(Attempt::DefaultPipe(r)),
        }
        fn callback(&mut self, index: usize) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(), index < old(self).hooks().len(), old(self).log().len() == index + 1,
                successful_hooks(old(self).log(), old(self).hooks()),
            ensures final(self).hooks() == old(self).hooks(),
                final(self).ready(),
                final(self).context() == old(self).context(),
                final(self).log() == old(self).log().push(Attempt::Hook(old(self).hooks()[index as int], r)),
        }
        fn execve(&mut self, program: &[u8], argv: &[Vec<u8>], environment: &[Vec<u8>]) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(), old(self).log().len() == old(self).hooks().len() + 1, successful_hooks(old(self).log(), old(self).hooks()),
            ensures final(self).hooks() == old(self).hooks(),
                final(self).ready(),
                final(self).context() == old(self).context(),
                final(self).log() == old(self).log().push(Attempt::Transfer(program@, argv@, environment@, r)),
        }
    }
}

#[verus_spec(result =>
    requires old(io).ready(), old(io).log().len() == old(io).hooks().len() + 1, successful_hooks(old(io).log(), old(io).hooks()),
        program@.contains(b'/'),
    ensures final(io).log() == old(io).log().push(Attempt::Transfer(program@, argv@, environment@, result)),
        final(io).context() == old(io).context(), final(io).ready(),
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
    requires old(io).ready(), old(io).log().len() == 0, program@.contains(b'/'),
    ensures exec_prefix(final(io).log(), old(io).hooks(), program@, argv@, environment@, result),
        final(io).context() == old(io).context(), final(io).ready(),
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
        invariant io.ready(), io.hooks() == old(io).hooks(), count == io.hooks().len(), io.context() == old(io).context(),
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
    requires old(io).ready(), old(io).log().len() == 0, program@.contains(b'/'), nul_free(program@), nul_free(first@),
        old(io).hooks() == caller_hooks(state),
        forall|i: int| 0 <= i < tail.len() ==> nul_free((#[trigger] tail@[i])@),
    ensures final(io).ready(), final(io).context() == old(io).context(), exists|argv: Seq<Vec<u8>>|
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
    requires old(startup).events().len() == 0, old(io).ready(), old(io).log().len() == 0,
        old(io).hooks() == caller_hooks(old(startup).caller()),
        old(startup).executable() matches Ok(path) && path.name() matches Some(name) ==> viable(path,name),
        forall|i: int| 0 <= i < old(startup).original().len() ==> nul_free((#[trigger] old(startup).original()[i])@),
    ensures final(io).ready(), final(io).context() == old(io).context(), match old(startup).executable() {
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
    trait KernelExec: Linux {
        // Keep the last wrapper state as a snapshot even after transfer.
        // The new image obtains each description whose exec flag is clear.
        fn replace(&mut self, path: &[u8], argv: &[Vec<u8>], environment: &[Vec<u8>]) -> (r: Result<(),i32>)
            requires old(self).installed() is None, !(old(self).errno_state() is Pending),
                old(self).image().1 == libc::SIG_DFL || old(self).image().1 == libc::SIG_IGN,
            ensures final(self).image() == old(self).image(),
                !(final(self).errno_state() is Pending),
                match r {
                    Err(e) => final(self).installed() is None && final(self).errno_state() == Errno::Read(e),
                    Ok(()) => final(self).installed() matches Some((p, a, env, fds, pipe))
                        && p == path@ && a == argv@ && env == environment@
                        && pipe == old(self).image().1
                        && forall|fd:u32| #[trigger] after_exec(fd,old(self).image().0) ==
                            if fds.contains_key(fd) { Some(fds[fd]) } else { None },
                };
    }

    spec fn restore_after(start: Image, state: CallerState) -> Image {
        (native_invocation::prefix_closed(start.0,state,3),
            if state.sigpipe_ignored { libc::SIG_IGN } else { start.1 })
    }

    spec fn frame(log: Seq<Attempt<i32>>, state: CallerState, initial: Image, current: Image) -> bool {
        let reset = (initial.0,libc::SIG_DFL);
        if log.len() == 0 { current == initial } else {
            match log.last() {
                Attempt::DefaultPipe(Err(_)) => current == initial,
                Attempt::DefaultPipe(Ok(())) => current == reset,
                Attempt::Hook(_, Err(_)) => exists|count:u32| count <= 3 &&
                    current == (#[trigger] native_invocation::prefix_closed(initial.0,state,count),libc::SIG_DFL),
                Attempt::Hook(_, Ok(())) => current == restore_after(reset,state),
                Attempt::Transfer(..) => current == restore_after(reset,state),
            }
        }
    }

    spec fn installed_from(log: Seq<Attempt<i32>>, before: Image, loaded: Option<native_invocation::InstalledImage>) -> bool {
        match log.last() {
            Attempt::Transfer(p,a,e,r) if log.len() > 0 && r is Ok => loaded matches Some((path,argv,environment,fds,pipe))
                && (path,argv,environment,pipe) == (p,a,e,before.1)
                && forall|fd:u32| #[trigger] after_exec(fd,before.0) ==
                    if fds.contains_key(fd) { Some(fds[fd]) } else { None },
            _ => loaded is None,
        }
    }

    struct NativeExec<K:KernelExec> {
        kernel: Option<K>,
        trace: Ghost<Seq<Attempt<i32>>>,
        initial: Ghost<Image>,
        state: CallerState,
    }

    impl<K:KernelExec> Runtime for NativeExec<K> {
        type Error = i32;

        closed spec fn hooks(&self) -> Seq<CallerState> { caller_hooks(self.state) }
        closed spec fn log(&self) -> Seq<Attempt<i32>> { self.trace@ }
        closed spec fn context(&self) -> (CallerState,Image) { (self.state,self.initial@) }
        closed spec fn ready(&self) -> bool {
            &&& self.kernel matches Some(kernel) && !(kernel.errno_state() is Pending)
                && kernel.image().1 != libc::SIG_ERR
                && frame(self.trace@,self.state,self.initial@,kernel.image())
                && installed_from(self.trace@,kernel.image(),kernel.installed())
        }

        fn hook_count(&self) -> usize { if caller::needs_restore(self.state) { 1 } else { 0 } }

        fn reset_pipe(&mut self) -> Result<(),i32> {
            let mut kernel = self.kernel.take().unwrap();
            let r = native_invocation::default_pipe(&mut kernel);
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::DefaultPipe(r)));
            r
        }

        fn callback(&mut self, index: usize) -> Result<(),i32> {
            proof {
                assert(index == 0 && self.trace@[index as int] == Attempt::DefaultPipe(Ok(())));
                assert(self.trace@.last() == self.trace@[0]);
            }
            let (kernel,r) = native_invocation::call_restore(self.kernel.take().unwrap(), self.state);
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::Hook(self.state,r)));
            r
        }

        fn execve(&mut self, path: &[u8], words: &[Vec<u8>], environment: &[Vec<u8>]) -> Result<(),i32> {
            proof {
                let log = self.trace@;
                if self.hooks().len() == 0 {
                    assert(log.last() == log[0]);
                    assert forall|fd:u32| !missing(self.state,fd) by {
                        if missing(self.state,fd) { assert(self.state.closed_stdio@[fd as int]); }
                    }
                    assert(native_invocation::prefix_closed(self.initial@.0,self.state,3) =~= self.initial@.0);
                } else {
                    assert(log.last() == log[1]);
                    assert(log[1] == Attempt::Hook(self.state,Ok(())));
                }
                assert(self.kernel.unwrap().image() == restore_after((self.initial@.0,libc::SIG_DFL),self.state));
            }
            let mut kernel = self.kernel.take().unwrap();
            let r = kernel.replace(path,words,environment);
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::Transfer(path@,words@,environment@,r)));
            r
        }
    }

    spec fn same_stdio(descriptors:Map<u32,int>, entry:DescriptorTable) -> bool {
        forall|fd:u32| fd < 3 ==> (#[trigger] descriptors.contains_key(fd) == entry.contains_key(fd)
            && (entry.contains_key(fd) ==> descriptors[fd] == entry[fd].description))
    }

    spec fn invocation_words<P:Location,E>(
        location:Result<P,E>, original:Seq<Vec<u8>>, program:Seq<u8>, argv:Seq<Vec<u8>>,
    ) -> bool {
        match location {
            Err(_) => false,
            Ok(path) => match path.name() {
                None => false,
                Some(name) => program == command_words::vendor_path(path.base(),name)
                    && argv.map_values(|w:Vec<u8>| w@) == invoked_words(original,name),
            },
        }
    }

    spec fn invocation_at_entry<P:Location,E>(
        location: Result<P,E>, original: Seq<Vec<u8>>, environment: Seq<Vec<u8>>, entry: Image,
        installed: Option<native_invocation::InstalledImage>,
    ) -> bool {
        match installed {
            None => true,
            Some((program,argv,env,descriptors,pipe)) => {
                &&& invocation_words(location,original,program,argv)
                &&& env == environment && pipe == entry.1
                &&& same_stdio(descriptors,entry.0)
            },
        }
    }

    // The packaged invocation derives the address, byte arrays and registered
    // closure. Only the kernel's normal replacement contract hands off control.
    fn native_overlay<S:Standalone,K:KernelExec>(
        startup:&mut S, kernel:K, environment:&[Vec<u8>],
        Ghost(entry):Ghost<Image>,
    ) -> (outcome:(K,Option<Result<(),i32>>))
        requires
            old(startup).events().len() == 0, kernel.installed() is None,
            !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR,
            startup_stdio(entry.0,kernel.image().0),
            forall|fd:u32| fd < 3 ==> #[trigger] missing(old(startup).caller(),fd) == !entry.0.contains_key(fd),
            entry.1 == libc::SIG_DFL || entry.1 == libc::SIG_IGN,
            old(startup).caller().sigpipe_ignored == (entry.1 == libc::SIG_IGN),
            old(startup).executable() matches Ok(path) && path.name() matches Some(name) ==> viable(path,name),
            forall|i: int| 0 <= i < old(startup).original().len() ==> nul_free((#[trigger] old(startup).original()[i])@),
        ensures
            outcome.0.installed() is Some <==> (outcome.1 matches Some(reply) && reply is Ok),
            invocation_at_entry(old(startup).executable(),old(startup).original(),environment@,entry,outcome.0.installed()),
    {
        let state = startup.caller_state();
        let ghost initial = kernel.image();
        let mut session = NativeExec { kernel:Some(kernel), initial:Ghost(initial), state, trace:Ghost(Seq::empty()) };
        let result = execute_prepared_invocation(startup,&mut session,environment);
        let ghost log = session.trace@;
        let ghost expected = session.kernel->Some_0;
        let kernel = session.kernel.unwrap();
        proof {
            assert(kernel == expected);
            let before = kernel.image();
            if let Some(reply) = result {
                let path = old(startup).executable()->Ok_0;
                let name = path.name()->Some_0;
                assert(old(startup).executable() == Ok(path) && path.name() == Some(name));
                assert(exists|argv:Seq<Vec<u8>>| #[trigger] exec_prefix(log,caller_hooks(state),
                    command_words::vendor_path(path.base(),name),argv,environment@,reply)
                    && argv.map_values(|w:Vec<u8>| w@) == invoked_words(old(startup).original(),name));
                let argv = choose|argv:Seq<Vec<u8>>| #[trigger] exec_prefix(log,caller_hooks(state),
                    command_words::vendor_path(path.base(),name),argv,environment@,reply)
                    && argv.map_values(|w:Vec<u8>| w@) == invoked_words(old(startup).original(),name);
                assert(exec_prefix(log,caller_hooks(state),
                    command_words::vendor_path(path.base(),name),argv,environment@,reply));
                if reply is Ok {
                    assert(log.len() > 0 && (log.last() matches Attempt::Transfer(p,a,e,r) &&
                        p == command_words::vendor_path(path.base(),name) && a == argv && e == environment@ && r is Ok));
                    assert(before == restore_after((initial.0,libc::SIG_DFL),state));
                    assert(before.0 =~= after_flags(initial.0,|fd:u32| missing(state,fd),true));
                    restored_at_transfer(state,entry.0,initial.0,before.0);
                    assert(kernel.installed() is Some);
                    let image = kernel.installed()->Some_0;
                    assert(kernel.installed() == Some(image));
                    assert(image.0 == command_words::vendor_path(path.base(),name) && image.1 == argv
                        && image.2 == environment@ && image.4 == entry.1);
                    assert(image.1.map_values(|w:Vec<u8>| w@) == invoked_words(old(startup).original(),name));
                    assert(invocation_words(Ok::<S::Path,S::Error>(path),old(startup).original(),image.0,image.1));
                    assert forall|fd:u32| fd < 3 implies (#[trigger] image.3.contains_key(fd) == entry.0.contains_key(fd)
                        && (entry.0.contains_key(fd) ==> image.3[fd] == entry.0[fd].description)) by {
                        assert(after_exec(fd,before.0) == if image.3.contains_key(fd) { Some(image.3[fd]) } else { None });
                    }
                    assert(same_stdio(image.3,entry.0));
                    assert(invocation_at_entry(Ok::<S::Path,S::Error>(path),old(startup).original(),environment@,entry,Some(image)));
                } else {
                    assert(!(log.last() matches Attempt::Transfer(_,_,_,r) && r is Ok));
                }
            } else {
                assert(log.len() == 0);
            }
        }
        (kernel,result)
    }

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
        marked: DescriptorTable,
    )
        requires
            forall|fd:u32| fd < 3 ==> #[trigger] missing(state,fd) == !entry.contains_key(fd),
            startup_stdio(entry,runtime),
            marked == after_flags(runtime, |fd:u32| missing(state,fd), true),
        ensures
            forall|fd:u32| fd < 3 ==> #[trigger] after_exec(fd,marked) ==
                if entry.contains_key(fd) { Some(entry[fd].description) } else { None },
    {
        assert forall|fd:u32| fd < 3 implies #[trigger] after_exec(fd,marked) ==
            if entry.contains_key(fd) { Some(entry[fd].description) } else { None } by {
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
                let confirmed = io.confirmed();
                let target = after_flags(runtime,|fd:u32| missing(state,fd),true);
                assert(io.table() =~= target) by {
                    assert forall|fd:u32| runtime.contains_key(fd) implies #[trigger] io.table()[fd] == target[fd] by {
                        assert(confirmed.contains(fd) == missing(state,fd));
                    }
                }
                restored_at_transfer(state, entry, runtime, io.table());
            }
        }
        result
    }
}
