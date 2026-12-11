//! Refine the pinned Rust exec tail for the packaged pass-through command.

use vstd::prelude::*;

use crate::caller::{self, CallerState};
use crate::command_runtime::{self, caller_hooks, nul_free};
use crate::command_words::{self, Location, Standalone, StandalonePlan};
use crate::diagnostic_exit::{self, WriteResult};
use crate::inheritance::{DescriptorTable, after_exec, after_flags};
use crate::musl_startup::rust_startup::{self, Runtime as RustRuntime, startup_stdio};
use crate::native_diagnostic::{self as diag, Formatter};
use crate::native_invocation::{self, Errno, Image, Linux, ProcessContext, libc};
use crate::startup_path::{self, Link, Lookup};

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
            type Frame;
            spec fn hooks(&self) -> Seq<CallerState>;
            spec fn log(&self) -> Seq<Attempt<Self::Error>>;
            spec fn context(&self) -> (CallerState,Image,Self::Frame);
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
    type StartupFrame<A> = ((ProcessContext,A),Option<native_invocation::InstalledImage>,bool);

    trait KernelExec: Linux + RustRuntime<Frame=StartupFrame<Self::Auxiliary>> {
        spec fn original_environment(frame:(ProcessContext,Self::Auxiliary)) -> rust_startup::Environment;

        proof fn runtime_view(&self)
            ensures self.runtime_frame() == (self.frame(),self.installed(),!(self.errno_state() is Pending)),
                self.table() == self.image().0, self.pipe() == self.image().1,
                self.environment() == Self::original_environment(self.frame());

        // Keep the last wrapper state as a snapshot even after transfer.
        // The new image obtains each description whose exec flag is clear.
        fn replace(&mut self, path: &[u8], argv: &[Vec<u8>], environment: &[Vec<u8>]) -> (r: Result<(),i32>)
            requires old(self).installed() is None, !(old(self).errno_state() is Pending),
                old(self).image().1 == libc::SIG_DFL || old(self).image().1 == libc::SIG_IGN,
            ensures final(self).image() == old(self).image(), final(self).frame() == old(self).frame(),
                !(final(self).errno_state() is Pending),
                match r {
                    Err(e) => final(self).installed() is None && final(self).errno_state() == Errno::Read(e),
                    Ok(()) => final(self).installed() matches Some((p, a, env, fds, pipe, context))
                        && p == path@ && a == argv@ && env == environment@
                        && pipe == old(self).image().1 && context == old(self).frame().0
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

    spec fn installed_from(log: Seq<Attempt<i32>>, before: Image, process: ProcessContext,
        loaded: Option<native_invocation::InstalledImage>) -> bool {
        match log.last() {
            Attempt::Transfer(p,a,e,r) if log.len() > 0 && r is Ok => loaded matches Some((path,argv,environment,fds,pipe,context))
                && (path,argv,environment,pipe,context) == (p,a,e,before.1,process)
                && forall|fd:u32| #[trigger] after_exec(fd,before.0) ==
                    if fds.contains_key(fd) { Some(fds[fd]) } else { None },
            _ => loaded is None,
        }
    }

    spec fn reported_errno(log:Seq<Attempt<i32>>, errno:Errno) -> bool {
        log.len() > 0 ==> match log.last() {
            Attempt::DefaultPipe(Err(e)) | Attempt::Hook(_,Err(e)) | Attempt::Transfer(_,_,_,Err(e)) =>
                errno == Errno::Read(e),
            _ => true,
        }
    }

    struct NativeExec<K:KernelExec> {
        kernel: Option<K>,
        trace: Ghost<Seq<Attempt<i32>>>,
        initial: Ghost<Image>,
        frame: Ghost<(ProcessContext,K::Auxiliary)>,
        state: CallerState,
    }

    impl<K:KernelExec> Runtime for NativeExec<K> {
        type Error = i32;
        type Frame = (ProcessContext,K::Auxiliary);

        closed spec fn hooks(&self) -> Seq<CallerState> { caller_hooks(self.state) }
        closed spec fn log(&self) -> Seq<Attempt<i32>> { self.trace@ }
        closed spec fn context(&self) -> (CallerState,Image,Self::Frame) { (self.state,self.initial@,self.frame@) }
        closed spec fn ready(&self) -> bool {
            &&& self.kernel matches Some(kernel) && !(kernel.errno_state() is Pending)
                && kernel.image().1 != libc::SIG_ERR
                && kernel.frame() == self.frame@
                && frame(self.trace@,self.state,self.initial@,kernel.image())
                && installed_from(self.trace@,kernel.image(),self.frame@.0,kernel.installed())
                && reported_errno(self.trace@,kernel.errno_state())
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

    spec fn plan_words(plan:StandalonePlan) -> Seq<Seq<u8>> {
        seq![plan.argv0@] + plan.arguments@.map_values(|w:Vec<u8>| w@)
    }

    spec fn installed_plan(
        plan: StandalonePlan, environment: Seq<Vec<u8>>, entry: Image, context: ProcessContext,
        installed: native_invocation::InstalledImage,
    ) -> bool {
        &&& installed.0 == plan.vendor@
        &&& installed.1.map_values(|w:Vec<u8>| w@) == plan_words(plan)
        &&& installed.2 == environment && installed.4 == entry.1
        &&& installed.5 == context
        &&& same_stdio(installed.3,entry.0)
    }

    // The packaged invocation consumes the resolved plan. Linux supplies a
    // new image only after the actual restoration and direct replacement.
    fn native_overlay<K:KernelExec>(
        kernel:K, plan:&StandalonePlan, environment:&[Vec<u8>], Ghost(entry):Ghost<Image>,
    ) -> (outcome:(K,Result<(),i32>))
        requires
            kernel.installed() is None, !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR,
            startup_stdio(entry.0,kernel.image().0), native_invocation::inherited(plan.caller,entry),
            entry.1 == libc::SIG_DFL || entry.1 == libc::SIG_IGN,
            plan.vendor@.contains(b'/'), nul_free(plan.vendor@), nul_free(plan.argv0@),
            forall|i:int| 0 <= i < plan.arguments.len() ==> nul_free((#[trigger] plan.arguments@[i])@),
        ensures
            outcome.0.installed() is Some <==> outcome.1 is Ok,
            outcome.0.frame() == kernel.frame(),
            outcome.0.image().1 != libc::SIG_ERR,
            outcome.1 matches Err(e) ==> outcome.0.errno_state() == Errno::Read(e),
            outcome.0.installed() matches Some(image) ==> installed_plan(*plan,environment@,entry,kernel.frame().0,image),
    {
        let state = plan.caller;
        let ghost initial = kernel.image();
        let ghost initial_frame = kernel.frame();
        let mut session = NativeExec { kernel:Some(kernel), initial:Ghost(initial), frame:Ghost(initial_frame), state, trace:Ghost(Seq::empty()) };
        let reply = execute_packaged(&mut session,&plan.vendor,&plan.argv0,state,&plan.arguments,environment);
        let ghost log = session.trace@;
        let ghost expected = session.kernel->Some_0;
        let kernel = session.kernel.unwrap();
        proof {
            assert(kernel == expected);
            let before = kernel.image();
            let argv = choose|argv:Seq<Vec<u8>>| #[trigger] exec_prefix(log,caller_hooks(state),
                plan.vendor@,argv,environment@,reply) && argv.map_values(|w:Vec<u8>| w@) == plan_words(*plan);
            assert(exec_prefix(log,caller_hooks(state),plan.vendor@,argv,environment@,reply));
            if reply is Ok {
                assert(log.len() > 0 && (log.last() matches Attempt::Transfer(p,a,e,r) &&
                    p == plan.vendor@ && a == argv && e == environment@ && r is Ok));
                assert(before == restore_after((initial.0,libc::SIG_DFL),state));
                assert(before.0 =~= after_flags(initial.0,|fd:u32| missing(state,fd),true));
                restored_at_transfer(state,entry.0,initial.0,before.0);
                assert(kernel.installed() is Some);
                let image = kernel.installed()->Some_0;
                assert(kernel.installed() == Some(image));
                assert(image.0 == plan.vendor@ && image.1 == argv && image.2 == environment@ && image.4 == entry.1);
                assert forall|fd:u32| fd < 3 implies (#[trigger] image.3.contains_key(fd) == entry.0.contains_key(fd)
                    && (entry.0.contains_key(fd) ==> image.3[fd] == entry.0[fd].description)) by {
                    assert(after_exec(fd,before.0) == if image.3.contains_key(fd) { Some(image.3[fd]) } else { None });
                }
                assert(same_stdio(image.3,entry.0));
                assert(installed_plan(*plan,environment@,entry,initial_frame.0,image));
            } else {
                assert(!(log.last() matches Attempt::Transfer(_,_,_,r) && r is Ok));
                assert(match log.last() {
                    Attempt::DefaultPipe(r) | Attempt::Hook(_,r) | Attempt::Transfer(_,_,_,r) => r == reply,
                });
            }
        }
        (kernel,reply)
    }

    enum EntryOutcome {
        RuntimeFailed(rust_startup::Fatal),
        LookupFailed(i32),
        ExecFailed(Vec<u8>, Vec<u8>, i32),
        Transferred,
    }

    trait ExecLookup: KernelExec {
        spec fn installed_path(frame:(ProcessContext,Self::Auxiliary)) -> Seq<u8>;

        fn allocate(&self, min:usize) -> (capacity:usize)
            ensures capacity >= min;

        fn reserve(&self, capacity:usize, more:usize) -> (next:usize)
            requires more > 0,
            ensures next >= capacity + more;

        fn read_self_link(&mut self, path:&[u8], capacity:usize) -> (reply:Result<Vec<u8>,i32>)
            requires path@ == (b"/proc/self/exe")@, capacity > 0, !(old(self).errno_state() is Pending),
            ensures final(self).frame() == old(self).frame(), final(self).image() == old(self).image(),
                final(self).installed() == old(self).installed(), !(final(self).errno_state() is Pending),
                match reply {
                    Ok(bytes) => {
                        let target = Self::installed_path(old(self).frame());
                        bytes@ == target.take(if capacity <= target.len() {capacity as int} else {target.len() as int})
                    },
                    Err(error) => final(self).errno_state() == Errno::Read(error),
                },
            no_unwind;
    }

    struct LookupSession<K:ExecLookup> {
        kernel:K,
        history:Ghost<Seq<Lookup<i32>>>,
    }

    impl<K:ExecLookup> Link for LookupSession<K> {
        type Error = i32;
        type Frame = (Image,StartupFrame<K::Auxiliary>);

        closed spec fn log(&self) -> Seq<Lookup<i32>> { self.history@ }
        closed spec fn address(&self) -> Seq<u8> { (b"/proc/self/exe")@ }
        closed spec fn target(&self) -> Seq<u8> { K::installed_path(self.kernel.frame()) }
        closed spec fn ready(&self) -> bool { !(self.kernel.errno_state() is Pending) }
        closed spec fn observed_error(&self, error:i32) -> bool { self.kernel.errno_state() == Errno::Read(error) }
        closed spec fn frame(&self) -> Self::Frame {
            (self.kernel.image(), (self.kernel.frame(),self.kernel.installed(),!(self.kernel.errno_state() is Pending)))
        }

        fn capacity(&self, min:usize) -> usize { self.kernel.allocate(min) }
        fn grow(&self, capacity:usize, more:usize) -> usize { self.kernel.reserve(capacity,more) }
        fn read_link(&mut self, path:&[u8], capacity:usize) -> Result<Vec<u8>,i32> {
            let reply = self.kernel.read_self_link(path,capacity);
            self.history = Ghost(self.history@.push((path@,capacity,reply)));
            reply
        }
    }

    spec fn entry_ready<K:ExecLookup>(kernel:K, argc:usize, argv:Seq<Option<Vec<u8>>>,
        environment:Seq<Vec<u8>>, name:int, parent:int) -> bool
    {
        let path = K::installed_path(kernel.frame());
        &&& kernel.installed() is None && !(kernel.errno_state() is Pending) && kernel.faithful_capture()
        &&& (kernel.image().1 == libc::SIG_DFL || kernel.image().1 == libc::SIG_IGN)
        &&& startup_path::installed_name(path,name,parent) && nul_free(path)
        &&& argc <= argv.len() && argc <= isize::MAX
        &&& K::original_environment(kernel.frame()).1 == environment
        &&& forall|fd:u32| fd < 3 && #[trigger] kernel.image().0.contains_key(fd) ==>
                !kernel.image().0[fd].close_on_exec
        &&& forall|i:int| 0 <= i < argc ==> (#[trigger] argv[i] matches Some(word) && nul_free(word@))
    }

    spec fn vendor_at(path:Seq<u8>, name:int) -> Seq<u8> {
        path.take(name).push(b'.') + path.skip(name) + command_words::WRAPPED@
    }

    spec fn transferred<K:ExecLookup>(entry:K, image:native_invocation::InstalledImage,
        argc:usize, argv:Seq<Option<Vec<u8>>>, name:int) -> bool
    {
        let target = K::installed_path(entry.frame());
        &&& image.0 == vendor_at(target,name)
        &&& image.1.map_values(|w:Vec<u8>| w@) == if argc == 0 { seq![target.skip(name)] }
            else { argv.take(argc as int).map_values(|word:Option<Vec<u8>>| (word->Some_0)@) }
        &&& image.2 == K::original_environment(entry.frame()).1 && image.4 == entry.image().1
        &&& image.5 == entry.frame().0 && same_stdio(image.3,entry.image().0)
    }

    fn native_entry<K:ExecLookup>(
        kernel:K, argc:usize, argv_address:usize, argv:&[Option<Vec<u8>>], environment:&[Vec<u8>],
        Ghost(name):Ghost<int>, Ghost(parent):Ghost<int>,
    ) -> (outcome:(K,EntryOutcome))
        requires entry_ready(kernel,argc,argv@,environment@,name,parent),
        ensures
            outcome.0.installed() is Some <==> outcome.1 is Transferred,
            outcome.0.frame() == kernel.frame(),
            outcome.1 matches EntryOutcome::LookupFailed(error) ==>
                outcome.0.errno_state() == Errno::Read(error) && outcome.0.image().1 == libc::SIG_IGN,
            outcome.1 matches EntryOutcome::ExecFailed(basename, program, error) ==> {
                let target = K::installed_path(kernel.frame());
                &&& outcome.0.errno_state() == Errno::Read(error)
                &&& outcome.0.image().1 != libc::SIG_ERR
                &&& basename@ == target.skip(name)
                &&& program@ == vendor_at(target,name)
            },
            outcome.0.installed() matches Some(image) ==> transferred(kernel,image,argc,argv@,name),
    {
        let ghost entry = kernel.image();
        let (mut kernel,caller,_) = native_invocation::startup(kernel);
        proof { kernel.runtime_view(); }
        let initialization = rust_startup::initialize(&mut kernel,argc as isize,argv_address,0);
        proof { kernel.runtime_view(); }
        if let Err(reason) = initialization {
            return (kernel,EntryOutcome::RuntimeFailed(reason));
        }
        proof {
            assert(initialization is Ok);
            assert(libc::SIG_IGN != libc::SIG_ERR) by (bit_vector);
        }
        let original = pinned_args(argc,argv);
        let ghost words = original@;
        let (first,arguments) = command_words::capture(original.into_iter());
        let mut lookup = LookupSession { kernel, history:Ghost(Seq::empty()) };
        let result = startup_path::adjacent(&mut lookup,first,Ghost(name),Ghost(parent));
        let kernel = lookup.kernel;
        let (basename,vendor,argv0) = match result {
            Ok(parts) => parts,
            Err(error) => return (kernel,EntryOutcome::LookupFailed(error)),
        };
        proof {
            assert(words.len() == argc) by {
                if words.len() < argc { assert(argv@[words.len() as int] is Some); }
            }
            assert forall|i:int| 0 <= i < arguments.len() implies nul_free((#[trigger] arguments@[i])@) by {
                assert(0 <= i + 1 < argc);
                assert(words[i+1] == arguments@[i]);
                assert(argv@[i+1] matches Some(word) && nul_free(word@) && word@ == words[i+1]@);
            }
            if argc > 0 {
                assert(first == Some(words[0]));
                assert(argv@[0] matches Some(word) && nul_free(word@) && word@ == words[0]@);
                assert(first matches Some(word) && nul_free(word@));
            }
        }
        let plan = StandalonePlan { vendor,argv0,arguments,caller };
        let ghost target = K::installed_path(kernel.frame());
        proof {
            let expected = if argc == 0 { seq![target.skip(name)] }
                else { argv@.take(argc as int).map_values(|word:Option<Vec<u8>>| (word->Some_0)@) };
            assert(plan_words(plan) =~= expected) by {
                assert forall|i:int| 0 <= i < expected.len() implies #[trigger] plan_words(plan)[i] == expected[i] by {
                    if argc > 0 && i > 0 { assert(plan.arguments@[i-1] == words[i]); }
                }
            }
        }
        let (kernel,reply) = native_overlay(kernel,&plan,environment,Ghost(entry));
        match reply {
            Ok(()) => (kernel,EntryOutcome::Transferred),
            Err(error) => (kernel,EntryOutcome::ExecFailed(basename,plan.vendor,error)),
        }
    }

    enum RunOutcome<K> {
        RuntimeFailed(rust_startup::Fatal),
        Transferred,
        StartupFailed(u8, i32, WriteResult, Ghost<K>),
        ExecFailed(i32, i32, Option<WriteResult>, Ghost<K>),
    }

    fn run_packaged<K:ExecLookup + diag::Linux + Formatter>(
        kernel:K, argc:usize, argv_address:usize, argv:&[Option<Vec<u8>>], environment:&[Vec<u8>],
        Ghost(name):Ghost<int>, Ghost(parent):Ghost<int>,
    ) -> (outcome:(K,RunOutcome<K>))
        requires entry_ready(kernel,argc,argv@,environment@,name,parent),
        ensures
            outcome.0.installed() is Some <==> outcome.1 is Transferred,
            outcome.0.frame().0 == kernel.frame().0,
            outcome.0.installed() matches Some(image) ==> transferred(kernel,image,argc,argv@,name),
            match outcome.1 {
                RunOutcome::StartupFailed(code,error,receipt,before) => {
                    &&& code == 1 && before@.frame() == kernel.frame()
                    &&& before@.errno_state() == Errno::Read(error)
                    &&& diag::stderr_after(&before@,&outcome.0)
                    &&& diag::printed(&before@,&outcome.0,
                        diag::message(K::spelling(),(b"tool")@,None,Some(error)),receipt)
                },
                RunOutcome::ExecFailed(code,error,report,before) => {
                    let path = K::installed_path(kernel.frame());
                    &&& code == 127 && before@.frame() == kernel.frame()
                    &&& before@.errno_state() == Errno::Read(error) && before@.image().0 == outcome.0.image().0
                    &&& match report {
                        Some(receipt) => diag::stderr_after(&before@,&outcome.0) &&
                            diag::printed(&before@,&outcome.0,diag::message(K::spelling(),path.skip(name),
                                Some(vendor_at(path,name)),Some(error)),receipt),
                        None => outcome.0.image() == before@.image() && outcome.0.frame() == before@.frame(),
                    }
                },
                _ => true,
            },
    {
        let (mut kernel,result) = native_entry(kernel,argc,argv_address,argv,environment,Ghost(name),Ghost(parent));
        let before = Ghost(kernel);
        let result = match result {
            EntryOutcome::RuntimeFailed(reason) => RunOutcome::RuntimeFailed(reason),
            EntryOutcome::Transferred => RunOutcome::Transferred,
            EntryOutcome::LookupFailed(error) => {
                let (code,receipt) = diagnostic_exit::startup_failure(&mut kernel,Some(error));
                RunOutcome::StartupFailed(code,error,receipt,before)
            },
            EntryOutcome::ExecFailed(basename,program,error) => {
                let (code,receipt) = diagnostic_exit::exec_failure(&mut kernel,&basename,&program,error);
                RunOutcome::ExecFailed(code,error,receipt,before)
            },
        };
        (kernel,result)
    }

    spec fn missing(state: CallerState, slot: u32) -> bool {
        slot < 3 && state.closed_stdio@[slot as int]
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
