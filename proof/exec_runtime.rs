//! Refine the pinned Rust exec tail for the packaged pass-through command.

use vstd::prelude::*;

use crate::caller::{self, CallerState};
use crate::command_runtime::{self, caller_hooks, nul_free};
use crate::command_words::{self, Location, Standalone, StandalonePlan};
use crate::diagnostic_exit::{self, WriteResult};
use crate::execvp;
use crate::inheritance::{DescriptorTable, after_exec, after_flags};
use crate::musl_startup::libc_setup::{self, Loader, Setup, ThreadSetup};
use crate::musl_startup::rust_startup::{self, Runtime as RustRuntime, startup_stdio};
use crate::musl_startup::{self as crt, Aux, Event, Runtime as CrtRuntime, WORD};
use crate::native_arguments::{self as raw, Memory, Saved, byte_words};
use crate::native_commit::{self, Abi};
use crate::native_diagnostic::{self as diag, Formatter};
use crate::native_fcntl::Target;
use crate::native_invocation::{
    self, Controls, Errno, Image, Linux, PipeCalls, ProcessContext, controls, libc,
};
use crate::native_task;
use crate::startup_path::{self, Link, Lookup};
use crate::static_exit;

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
        Transfer(Seq<u8>, Seq<Vec<u8>>, Seq<Seq<u8>>, Result<(), E>),
    }

    // Transfer is reachable exactly after a successful reset and every hook.
    pub(super) open spec fn exec_prefix<E>(
        log: Seq<Attempt<E>>, hooks: Seq<CallerState>, program: Seq<u8>, argv: Seq<Vec<u8>>,
        environment: Seq<Seq<u8>>, result: Result<(), E>,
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
            spec fn exec_environment(&self) -> (usize, Seq<Seq<u8>>);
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
                final(self).exec_environment() == old(self).exec_environment(),
                final(self).context() == old(self).context(),
                final(self).log() == old(self).log().push(Attempt::DefaultPipe(r)),
        }
        fn callback(&mut self, index: usize) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(), index < old(self).hooks().len(), old(self).log().len() == index + 1,
                successful_hooks(old(self).log(), old(self).hooks()),
            ensures final(self).hooks() == old(self).hooks(),
                final(self).ready(),
                final(self).exec_environment() == old(self).exec_environment(),
                final(self).context() == old(self).context(),
                final(self).log() == old(self).log().push(Attempt::Hook(old(self).hooks()[index as int], r)),
        }
        fn execve(&mut self, program: &[u8], argv: &[Vec<u8>], address:usize, environment: Ghost<Seq<Seq<u8>>>) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(), old(self).log().len() == old(self).hooks().len() + 1,
                successful_hooks(old(self).log(), old(self).hooks()), old(self).exec_environment() == (address,environment@),
            ensures final(self).hooks() == old(self).hooks(),
                final(self).ready(),
                final(self).exec_environment() == old(self).exec_environment(),
                final(self).context() == old(self).context(),
                final(self).log() == old(self).log().push(Attempt::Transfer(program@, argv@, environment@, r)),
        }
    }
}

#[verus_spec(result =>
    requires old(io).ready(), old(io).log().len() == old(io).hooks().len() + 1, successful_hooks(old(io).log(), old(io).hooks()),
        program@.contains(b'/'), old(io).exec_environment() == (address,environment@),
    ensures final(io).log() == old(io).log().push(Attempt::Transfer(program@, argv@, environment@, result)),
        final(io).context() == old(io).context(), final(io).ready(),
)]
fn musl_execvp<I: Runtime>(
    io: &mut I,
    program: &[u8],
    argv: &[Vec<u8>],
    address: usize,
    environment: Ghost<Seq<Seq<u8>>>,
) -> Result<(), I::Error> {
    include!(concat!(env!("RUST_EXEC_TAIL"), "/musl.rs"))
}

#[verus_spec(result =>
    requires old(io).ready(), old(io).log().len() == 0, program@.contains(b'/'),
        old(io).exec_environment() == (address,environment@),
    ensures exec_prefix(final(io).log(), old(io).hooks(), program@, argv@, environment@, result),
        final(io).context() == old(io).context(), final(io).ready(),
)]
fn pinned_exec_tail<I: Runtime>(
    io: &mut I,
    program: &[u8],
    argv: &[Vec<u8>],
    address: usize,
    environment: Ghost<Seq<Seq<u8>>>,
) -> Result<(), I::Error> {
    include!(concat!(env!("RUST_EXEC_TAIL"), "/reset.rs"))?;
    let count = io.hook_count();
    #[verus_spec(
        invariant io.ready(), io.hooks() == old(io).hooks(), count == io.hooks().len(), io.context() == old(io).context(),
            io.exec_environment() == old(io).exec_environment(),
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
        old(io).hooks() == caller_hooks(state), old(io).exec_environment() == (inherited,environment@),
        forall|i: int| 0 <= i < tail.len() ==> nul_free((#[trigger] tail@[i])@),
    ensures final(io).ready(), final(io).context() == old(io).context(),
        exec_prefix(final(io).log(), caller_hooks(state), program@, result.1@, environment@, result.0),
        byte_words(result.1@) == seq![first@] + byte_words(tail@),
)]
fn execute_packaged<I: Runtime>(
    io: &mut I,
    program: &[u8],
    first: &[u8],
    state: CallerState,
    tail: &[Vec<u8>],
    inherited: usize,
    environment: Ghost<Seq<Seq<u8>>>,
) -> (Result<(), I::Error>, Ghost<Seq<Vec<u8>>>) {
    let command = command_runtime::prepare(program, first, state, tail);
    let address = rust_startup::environment::inherited_environment_address(&command, inherited);
    let (path, words) = command_runtime::exec_arguments(
        &command,
        verus_exec_expr!(Ghost(first@)),
        verus_exec_expr!(Ghost(tail@)),
    );
    let result = pinned_exec_tail(io, path, &words, address, environment);
    (result, verus_exec_expr!(Ghost(words@)))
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

    spec fn executable_input<L: Location,E>(executable: Result<L,E>) -> bool {
        match executable {
            Err(_) => true,
            Ok(path) => path.name() matches Some(name) ==> viable(path,name),
        }
    }

    proof fn startup_failures_admitted<L: Location,E>(path: L, error: E)
        ensures executable_input::<L,E>(Err(error)),
            path.name() is None ==> executable_input::<L,E>(Ok(path)),
    {}
}

#[verus_spec(result =>
    requires old(startup).events().len() == 0, old(io).ready(), old(io).log().len() == 0,
        old(io).hooks() == caller_hooks(old(startup).caller()), old(io).exec_environment() == (inherited,environment@),
        executable_input(old(startup).executable()),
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
    inherited: usize,
    environment: Ghost<Seq<Seq<u8>>>,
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
    let (reply, words) = execute_packaged(
        io,
        &plan.vendor,
        &plan.argv0,
        plan.caller,
        &plan.arguments,
        inherited,
        environment,
    );
    proof! { assert(exec_prefix(io.log(),caller_hooks(plan.caller),plan.vendor@,words@,environment@,reply)); }
    Some(reply)
}

verus! {
    type StartupFrame<A> = ((ProcessContext,A),Option<native_invocation::InstalledImage>,bool,Seq<execvp::Call>,Seq<static_exit::Event>);
    type StartupView<A> = (Image,StartupFrame<A>,native_invocation::Links,PipeCalls);

    spec fn startup_view<K:Linux+?Sized>(k:&K,prior:native_invocation::Links) -> StartupView<K::Auxiliary> {
        (k.image(),(k.frame(),k.installed(),!(k.errno_state() is Pending),k.native_calls(),k.shutdown()),prior,k.pipe_calls())
    }

    trait KernelExec: RustRuntime {
        type EntryMemory: Memory;
        spec fn entry_memory(frame:(ProcessContext,Self::Auxiliary)) -> Self::EntryMemory;
        spec fn architecture(frame:(ProcessContext,Self::Auxiliary)) -> Abi;
        fn memory(&self) -> (memory: &Self::EntryMemory)
            ensures *memory == Self::entry_memory(self.frame());
        spec fn stack_pointer(frame:(ProcessContext,Self::Auxiliary)) -> usize;

        proof fn linked_abi(&self)
            ensures Self::fcntl_target() == Target::Musl(Self::architecture(self.frame()));

        fn saved_cells(&self) -> (saved:&Saved)
            requires self.startup().arguments is Some,
            ensures self.startup().arguments == Some((saved.argc,saved.argv));

        // A returning kernel execve gives a negative errno. None is a
        // terminal transfer receipt, since Linux has no successful return.
        fn raw_execve(&mut self, number:u32, path: &[u8], argv: &[Vec<u8>], envp:usize) -> (r: Option<i64>)
            requires old(self).installed() is None, !(old(self).errno_state() is Pending),
                number == execve_number(Self::architecture(old(self).frame())),
                envp != 0, envp % WORD == 0,
                old(self).image().1 == libc::SIG_DFL || old(self).image().1 == libc::SIG_IGN,
            ensures final(self).image() == old(self).image(), final(self).frame() == old(self).frame(),
                final(self).errno_state() == Errno::Clear, final(self).self_links() == old(self).self_links(), final(self).shutdown()==old(self).shutdown(),
                controls(final(self)) == controls(old(self)),
                final(self).native_calls() == old(self).native_calls().push(transfer(final(self),path@,argv@,envp,
                    raw::environment(&Self::entry_memory(old(self).frame()),envp),
                    match r { None => Ok(()), Some(raw) => Err((-(raw as int)) as i32) })),
                match r {
                    Some(raw) => -4095 <= raw < 0 && final(self).installed() is None,
                    None => replaced(&Self::entry_memory(old(self).frame()),old(self).image(),
                        old(self).frame().0,final(self).installed(),path@,argv@,envp),
                };

        fn write_exec_error(&mut self, error:i32)
            requires old(self).errno_state() == Errno::Clear,
            ensures final(self).errno_state() == Errno::Pending(error), final(self).self_links() == old(self).self_links(), final(self).shutdown()==old(self).shutdown(),
                controls(final(self)) == controls(old(self)),
                final(self).native_calls() == old(self).native_calls(),
                final(self).frame() == old(self).frame(), final(self).image() == old(self).image(),
                final(self).installed() == old(self).installed();
    }

    spec fn transfer<K:Linux>(kernel:&K,path:Seq<u8>,words:Seq<Vec<u8>>,envp:usize,env:Seq<Seq<u8>>,r:Result<(),i32>)
        -> execvp::Call {
        execvp::Call {
            origin:execvp::Origin::Command, path, args:byte_words(words),
            context:execvp::Context { process:kernel.frame().0, ready:kernel.image(), envp,
                environment:env },
            result:match r { Err(e) => Err(e), Ok(()) => Ok(kernel.installed()->Some_0) },
        }
    }

    spec fn replaced<M:Memory>(memory:&M, before:Image, process:ProcessContext,
        installed:Option<native_invocation::InstalledImage>, path:Seq<u8>, argv:Seq<Vec<u8>>, envp:usize) -> bool
    {
        installed matches Some(image)
            && image.0 == path && image.1 == argv
            && raw::terminated(memory,envp,byte_words(image.2))
            && install_effects(image,before,process)
    }

    spec fn execve_number(abi:Abi) -> u32 {
        match abi { Abi::Arm => 221, Abi::X86 => 59 }
    }

    fn number(abi:Abi) -> (number:u32)
        ensures number == execve_number(abi),
    {
        match abi {
            Abi::Arm => include!(concat!(env!("RUST_EXEC_TAIL"), "/execve-aarch64.rs")),
            Abi::X86 => include!(concat!(env!("RUST_EXEC_TAIL"), "/execve-x86_64.rs")),
        }
    }

    fn native_execve<K:KernelExec>(kernel:&mut K, path:&[u8], argv:&[Vec<u8>], envp:usize) -> (r:Result<(),i32>)
        requires old(kernel).installed() is None, !(old(kernel).errno_state() is Pending),
            envp != 0, envp % WORD == 0,
            old(kernel).image().1 == libc::SIG_DFL || old(kernel).image().1 == libc::SIG_IGN,
        ensures final(kernel).image() == old(kernel).image(), final(kernel).frame() == old(kernel).frame(),
            final(kernel).self_links() == old(kernel).self_links(), final(kernel).shutdown()==old(kernel).shutdown(), controls(final(kernel)) == controls(old(kernel)),
            final(kernel).native_calls() == old(kernel).native_calls().push(transfer(final(kernel),path@,argv@,envp,
                raw::environment(&K::entry_memory(old(kernel).frame()),envp),r)),
            !(final(kernel).errno_state() is Pending),
            match r {
                Err(e) => final(kernel).installed() is None && final(kernel).errno_state() == Errno::Read(e),
                Ok(()) => replaced(&K::entry_memory(old(kernel).frame()),old(kernel).image(),
                    old(kernel).frame().0,final(kernel).installed(),path@,argv@,envp),
            },
    {
        proof { kernel.linked_abi(); }
        let abi = kernel.fcntl_target_word().architecture();
        let number = number(abi);
        let raw = include!(concat!(env!("RUST_EXEC_TAIL"), "/raw-execve.rs"));
        match raw {
            None => Ok(()),
            Some(raw) => {
                let (failed,error) = native_commit::musl_return(raw);
                assert(failed == -1);
                kernel.write_exec_error(error);
                Err(include!(concat!(env!("RUST_EXEC_TAIL"), "/return-exec-error.rs")))
            }
        }
    }

    spec fn original_environment<K:KernelExec>(frame:(ProcessContext,K::Auxiliary)) -> (usize,Seq<Seq<u8>>) {
        let sp = K::stack_pointer(frame);
        let count = K::entry_memory(frame).slots()[sp];
        let envp = (sp + (count as int + 2) * WORD) as usize;
        (envp, raw::environment(&K::entry_memory(frame),envp))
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
                Attempt::Hook(_, reply) => native_invocation::restore_effect(reset,current,state,reply),
                Attempt::Transfer(..) => current == restore_after(reset,state),
            }
        }
    }

    spec fn installed_from(log: Seq<Attempt<i32>>, before: Image, process: ProcessContext,
        loaded: Option<native_invocation::InstalledImage>) -> bool {
        match log.last() {
            Attempt::Transfer(p,a,e,r) if log.len() > 0 && r is Ok => loaded matches Some(image)
                && (image.0,image.1) == (p,a) && byte_words(image.2) == e && install_effects(image,before,process),
            _ => loaded is None,
        }
    }

    #[verifier::inline]
    pub(super) open spec fn install_effects(installed:native_invocation::InstalledImage, ready:Image, process:ProcessContext) -> bool {
        &&& installed.4 == ready.1 && installed.5 == process
        &&& forall|fd:u32| #[trigger] after_exec(fd,ready.0) == installed_fd(installed.3,fd)
    }

    pub(super) proof fn installed_descriptor(installed:native_invocation::InstalledImage,ready:Image,
        process:ProcessContext,fd:u32)
        requires install_effects(installed,ready,process),
        ensures after_exec(fd,ready.0) == installed_fd(installed.3,fd),
    {}

    spec fn reported_errno(log:Seq<Attempt<i32>>, errno:Errno) -> bool {
        log.len() > 0 ==> (overlay_reply(log) matches Err(e) ==> errno == Errno::Read(e))
    }

    // The absolute-path branch attempts one execve after successful setup.
    // A failed setup makes no call. The first returning errno ends the attempt.
    spec fn attempted_transfer<K:KernelExec>(prior:Seq<execvp::Call>,kernel:&K,log:Seq<Attempt<i32>>) -> bool {
        &&& installed_from(log,kernel.image(),kernel.frame().0,kernel.installed())
        &&& match log.last() {
            Attempt::Transfer(path,words,env,reply) if log.len() > 0 =>
                kernel.native_calls() == prior.push(transfer(kernel,path,words,original_environment::<K>(kernel.frame()).0,env,reply)),
            _ => kernel.native_calls() == prior,
        }
    }

    spec fn setup_calls(target:Target,log:Seq<Attempt<i32>>,state:CallerState,start:Image,current:Image,
        prior:Controls,calls:Controls) -> bool {
        if log.len()==0 { calls==prior } else {
            let raw = if log[0] matches Attempt::DefaultPipe(Ok(_)) {start.1} else {libc::SIG_ERR};
            let reset=(prior.0.push((libc::SIG_DFL,raw)),prior.1);
            if log.len()>1 && log[1] is Hook {
                native_invocation::restore_calls(target,reset,calls,(start.0,libc::SIG_DFL),current,state,log[1]->Hook_1)
            } else { calls==reset }
        }
    }

    struct NativeExec<K:KernelExec> {
        kernel: Option<K>,
        trace: Ghost<Seq<Attempt<i32>>>,
        initial: Ghost<Image>,
        prior: Ghost<Controls>,
        frame: Ghost<native_invocation::ExecFrame<K::Auxiliary>>,
        state: CallerState,
    }

    impl<K:KernelExec> Runtime for NativeExec<K> {
        type Error = i32;
        type Frame = (native_invocation::ExecFrame<K::Auxiliary>, Controls);

        closed spec fn hooks(&self) -> Seq<CallerState> { caller_hooks(self.state) }
        closed spec fn log(&self) -> Seq<Attempt<i32>> { self.trace@ }
        closed spec fn context(&self) -> (CallerState,Image,Self::Frame) { (self.state,self.initial@,(self.frame@,self.prior@)) }
        closed spec fn exec_environment(&self) -> (usize, Seq<Seq<u8>>) { original_environment::<K>(self.frame@.0) }
        closed spec fn ready(&self) -> bool {
            &&& self.exec_environment().0 != 0 && self.exec_environment().0 % WORD == 0
            &&& self.kernel matches Some(kernel) && !(kernel.errno_state() is Pending)
                && kernel.image().1 != libc::SIG_ERR
                && kernel.frame() == self.frame@.0 && kernel.self_links() == self.frame@.2 && kernel.shutdown()==self.frame@.3
                && attempted_transfer(self.frame@.1,&kernel,self.trace@)
                && setup_calls(K::fcntl_target(),self.trace@,self.state,self.initial@,kernel.image(),self.prior@,controls(&kernel))
                && frame(self.trace@,self.state,self.initial@,kernel.image())
                && reported_errno(self.trace@,kernel.errno_state())
        }

        fn hook_count(&self) -> usize { if caller::needs_restore(self.state) { 1 } else { 0 } }

        fn reset_pipe(&mut self) -> Result<(),i32> {
            let mut kernel = self.kernel.take().unwrap();
            let r = native_invocation::default_pipe(&mut kernel);
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::DefaultPipe(r)));
            proof {
                assert(self.trace@[0]==Attempt::DefaultPipe(r));
                assert(self.kernel.unwrap().pipe_calls() == self.prior@.0.push((libc::SIG_DFL,
                    if r is Ok {self.initial@.1} else {libc::SIG_ERR})));
                assert(setup_calls(K::fcntl_target(),self.trace@,self.state,self.initial@,self.kernel.unwrap().image(),self.prior@,controls(&self.kernel.unwrap())));
                assert(self.ready());
            }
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

        fn execve(&mut self, path: &[u8], words: &[Vec<u8>], address:usize, environment: Ghost<Seq<Seq<u8>>>) -> Result<(),i32> {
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
            let r = native_execve(&mut kernel,path,words,address);
            proof {
                if let Some(image) = kernel.installed() {
                    raw::observes_environment(&K::entry_memory(self.frame@.0),address,byte_words(image.2));
                }
            }
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::Transfer(path@,words@,environment@,r)));
            r
        }
    }

    pub(super) open spec fn installed_fd(descriptors:Map<u32,int>, fd:u32) -> Option<int> {
        if descriptors.contains_key(fd) { Some(descriptors[fd]) } else { None }
    }

    spec fn same_stdio(descriptors:Map<u32,int>, entry:DescriptorTable) -> bool {
        forall|fd:u32| fd < 3 ==> #[trigger] installed_fd(descriptors,fd) ==
            (if entry.contains_key(fd) { Some(entry[fd].description) } else { None })
    }

    // Describe installed streams from the actual terminal replies, even
    // when a live slot was conservatively treated as missing.
    spec fn streams(entry:Image,record:native_invocation::CaptureRecord,image:native_invocation::InstalledImage) -> bool {
        let a = caller::answers(record.0);
        &&& a.len() == 4
        &&& image.4 == (if a[3].1.result == 0 { entry.1 } else { libc::SIG_DFL })
        &&& forall|fd:u32| fd < 3 ==> {
            &&& #[trigger] image.3.contains_key(fd) == (a[fd as int].1.result >= 0)
            &&& image.3.contains_key(fd) ==> entry.0.contains_key(fd) && image.3[fd] == entry.0[fd].description
        }
        &&& a[3].1.result == 0 && (forall|i:int| 0 <= i < 3 ==>
            (#[trigger] a[i]).1.result >= 0 || a[i].1.errno == libc::EBADF) ==>
            image.4 == entry.1 && same_stdio(image.3,entry.0)
    }

    spec fn plan_words(plan:StandalonePlan) -> Seq<Seq<u8>> {
        seq![plan.argv0@] + plan.arguments@.map_values(|w:Vec<u8>| w@)
    }

    spec fn installed_plan(
        plan: StandalonePlan, environment: Seq<Seq<u8>>, runtime: Image, context: ProcessContext,
        installed: native_invocation::InstalledImage,
    ) -> bool {
        &&& installed.0 == plan.vendor@
        &&& installed.1.map_values(|w:Vec<u8>| w@) == plan_words(plan)
        &&& byte_words(installed.2) == environment
        &&& install_effects(installed,restore_after((runtime.0,libc::SIG_DFL),plan.caller),context)
    }

    struct OverlayTrace {
        attempts: Seq<Attempt<i32>>,
        words: Seq<Vec<u8>>,
    }

    // The packaged invocation consumes the resolved plan. Linux supplies a
    // new image only after the actual restoration and direct replacement.
    fn native_overlay<K:KernelExec>(
        kernel:K, plan:&StandalonePlan, envp:usize, environment:Ghost<Seq<Seq<u8>>>,
    ) -> (outcome:(K,Result<(),i32>,Ghost<OverlayTrace>))
        requires
            kernel.installed() is None, !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR,
            original_environment::<K>(kernel.frame()) == (envp,environment@), envp != 0, envp % WORD == 0,
            plan.vendor@.contains(b'/'), nul_free(plan.vendor@), nul_free(plan.argv0@),
            forall|i:int| 0 <= i < plan.arguments.len() ==> nul_free((#[trigger] plan.arguments@[i])@),
        ensures
            outcome.0.installed() is Some <==> outcome.1 is Ok,
            outcome.0.frame() == kernel.frame(), outcome.0.self_links() == kernel.self_links(), outcome.0.shutdown()==kernel.shutdown(),
            outcome.0.image().1 != libc::SIG_ERR,
            outcome.1 matches Err(e) ==> outcome.0.errno_state() == Errno::Read(e),
            frame(outcome.2@.attempts,plan.caller,kernel.image(),outcome.0.image()),
            attempted_transfer(kernel.native_calls(),&outcome.0,outcome.2@.attempts),
            setup_calls(K::fcntl_target(),outcome.2@.attempts,plan.caller,kernel.image(),outcome.0.image(),controls(&kernel),controls(&outcome.0)),
            overlay_reply(outcome.2@.attempts) == outcome.1,
            exec_prefix(outcome.2@.attempts,caller_hooks(plan.caller),
                plan.vendor@,outcome.2@.words,environment@,outcome.1),
            byte_words(outcome.2@.words) == plan_words(*plan),
            outcome.0.installed() matches Some(image) ==>
                installed_plan(*plan,environment@,kernel.image(),kernel.frame().0,image),
    {
        let state = plan.caller;
        let ghost initial = kernel.image();
        let ghost initial_frame = native_invocation::exec_frame(&kernel);
        let mut session = NativeExec { prior:Ghost(controls(&kernel)),kernel:Some(kernel), initial:Ghost(initial),
            frame:Ghost(initial_frame), state, trace:Ghost(Seq::empty()) };
        let (reply,Ghost(argv)) = execute_packaged(&mut session,&plan.vendor,&plan.argv0,state,&plan.arguments,envp,environment);
        let ghost log = session.trace@;
        let ghost expected = session.kernel->Some_0;
        let kernel = session.kernel.unwrap();
        proof {
            assert(kernel == expected);
            let before = kernel.image();
            assert(exec_prefix(log,caller_hooks(state),plan.vendor@,argv,environment@,reply));
            if reply is Ok {
                assert(log.len() > 0 && (log.last() matches Attempt::Transfer(p,a,e,r) &&
                    p == plan.vendor@ && a == argv && e == environment@ && r is Ok));
                assert(before == restore_after((initial.0,libc::SIG_DFL),state));
                assert(before.0 =~= after_flags(initial.0,|fd:u32| missing(state,fd),true));
                assert(kernel.installed() is Some);
                let image = kernel.installed()->Some_0;
                assert(kernel.installed() == Some(image));
                assert(install_effects(image,before,initial_frame.0.0));
                assert(installed_plan(*plan,environment@,initial,initial_frame.0.0,image));
            } else {
                assert(!(log.last() matches Attempt::Transfer(_,_,_,r) && r is Ok));
                assert(overlay_reply(log) == reply);
            }
        }
        (kernel,reply,Ghost(OverlayTrace { attempts:log,words:argv }))
    }

    pub(super) trait ReadLink: Linux {
        spec fn installed_path(frame:(ProcessContext,Self::Auxiliary)) -> Seq<u8>;

        fn allocate(&self, min:usize) -> (capacity:usize)
            requires min <= isize::MAX,
            ensures min <= capacity <= isize::MAX;

        fn reserve(&self, capacity:usize, more:usize) -> (next:usize)
            requires more > 0, capacity + more <= isize::MAX,
            ensures capacity + more <= next <= isize::MAX;

        // The libc call returns the initialized prefix of its live buffer.
        fn read_self_link(&mut self, path:&[u8], capacity:usize) -> (reply:(isize,Vec<u8>))
            requires path@ == (b"/proc/self/exe")@, 0 < capacity <= isize::MAX, !(old(self).errno_state() is Pending),
            ensures final(self).frame() == old(self).frame(), final(self).image() == old(self).image(),
                final(self).native_calls() == old(self).native_calls(),
                final(self).installed() == old(self).installed(),
                reply.0 == -1 || 0 <= reply.0 <= capacity,
                controls(final(self)) == controls(old(self)),
                final(self).shutdown()==old(self).shutdown(), final(self).self_links() == old(self).self_links().push((path@,capacity,if reply.0 == -1 {
                    Err(final(self).errno_state()->Pending_0)
                } else { Ok(reply.1) })),
                if reply.0 == -1 { final(self).errno_state() is Pending } else {
                    let target = Self::installed_path(old(self).frame());
                    &&& final(self).errno_state() == Errno::Clear
                    &&& reply.1.len() == reply.0
                    &&& reply.1@ == target.take(if capacity <= target.len() {capacity as int} else {target.len() as int})
                },
            no_unwind;
    }

    pub(super) struct LookupSession<K:ReadLink> {
        kernel:K,
        prior:Ghost<native_invocation::Links>,
    }

    impl<K:ReadLink> LookupSession<K> {
        pub(super) closed spec fn actor(&self) -> K { self.kernel }
    }

    pub(super) fn begin_lookup<K:ReadLink>(kernel:K) -> (io:LookupSession<K>)
        requires !(kernel.errno_state() is Pending),
        ensures io.log().len() == 0, io.ready(), io.address() == b"/proc/self/exe"@,
            io.target() == K::installed_path(kernel.frame()), io.actor() == kernel,
    {
        let prior=Ghost(kernel.self_links());
        proof { assert(kernel.self_links().skip(prior@.len() as int) =~= Seq::<Lookup<i32>>::empty()); }
        LookupSession { kernel, prior }
    }

    impl<K:ReadLink> Link for LookupSession<K> {
        type Error = i32;
        type Frame = (StartupView<K::Auxiliary>,native_invocation::Marks);

        closed spec fn log(&self) -> Seq<Lookup<i32>> {
            self.kernel.self_links().skip(self.prior@.len() as int)
        }
        closed spec fn address(&self) -> Seq<u8> { (b"/proc/self/exe")@ }
        closed spec fn target(&self) -> Seq<u8> { K::installed_path(self.kernel.frame()) }
        closed spec fn ready(&self) -> bool {
            !(self.kernel.errno_state() is Pending) && self.kernel.self_links() == self.prior@ + self.log()
        }
        closed spec fn observed_error(&self, error:i32) -> bool { self.kernel.errno_state() == Errno::Read(error) }
        closed spec fn frame(&self) -> Self::Frame {
            (startup_view(&self.kernel,self.prior@),self.kernel.marks())
        }

        fn capacity(&self, min:usize) -> usize { self.kernel.allocate(min) }
        fn grow(&self, capacity:usize, more:usize) -> usize { self.kernel.reserve(capacity,more) }
        fn read_link(&mut self, path:&[u8], capacity:usize) -> Result<Vec<u8>,i32> {
            let (raw,bytes) = self.kernel.read_self_link(path,capacity);
            let reply = if raw == -1 { Err(native_invocation::last_error(&mut self.kernel)) } else { Ok(bytes) };
            proof {
                assert(self.log() =~= old(self).log().push((path@,capacity,reply)));
                assert(self.kernel.self_links() =~= self.prior@ + self.log());
            }
            reply
        }
    }

    spec fn entry_ready<K:KernelExec + ReadLink>(kernel:K, argc:usize, argv:usize,
        envp:usize, name:int, parent:int) -> bool
    {
        let path = K::installed_path(kernel.frame());
        &&& kernel.installed() is None && !(kernel.errno_state() is Pending)
        &&& (kernel.image().1 == libc::SIG_DFL || kernel.image().1 == libc::SIG_IGN)
        &&& startup_path::installed_name(path,name,parent) && nul_free(path) && path.len() < isize::MAX
        &&& argc <= isize::MAX && argv != 0
        &&& raw::admitted(Saved {argc:argc as isize,argv},&K::entry_memory(kernel.frame()))
        &&& raw::reached(&K::entry_memory(kernel.frame()),argv,argc as int)
        &&& original_environment::<K>(kernel.frame()).0 == envp
        &&& exists|words: Seq<Seq<u8>>| raw::terminated(&K::entry_memory(kernel.frame()),envp,words)
        &&& forall|fd:u32| fd < 3 && #[trigger] kernel.image().0.contains_key(fd) ==>
                !kernel.image().0[fd].close_on_exec
    }

    spec fn vendor_at(path:Seq<u8>, name:int) -> Seq<u8> {
        path.take(name).push(b'.') + path.skip(name) + command_words::WRAPPED@
    }

    spec fn entry_words<K:KernelExec + ReadLink>(entry:K, argc:usize, argv:usize, name:int,
        words:Seq<Seq<u8>>) -> bool
    {
        if argc == 0 { words == seq![K::installed_path(entry.frame()).skip(name)] } else {
            words.len() == argc && raw::entries(&K::entry_memory(entry.frame()),argv,words)
        }
    }

    spec fn transferred<K:KernelExec + ReadLink>(entry:K, image:native_invocation::InstalledImage,
        argc:usize, argv:usize, name:int, basis:(CallerState,Image)) -> bool
    {
        let target = K::installed_path(entry.frame());
        &&& image.0 == vendor_at(target,name)
        &&& entry_words(entry,argc,argv,name,byte_words(image.1))
        &&& byte_words(image.2) == original_environment::<K>(entry.frame()).1
        &&& raw::terminated(&K::entry_memory(entry.frame()),original_environment::<K>(entry.frame()).0,byte_words(image.2))
        &&& basis.1.1 == libc::SIG_IGN && startup_stdio(entry.image().0,basis.1.0)
        &&& install_effects(image,restore_after((basis.1.0,libc::SIG_DFL),basis.0),entry.frame().0)
    }

    enum RunOutcome {
        RuntimeFailed(rust_startup::Fatal),
        Transferred,
        StartupFailed(u8, i32, WriteResult),
        ExecFailed(i32, i32, Option<WriteResult>),
    }

    // Keep the native observations independently of the wrapper's report.
    // The lookup and overlay histories come from the same sessions that
    // make the calls. 'before' is the process just before any diagnostic.
    struct Observations<K> {
        caller: CallerState,
        capture: (K,native_invocation::CaptureRecord),
        runtime: K,
        lookup: Seq<Lookup<i32>>,
        overlay: Option<OverlayTrace>,
        before: K,
    }

    spec fn overlay_reply(log:Seq<Attempt<i32>>) -> Result<(),i32> {
        match log.last() {
            Attempt::DefaultPipe(r) | Attempt::Hook(_,r) | Attempt::Transfer(_,_,_,r) => r,
        }
    }

    spec fn attempted<K:KernelExec + ReadLink>(entry:K, seen:Observations<K>,
        argc:usize, argv:usize, name:int, error:Option<i32>) -> bool
    {
        let program = vendor_at(K::installed_path(entry.frame()),name);
        &&& seen.lookup.last().2 is Ok
        &&& seen.overlay matches Some(trace) && {
            let reply = overlay_reply(trace.attempts);
            &&& frame(trace.attempts,seen.caller,seen.runtime.image(),seen.before.image())
            &&& attempted_transfer(entry.native_calls(),&seen.before,trace.attempts)
            &&& setup_calls(K::fcntl_target(),trace.attempts,seen.caller,seen.runtime.image(),seen.before.image(),
                controls(&seen.runtime),controls(&seen.before))
            &&& exec_prefix(trace.attempts,caller_hooks(seen.caller),program,trace.words,
                original_environment::<K>(entry.frame()).1,reply)
            &&& error == match reply { Err(e) => Some(e), Ok(_) => None }
            &&& entry_words(entry,argc,argv,name,byte_words(trace.words))
        }
    }

    spec fn packaged_result<K:KernelExec + ReadLink + diag::Linux + Formatter>(
        entry:K, after:K, result:RunOutcome, seen:Observations<K>, argc:usize, argv:usize, name:int) -> bool
    {
        let before = seen.before;
        let path = K::installed_path(entry.frame());
        &&& native_invocation::exec_frame(&seen.runtime)==native_invocation::exec_frame(&entry)
        &&& seen.capture.0.pipe_calls()==entry.pipe_calls()
        &&& before.frame() == entry.frame() && after.frame().0 == entry.frame().0
        &&& before.self_links() == entry.self_links() + seen.lookup && before.shutdown()==entry.shutdown()
        &&& before.installed() == after.installed() && native_invocation::same_activity(&before,&after)
        &&& seen.overlay is None ==> before.native_calls() == entry.native_calls() && controls(&before) == controls(&seen.runtime)
        &&& after.installed() is Some <==> result is Transferred
        &&& startup_stdio(entry.image().0,seen.runtime.image().0)
        &&& rust_startup::repairs(entry.image().0,seen.runtime.image().0)
        &&& rust_startup::setup(&entry,&seen.runtime,match result {RunOutcome::RuntimeFailed(e)=>Err(e),_=>Ok(())})
        &&& rust_startup::initialized(&seen.runtime,match result {RunOutcome::RuntimeFailed(e)=>Err(e),_=>Ok(())})
        &&& !(result is RuntimeFailed) ==> seen.runtime.image().1 == libc::SIG_IGN && seen.lookup.len() > 0
            && startup_path::resolution(seen.lookup,(b"/proc/self/exe")@,path,seen.lookup.last().2)
        &&& match result {
            RunOutcome::RuntimeFailed(_) => seen.lookup.len() == 0 && seen.overlay is None &&
                before == seen.runtime && after == before,
            RunOutcome::Transferred => after == before && attempted(entry,seen,argc,argv,name,None)
                && (after.installed() matches Some(image)
                    && transferred(entry,image,argc,argv,name,(seen.caller,seen.runtime.image()))),
            RunOutcome::StartupFailed(code,error,receipt) => {
                &&& code == 1 && seen.lookup.last().2 == Err(error) && seen.overlay is None
                &&& before.image() == seen.runtime.image() && before.errno_state() == Errno::Read(error)
                &&& after.pipe_calls() == before.pipe_calls() && diag::stderr_after(&before,&after)
                &&& diag::printed(&before,&after,diag::message(K::spelling(),(b"tool")@,None,Some(error)),receipt)
            },
            RunOutcome::ExecFailed(code,error,report) => {
                &&& code == 127 && attempted(entry,seen,argc,argv,name,Some(error))
                &&& before.errno_state() == Errno::Read(error) && before.image().0 == after.image().0
                &&& native_invocation::guard_attempt(&before,&after,report is Some)
                &&& match report {
                    Some(receipt) => diag::stderr_after(&before,&after) &&
                        diag::printed(&before,&after,diag::message(K::spelling(),path.skip(name),
                            Some(vendor_at(path,name)),Some(error)),receipt),
                    None => after.image() == before.image() && after.frame() == before.frame(),
                }
            },
        }
    }

    proof fn captured_transfer<K:PackagedProcess>(initial:K, setup:K, seen:Observations<K>,
        image:native_invocation::InstalledImage, argc:usize, argv:usize, name:int)
        requires
            setup.image()==initial.image(), initial.image().1==libc::SIG_DFL || initial.image().1==libc::SIG_IGN,
            native_invocation::recorded(&setup,&seen.capture.0,seen.capture.1,seen.caller),
            transferred(initial,image,argc,argv,name,(seen.caller,seen.runtime.image())),
        ensures streams(initial.image(),seen.capture.1,image),
    {
        let entry = initial.image();
        let log = seen.capture.1.0;
        let a = caller::answers(log);
        let state = seen.caller;
        let runtime = seen.runtime.image().0;
        let ready = restore_after((runtime,libc::SIG_DFL),state);
        native_invocation::answer_sources(entry,log);
        assert(a[3].0 == caller::Probe::Pipe);
        assert forall|fd:u32| fd < 3 implies {
            &&& #[trigger] image.3.contains_key(fd) == (a[fd as int].1.result >= 0)
            &&& image.3.contains_key(fd) ==> entry.0.contains_key(fd) && image.3[fd] == entry.0[fd].description
        } by {
            assert(fd == 0 || fd == 1 || fd == 2);
            assert(a[fd as int].0 == caller::Probe::Flags(fd as i32));
            assert(state.closed_stdio@[fd as int] == (a[fd as int].1.result < 0));
            assert(after_exec(fd,ready.0) == installed_fd(image.3,fd));
            if !state.closed_stdio@[fd as int] {
                assert(entry.0.contains_key(fd));
                assert(runtime.contains_key(fd));
            }
        }
    }

    fn run_packaged<K:KernelExec + ReadLink + diag::Linux + Formatter>(
        mut kernel:K, caller:CallerState, Ghost(record):Ghost<native_invocation::CaptureRecord>,
        argc:usize, argv_address:usize,
        envp:usize,
        Ghost(name):Ghost<int>, Ghost(parent):Ghost<int>,
    ) -> (outcome:(K,RunOutcome,Ghost<Observations<K>>))
        requires entry_ready(kernel,argc,argv_address,envp,name,parent),
        ensures packaged_result(kernel,outcome.0,outcome.1,outcome.2@,argc,argv_address,name),
            outcome.2@.caller == caller, outcome.2@.capture == (kernel,record),
    {
        let ghost initial = kernel;
        let ghost entry = kernel.image();
        assert(libc::SIG_ERR != libc::SIG_DFL && libc::SIG_ERR != libc::SIG_IGN) by (bit_vector);
        let initialization = rust_startup::initialize(&mut kernel,argc as isize,argv_address,0);
        let ghost mut seen = Observations { caller,capture:(initial,record),runtime:kernel,
            lookup:Seq::empty(),overlay:None,before:kernel };
        if let Err(reason) = initialization {
            return (kernel,RunOutcome::RuntimeFailed(reason),Ghost(seen));
        }
        proof {
            assert(initialization is Ok);
        }
        let saved = kernel.saved_cells();
        let original = raw::copy(saved,kernel.memory());
        let ghost words = original@;
        let (first,arguments) = command_words::capture(original.into_iter());
        let mut lookup = begin_lookup(kernel);
        let result = startup_path::adjacent(&mut lookup,first,Ghost(name),Ghost(parent));
        proof { seen.lookup = lookup.log(); }
        let mut kernel = lookup.kernel;
        proof { seen.before = kernel; }
        let (basename,vendor,argv0) = match result {
            Ok(parts) => parts,
            Err(error) => {
                let (code,receipt) = diagnostic_exit::startup_failure(&mut kernel,Some(error));
                return (kernel,RunOutcome::StartupFailed(code,error,receipt),Ghost(seen));
            },
        };
        proof {
            assert(words.len() == argc) by {
                if words.len() < argc { assert(raw::slot(&K::entry_memory(kernel.frame()),argv_address,words.len() as int) != 0); }
            }
            assert forall|i:int| 0 <= i < arguments.len() implies nul_free((#[trigger] arguments@[i])@) by {
                assert(0 <= i + 1 < argc);
                assert(words[i+1] == arguments@[i]);
                raw::no_nul(&K::entry_memory(kernel.frame()),argv_address,byte_words(words),i+1);
            }
            if argc > 0 {
                assert(first == Some(words[0]));
                raw::no_nul(&K::entry_memory(kernel.frame()),argv_address,byte_words(words),0);
                assert(first matches Some(word) && nul_free(word@));
            }
        }
        let plan = StandalonePlan { vendor,argv0,arguments,caller };
        let ghost target = K::installed_path(kernel.frame());
        proof {
            let expected = if argc == 0 { seq![target.skip(name)] }
                else { byte_words(words) };
            assert(plan_words(plan) =~= expected) by {
                assert forall|i:int| 0 <= i < expected.len() implies #[trigger] plan_words(plan)[i] == expected[i] by {
                    if argc > 0 && i > 0 { assert(plan.arguments@[i-1] == words[i]); }
                }
            }
        }
        let ghost runtime = kernel.image();
        let environment = Ghost(original_environment::<K>(kernel.frame()).1);
        let (mut kernel,reply,attempts) = native_overlay(kernel,&plan,envp,environment);
        proof {
            seen.overlay = Some(attempts@);
            seen.before = kernel;
            assert(attempted(initial,seen,argc,argv_address,name,match reply { Err(e) => Some(e), Ok(_) => None }));
            if let Some(image) = kernel.installed() {
                assert(installed_plan(plan,environment@,runtime,initial.frame().0,image));
                assert(runtime.1 == libc::SIG_IGN && startup_stdio(entry.0,runtime.0));
                assert(image.0 == vendor_at(K::installed_path(initial.frame()),name));
                assert(byte_words(image.2) == original_environment::<K>(initial.frame()).1);
                assert(transferred(initial,image,argc,argv_address,name,(caller,runtime)));
            }
        }
        let result = match reply {
            Ok(()) => RunOutcome::Transferred,
            Err(error) => {
                let (code,receipt) = diagnostic_exit::exec_failure(&mut kernel,&basename,&plan.vendor,error);
                RunOutcome::ExecFailed(code,error,receipt)
            },
        };
        (kernel,result,Ghost(seen))
    }

    spec fn saves(event:Event, address:usize) -> bool {
        event matches Event::Constructor(_, target) && target == address
    }

    spec fn did_capture(log:Seq<Event>, save:usize) -> bool {
        exists|i:int| 0 <= i < log.len() && saves(#[trigger] log[i],save)
    }

    // The generic CRT admits repeated targets. The linked slot is unique.
    spec fn repeated(log:Seq<Event>,save:usize) -> bool {
        exists|i:int,j:int| 0 <= i < j < log.len() &&
            saves(#[trigger] log[i],save) && saves(#[trigger] log[j],save)
    }

    proof fn appended_capture(log:Seq<Event>, event:Event, save:usize)
        ensures did_capture(log.push(event),save) == (did_capture(log,save) || saves(event,save)),
            repeated(log,save) || did_capture(log,save) && saves(event,save) ==> repeated(log.push(event),save),
    {
        let all = log.push(event);
        if repeated(log,save) {
            let (i,j) = choose|i:int,j:int| 0 <= i < j < log.len() &&
                saves(#[trigger] log[i],save) && saves(#[trigger] log[j],save);
            assert(all[i] == log[i] && all[j] == log[j]);
        }
        if did_capture(all,save) {
            let i = choose|i:int| 0 <= i < all.len() && saves(#[trigger] all[i],save);
            if i < log.len() { assert(all[i] == log[i]); }
            else { assert(all[i] == event); }
        }
        if did_capture(log,save) {
            let i = choose|i:int| 0 <= i < log.len() && saves(#[trigger] log[i],save);
            assert(all[i] == log[i]);
        }
        if saves(event,save) { assert(all[log.len() as int] == event); }
    }

    spec fn installed_environ(events: Seq<Event>) -> Option<usize> {
        if events.len() == 0 { None } else {
            match events[0] { Event::LibcInit(envp,_) => Some(envp), _ => None }
        }
    }

    struct Boot<'a,K:PackagedProcess> {
        loader:Loader<'a>,
        arch:static_exit::Arch,
        setup:Ghost<Option<Setup<K>>>,
        kernel:Option<K>,
        initial:Ghost<K>,
        functions:&'a [usize],
        save:usize,
        caller:Option<(CallerState,Ghost<native_invocation::CaptureRecord>)>,
        arguments:Option<(u32,usize,usize)>,
        environ:Option<usize>,
        events:Ghost<Seq<Event>>,
    }

    impl<'a,K:PackagedProcess> Boot<'a,K> {
        fn note(&mut self, Ghost(event):Ghost<Event>)
            requires old(self).environ == installed_environ(old(self).events@.push(event)),
                old(self).caller is Some <==> (did_capture(old(self).events@,old(self).save) || saves(event,old(self).save)),
            ensures final(self).events@ == old(self).events@.push(event),
                repeated(old(self).events@,old(self).save) ||
                    did_capture(old(self).events@,old(self).save) && saves(event,old(self).save) ==>
                    repeated(final(self).events@,final(self).save),
                final(self).setup == old(self).setup, final(self).loader == old(self).loader, final(self).arch == old(self).arch,
                final(self).caller is Some <==> did_capture(final(self).events@,final(self).save),
                final(self).caller == old(self).caller, final(self).save == old(self).save,
                final(self).kernel == old(self).kernel, final(self).initial == old(self).initial,
                final(self).functions == old(self).functions, final(self).arguments == old(self).arguments,
                final(self).environ == old(self).environ,
        {
            proof { appended_capture(self.events@,event,self.save); }
            self.events = Ghost(self.events@.push(event));
        }
    }

    impl<'a,K:PackagedProcess> crt::Runtime for Boot<'a,K> {
        type Frame = (K,usize,Loader<'a>,static_exit::Arch);
        closed spec fn frame(&self) -> Self::Frame { (self.initial@,self.save,self.loader,self.arch) }
        closed spec fn accepts(&self, envp:usize, aux:Aux) -> bool {
            envp == original_environment::<K>(self.initial@.frame()).0 &&
            self.loader.valid(&K::entry_memory(self.initial@.frame()),envp,aux,self.initial@.auxiliary())
        }
        closed spec fn trapped(&self) -> bool {
            &&& self.arch == static_exit::Arch::X86_64
            &&& self.setup@ matches Some(s) && s.tid_reply is None && self.kernel == Some(s.kernel) &&
                s.from(self.initial@,self.loader,original_environment::<K>(self.initial@.frame()).0,false)
        }
        closed spec fn log(&self) -> Seq<Event> { self.events@ }
        closed spec fn image(&self) -> Seq<usize> { self.functions@ }
        closed spec fn ready(&self) -> bool {
            let initial = self.initial@;
            &&& if self.events@.len() == 0 { self.kernel == Some(initial) } else {
                self.setup@ matches Some(s) && s.tid_reply is Some &&
                    (self.caller is None ==> self.kernel == Some(s.kernel)) &&
                    s.from(initial,self.loader,original_environment::<K>(initial.frame()).0,self.arch is Aarch64)
            }
            &&& self.environ == installed_environ(self.events@)
            &&& self.kernel matches Some(kernel) && kernel.image() == initial.image()
                && kernel.frame() == initial.frame() && kernel.installed() == initial.installed()
                && native_invocation::same_activity(&kernel,&initial) && kernel.pipe_calls() == initial.pipe_calls()
                && !(kernel.errno_state() is Pending)
            &&& self.caller is Some <==> did_capture(self.events@,self.save)
            &&& self.caller matches Some((state,record)) ==> {
                &&& !repeated(self.events@,self.save) ==> native_invocation::recorded(
                    &self.setup@->Some_0.kernel,&self.kernel->Some_0,record@,state)
            }
            &&& self.arguments == if self.events@.len() == 0 { None } else {
                match self.events@.last() {
                    Event::RustMain(count,argv,envp) => Some((count,argv,envp)),
                    _ => None,
                }
            }
        }

        fn libc_init(&mut self, envp:usize, argv:usize, aux:Aux) -> bool {
            let setup = libc_setup::setup::<K,K::EntryMemory>(self.kernel.take().unwrap(),self.loader,envp,
                matches!(self.arch,static_exit::Arch::Aarch64),
                Ghost(K::entry_memory(self.initial@.frame())),Ghost(aux));
            proof { self.initial@.thread_view(); setup.kernel.thread_view(); }
            let ok = setup.tid_reply.is_some();
            self.setup = Ghost(Some(setup));
            self.environ = Some(setup.environ);
            self.kernel = Some(setup.kernel);
            self.arguments = None;
            self.note(Ghost(Event::LibcInit(envp,argv)));
            ok
        }

        fn secure_stdio(&mut self) {
            self.arguments = None;
            self.note(Ghost(Event::SecureStdio));
        }

        fn legacy_init(&mut self) {
            self.arguments = None;
            self.note(Ghost(Event::LegacyInit));
        }

        fn constructor(&mut self, address:usize, first:usize) {
            let slot = (address - first) / WORD;
            let target = self.functions[slot];
            if target == self.save {
                let (kernel,state,record) = native_invocation::startup(self.kernel.take().unwrap());
                self.kernel = Some(kernel);
                self.caller = Some((state,record));
            }
            self.arguments = None;
            self.note(Ghost(Event::Constructor(address,target)));
        }

        fn rust_main(&mut self, argc:u32, argv:usize, envp:usize) {
            self.arguments = Some((argc,argv,envp));
            self.note(Ghost(Event::RustMain(argc,argv,envp)));
        }
    }

    trait PackagedProcess: KernelExec + ReadLink + diag::Linux + Formatter + static_exit::Linux
        + ThreadSetup<Projection=StartupView<Self::Auxiliary>> {
        proof fn thread_view(&self)
            ensures self.observed() == startup_view(self,self.self_links());
    }

    type Termination = Result<static_exit::Terminated,(static_exit::Phase,static_exit::Stop)>;

    spec fn finish_after<K:PackagedProcess>(initial:K,arch:static_exit::Arch, app:(K,RunOutcome), final_state:K,
        terminal:Option<Termination>, pid:i32) -> bool
    {
        let code = match app.1 {
            RunOutcome::StartupFailed(code,_,_) => Some(code),
            RunOutcome::ExecFailed(code,_,_) => Some(code as u8),
            _ => None,
        };
        &&& static_exit::application(&final_state) == static_exit::application(&app.0)
        &&& match code {
            Some(byte) => terminal matches Some(observation) &&
                static_exit::observed(pid,initial.shutdown(),final_state.shutdown(),arch,byte,observation),
            None => terminal is None && final_state == app.0,
        }
    }

    spec fn stack_count<K:PackagedProcess>(kernel:K, sp:usize) -> usize {
        K::entry_memory(kernel.frame()).slots()[sp]
    }

    spec fn stack_entry<K:PackagedProcess>(kernel:K, sp:usize, loader:Loader, aux:Aux, name:int, parent:int) -> bool
    {
        let count = stack_count(kernel,sp);
        &&& kernel.task_tid() == kernel.frame().0.0
        &&& loader.valid(&K::entry_memory(kernel.frame()),original_environment::<K>(kernel.frame()).0,aux,kernel.auxiliary())
        &&& crt::ordinary_entry(aux) && K::stack_pointer(kernel.frame()) == sp
        &&& count <= i32::MAX && sp + (count as int + 2) * WORD <= usize::MAX
        &&& K::entry_memory(kernel.frame()).slots().contains_key(sp)
        &&& K::entry_memory(kernel.frame()).slots().contains_key((sp + (count as int + 1) * WORD) as usize)
        &&& raw::slot(&K::entry_memory(kernel.frame()),(sp+WORD) as usize,count as int) == 0
        &&& entry_ready(kernel,count as usize,(sp + WORD) as usize,
            (sp + (count as int + 2) * WORD) as usize,name,parent)
    }

    // The linked-image gate selects fixed CRT on aarch64 and the relocated
    // static PIE handoff on x86_64. At that handoff both use the same ABI.
    spec fn architecture(arch:static_exit::Arch) -> Abi {
        match arch { static_exit::Arch::Aarch64 => Abi::Arm, static_exit::Arch::X86_64 => Abi::X86 }
    }

    // Keep the platform proof parametric. Exactly one CRT and exit ABI
    // matches the musl target of the compiled wrapper.
    spec fn linked_arch() -> static_exit::Arch {
        match native_task::HOST { Abi::Arm => static_exit::Arch::Aarch64, Abi::X86 => static_exit::Arch::X86_64 }
    }

    type Entry<K> = (Ghost<Setup<K>>,Option<(K,RunOutcome,Ghost<(K,Observations<K>)>,Option<Termination>)>);

    spec fn loaded<K:PackagedProcess>(initial:K, arch:static_exit::Arch, sp:usize, loader:Loader,
        name:int, entry:Entry<K>) -> bool {
        let setup = entry.0@;
        &&& setup.from(initial,loader,original_environment::<K>(initial.frame()).0,arch is Aarch64)
        &&& native_invocation::exec_frame(&setup.kernel)==native_invocation::exec_frame(&initial)
        &&& setup.kernel.pipe_calls()==initial.pipe_calls()
        &&& match entry.1 {
            None => arch is X86_64 && setup.tid_reply is None,
            Some(outcome) => setup.tid_reply is Some &&
                native_invocation::recorded(&setup.kernel,&outcome.2@.1.capture.0,
                    outcome.2@.1.capture.1,outcome.2@.1.caller) &&
                packaged_result(initial,outcome.2@.0,outcome.1,outcome.2@.1,stack_count(initial,sp),(sp + WORD) as usize,name) &&
                finish_after(initial,arch,(outcome.2@.0,outcome.1),outcome.0,outcome.3,initial.frame().0.0) &&
                (outcome.2@.0.installed() matches Some(image) ==> streams(initial.image(),outcome.2@.1.capture.1,image)),
        }
    }

    // These observations do not assume a completed lookup or an execve.
    // EBADF already satisfies a request to keep that slot out of the image.
    spec fn ordinary<K:PackagedProcess>(initial:K,seen:Observations<K>) -> bool {
        let checks = seen.runtime.last_check();
        let calls = seen.before.pipe_calls();
        let reads = seen.before.self_links();
        let marks = seen.before.marks();
        &&& !(checks matches Some(rust_startup::Check::Poll(Err(_))))
        &&& !(checks matches Some(rust_startup::Check::Open(Err(_))))
        &&& !(checks matches Some(rust_startup::Check::Stack(false)))
        &&& forall|i:int| initial.pipe_calls().len() <= i < calls.len() ==> (#[trigger] calls[i]).1 != libc::SIG_ERR
        &&& forall|i:int| initial.self_links().len() <= i < reads.len() ==> (#[trigger] reads[i]).2 is Ok
        &&& forall|i:int| seen.runtime.marks().len() <= i < marks.len() ==> native_invocation::accepted((#[trigger] marks[i]).1)
    }

    // A descriptor failure supplies a signed Linux reply. SIG_ERR instead
    // takes its errno from the read at this cut, before any diagnostic guard.
    spec fn setup_errno<K:Linux>(start:&K,cut:&K) -> Option<i32> {
        let marks = cut.marks().skip(start.marks().len() as int);
        if let Some((_,error)) = native_invocation::rejected(marks) { Some(error) }
        else { match native_invocation::pipe_reply(start.pipe_calls(),cut) {
            Some(Err(e)) => Some(e), _ => None,
        } }
    }

    // Read the disposition from the new Linux request, independently of
    // the application tag. A prior executable attempt cannot satisfy it.
    spec fn caller_result<K:PackagedProcess>(initial:K,sp:usize,name:int,entry:Entry<K>) -> bool {
        &&& entry.1 is None ==> {
            let events = entry.0@.kernel.effects();
            &&& initial.effects().len() < events.len()
            &&& events.last() matches libc_setup::ThreadEffect::SetFs(_,raw) && raw < 0
        }
        &&& entry.1 matches Some((after,report,snapshot,terminal)) ==> {
            let seen = snapshot@.1;
            let calls = after.native_calls();
            let request = calls.last();
            let failure = setup_errno(&seen.runtime,&seen.before);
            let links = after.self_links();
            let status = |code:int| static_exit::uninterrupted(initial.shutdown().len(),after.shutdown())
                ==> (terminal matches Some(Ok(t)) && t.pid == initial.frame().0.0 && t.wait_word == code * 256);
            &&& ordinary(initial,seen) ==> calls.len() == initial.native_calls().len() + 1
            &&& if calls == initial.native_calls() {
                if links == initial.self_links() { report is RuntimeFailed && terminal is None }
                else { match links.last().2 {
                    Err(error) => status(1) && (report matches RunOutcome::StartupFailed(1,e,_) && e == error),
                    Ok(_) => status(127) && (report matches RunOutcome::ExecFailed(127,e,_)
                        && failure == Some(e) && seen.before.errno_state() == Errno::Read(e)),
                } }
            } else {
                &&& failure is None
                &&& initial.self_links().len() < links.len() && links.last().2 is Ok
                &&& calls == initial.native_calls().push(request)
                &&& request.origin is Command && request.path == vendor_at(K::installed_path(initial.frame()),name)
                &&& entry_words(initial,stack_count(initial,sp),(sp+WORD) as usize,name,request.args)
                &&& request.context.process == initial.frame().0
                &&& request.context.ready == restore_after((seen.runtime.image().0,libc::SIG_DFL),seen.caller)
                &&& request.image_agrees()
                &&& (request.context.envp,request.context.environment) == original_environment::<K>(initial.frame())
                &&& match request.result {
                    Ok(image) => report is Transferred && terminal is None && after.shutdown() == initial.shutdown()
                        && after.installed() == Some(image) && streams(initial.image(),seen.capture.1,image),
                    Err(error) => status(127) && (report matches RunOutcome::ExecFailed(127,e,_) && e == error),
                }
            }
        }
    }

    proof fn explain_entry<K:PackagedProcess>(initial:K,arch:static_exit::Arch,sp:usize,loader:Loader,
        name:int,entry:Entry<K>)
        requires loaded(initial,arch,sp,loader,name,entry),
        ensures caller_result(initial,sp,name,entry),
    {
        entry.0@.preserved(initial,loader,original_environment::<K>(initial.frame()).0,arch is Aarch64);
        if let Some((_,_,snapshot,_)) = entry.1 {
            let seen = snapshot@.1;
            let log = seen.before.marks().skip(seen.runtime.marks().len() as int);
            if let Some(trace) = seen.overlay {
                if trace.attempts.last() is Transfer {
                    if trace.attempts.len() > 2 { assert(trace.attempts.drop_last()[1] == trace.attempts[1]); }
                    assert(libc::SIG_ERR != libc::SIG_IGN && libc::SIG_ERR != libc::SIG_DFL) by (bit_vector);
                    assert(setup_errno(&seen.runtime,&seen.before) is None);
                } else {
                    assert(setup_errno(&seen.runtime,&seen.before) == Some(seen.before.errno_state()->Read_0));
                }
            }
            if ordinary(initial,seen) {
                if log.len() > 0 {
                    assert(log.last() == seen.before.marks().last());
                    assert(native_invocation::accepted(log.last().1));
                }
                assert(setup_errno(&seen.runtime,&seen.before) is None);
            }
        }
    }

    fn run_loaded<K:PackagedProcess>(
        kernel:K, arch:static_exit::Arch, sp:usize,
        loader:Loader, aux:Aux, functions:&[usize], first:usize, end:usize, save:usize,
        Ghost(slot):Ghost<int>, Ghost(name):Ghost<int>, Ghost(parent):Ghost<int>,
    ) -> (outcome:Entry<K>)
        requires
            stack_entry(kernel,sp,loader,aux,name,parent), crt::table(first,end,functions@.len()),
            K::architecture(kernel.frame()) == architecture(arch),
            0 <= slot < functions@.len(), functions@[slot] == save,
            forall|i:int| 0 <= i < functions@.len() && i != slot ==> #[trigger] functions@[i] != save,
        ensures loaded(kernel,arch,sp,loader,name,outcome), caller_result(kernel,sp,name,outcome),
            (K::fcntl_target() == native_task::linked(true)) <==> arch == linked_arch(),
    {
        proof { kernel.linked_abi(); }
        let ghost initial = kernel;
        let count = kernel.memory().pointer_at(sp) as u32;
        let mut boot = Boot { loader,arch,setup:Ghost(None), kernel:Some(kernel), initial:Ghost(initial), functions, save,
            caller:None, arguments:None, environ:None, events:Ghost(Seq::empty()) };
        let started = match arch {
            static_exit::Arch::Aarch64 => crt::static_start(&mut boot,sp,count,aux,first,end),
            static_exit::Arch::X86_64 => crt::pie_start(&mut boot,sp,count,aux,first,end),
        };
        let setup = Ghost(boot.setup@->Some_0);
        proof {
            if started {
                let envp = (sp + (count as int + 2) * WORD) as usize;
                crt::saved_invocation_order(boot.events@,functions@,first,aux,count,(sp + WORD) as usize,envp,save,slot);
                assert(saves(boot.events@[2 + slot],save));
                assert(did_capture(boot.events@,save));
                assert(!repeated(boot.events@,save));
            }
            setup@.preserved(initial,loader,original_environment::<K>(initial.frame()).0,arch is Aarch64);
            initial.thread_view();
            setup@.kernel.thread_view();
        }
        if !started { return (setup,None); }
        let (argc,address,main_envp) = boot.arguments.unwrap();
        let envp = boot.environ.unwrap();
        proof { assert(main_envp == envp); }
        let (caller,record) = boot.caller.unwrap();
        let (mut kernel,app,seen) = run_packaged(boot.kernel.unwrap(),caller,record,argc as usize,address,envp,
            Ghost(name),Ghost(parent));
        proof {
            if let Some(image)=kernel.installed() {
                captured_transfer(initial,setup@.kernel,seen@,image,argc as usize,address,name);
            }
        }
        let snapshot = Ghost((kernel,seen@));
        let terminal = match &app {
            RunOutcome::StartupFailed(code,_,_) => Some(static_exit::finish(&mut kernel,arch,*code)),
            RunOutcome::ExecFailed(code,_,_) => Some(static_exit::finish(&mut kernel,arch,*code as u8)),
            _ => None,
        };
        let out = (setup,Some((kernel,app,snapshot,terminal)));
        proof { explain_entry(initial,arch,sp,loader,name,out); }
        out
    }

    fn run_relocated<K:PackagedProcess>(
        kernel:K, sp:usize,
        loader:Loader, aux:Aux, pie:&crt::Pie, Ghost(slot):Ghost<int>, Ghost(name):Ghost<int>, Ghost(parent):Ghost<int>,
    ) -> (outcome:Entry<K>)
        requires stack_entry(kernel,sp,loader,aux,name,parent), pie.linked(slot),
            K::architecture(kernel.frame()) == Abi::X86,
        ensures loaded(kernel,static_exit::Arch::X86_64,sp,loader,name,outcome), caller_result(kernel,sp,name,outcome),
            (K::fcntl_target() == native_task::linked(true)) <==> static_exit::Arch::X86_64 == linked_arch(),
    {
        let (functions,first,end,save) = crt::relocated_initializers(pie,Ghost(slot));
        run_loaded(kernel,static_exit::Arch::X86_64,sp,loader,aux,&functions,first,end,save,
            Ghost(slot),Ghost(name),Ghost(parent))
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
