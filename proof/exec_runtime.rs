//! Refine the pinned Rust exec tail for the packaged pass-through command.

use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use vstd::prelude::*;

use crate::caller::{self, CallerState};
use crate::command_runtime::{self, CommandLine, caller_hooks, nul_free};
use crate::command_words::{self, LaunchSource, LauncherArgs};
use crate::diagnostic::Line;
use crate::diagnostic_exit::{self, WriteResult};
use crate::entry;
use crate::execvp;
use crate::inheritance::{DescriptorTable, after_exec, after_flags};
use crate::library_entry::{self, Error as StartupError};
use crate::musl_startup::{WORD, runtime_ready, startup_stdio};
use crate::arguments::{self, sampled_words};
use crate::native_arguments::{self as raw, Memory, Saved, byte_words};
use crate::native_commit::{self, Abi};
use crate::native_diagnostic::{self as diag, Formatter};
use crate::native_fcntl::Target;
use crate::native_invocation::{
    self, Controls, Errno, Image, Linux, PipeCalls, ProcessContext, controls, libc,
};
use crate::native_task;
use crate::path_coordinates::{name_bytes, rooted};
use crate::public_exec::CommandTool;
use crate::startup_path::{self, Lookup, vendor_at};
use crate::static_exit;
use crate::std_path::path_bytes;

#[verus_spec(copy => ensures copy@ == bytes@,)]
pub(super) fn copy_word(bytes: &[u8]) -> Vec<u8> {
    let mut copy = Vec::new();
    copy.extend_from_slice(bytes);
    copy
}

verus! {
    pub(super) enum Attempt<E> {
        DefaultPipe(Result<(), E>),
        Hook(CallerState, Result<(), E>),
        Transfer(Seq<u8>, execvp::Words, Seq<Seq<u8>>, Result<(), E>),
    }

    // Transfer is reachable exactly after a successful reset and every hook.
    pub(super) open spec fn exec_prefix<E>(
        log: Seq<Attempt<E>>, hooks: Seq<CallerState>, program: Seq<u8>, argv: execvp::Words,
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

verus! {
    trait KernelExec: Linux + Sized {
        type EntryMemory: Memory;
        spec fn entry_memory(frame:(ProcessContext,Self::Auxiliary)) -> Self::EntryMemory;
        spec fn architecture(frame:(ProcessContext,Self::Auxiliary)) -> Abi;
        fn memory(&self) -> (memory: &Self::EntryMemory)
            ensures *memory == Self::entry_memory(self.frame());
        spec fn stack_pointer(frame:(ProcessContext,Self::Auxiliary)) -> usize;

        proof fn linked_abi(&self)
            ensures Self::fcntl_target() == Target::Musl(Self::architecture(self.frame()));

        // Ordinary startup reaches the wrapper with the same entry storage.
        // The platform contract describes the runtime effects after capture.
        fn complete_startup(&mut self, argc:isize, argv:usize)
            requires !(old(self).errno_state() is Pending),
                old(self).image().1 == libc::SIG_DFL || old(self).image().1 == libc::SIG_IGN,
                forall|fd:u32| fd < 3 && #[trigger] old(self).image().0.contains_key(fd) ==>
                    !old(self).image().0[fd].close_on_exec,
            ensures runtime_ready(old(self),final(self),argc,argv),
                raw::original(Saved { argc, argv },&Self::entry_memory(old(self).frame()),sampled_words());

        // The command owns the C argument storage passed to this literal-path
        // attempt. A returning execve gives a negative errno. None is a
        // terminal transfer receipt, since Linux has no successful return.
        fn raw_execve(&mut self, number:u32, line:&CommandLine, envp:usize) -> (r: Option<i64>)
            requires old(self).installed() is None, !(old(self).errno_state() is Pending),
                number == execve_number(Self::architecture(old(self).frame())),
                envp != 0, envp % WORD == 0, line.live(), line.program().contains(b'/'),
                old(self).image().1 == libc::SIG_DFL || old(self).image().1 == libc::SIG_IGN,
            ensures final(self).image() == old(self).image(), final(self).frame() == old(self).frame(),
                final(self).errno_state() == Errno::Clear, final(self).self_links() == old(self).self_links(), final(self).shutdown()==old(self).shutdown(),
                controls(final(self)) == controls(old(self)),
                final(self).native_calls() == old(self).native_calls().push(transfer(final(self),line.program(),line.argv(),envp,
                    raw::environment(&Self::entry_memory(old(self).frame()),envp),
                    match r { None => Ok(()), Some(raw) => Err((-(raw as int)) as i32) })),
                match r {
                    Some(raw) => -4095 <= raw < 0 && final(self).installed() is None,
                    None => replaced(&Self::entry_memory(old(self).frame()),old(self).image(),
                        old(self).frame().0,final(self).installed(),line.program(),line.argv(),envp),
                };

        fn write_exec_error(&mut self, error:i32)
            requires old(self).errno_state() == Errno::Clear,
            ensures final(self).errno_state() == Errno::Pending(error), final(self).self_links() == old(self).self_links(), final(self).shutdown()==old(self).shutdown(),
                controls(final(self)) == controls(old(self)),
                final(self).native_calls() == old(self).native_calls(),
                final(self).frame() == old(self).frame(), final(self).image() == old(self).image(),
                final(self).installed() == old(self).installed();
    }

    spec fn transfer<K:Linux>(kernel:&K,path:Seq<u8>,words:execvp::Words,envp:usize,env:Seq<Seq<u8>>,r:Result<(),i32>)
        -> execvp::Call {
        execvp::Call {
            origin:execvp::Origin::Command, path, args:words,
            context:execvp::Context { process:kernel.frame().0, ready:kernel.image(), envp,
                environment:env },
            result:match r { Err(e) => Err(e), Ok(()) => Ok(kernel.installed()->Some_0) },
        }
    }

    spec fn replaced<M:Memory>(memory:&M, before:Image, process:ProcessContext,
        installed:Option<native_invocation::InstalledImage>, path:Seq<u8>, argv:execvp::Words, envp:usize) -> bool
    {
        installed matches Some(image)
            && image.0 == path && byte_words(image.1) == argv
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
            Abi::Arm => 221,
            Abi::X86 => 59,
        }
    }

    fn native_execve<K:KernelExec>(kernel:&mut K, line:&CommandLine, envp:usize) -> (r:Result<(),i32>)
        requires old(kernel).installed() is None, !(old(kernel).errno_state() is Pending),
            envp != 0, envp % WORD == 0, line.live(), line.program().contains(b'/'),
            old(kernel).image().1 == libc::SIG_DFL || old(kernel).image().1 == libc::SIG_IGN,
        ensures final(kernel).image() == old(kernel).image(), final(kernel).frame() == old(kernel).frame(),
            final(kernel).self_links() == old(kernel).self_links(), final(kernel).shutdown()==old(kernel).shutdown(), controls(final(kernel)) == controls(old(kernel)),
            final(kernel).native_calls() == old(kernel).native_calls().push(transfer(final(kernel),line.program(),line.argv(),envp,
                raw::environment(&K::entry_memory(old(kernel).frame()),envp),r)),
            !(final(kernel).errno_state() is Pending),
            match r {
                Err(e) => final(kernel).installed() is None && final(kernel).errno_state() == Errno::Read(e),
                Ok(()) => replaced(&K::entry_memory(old(kernel).frame()),old(kernel).image(),
                    old(kernel).frame().0,final(kernel).installed(),line.program(),line.argv(),envp),
            },
    {
        proof { kernel.linked_abi(); }
        let abi = kernel.fcntl_target_word().architecture();
        let number = number(abi);
        let raw = kernel.raw_execve(number, line, envp);
        match raw {
            None => Ok(()),
            Some(raw) => {
                let (failed,error) = native_commit::musl_return(raw);
                assert(failed == -1);
                kernel.write_exec_error(error);
                Err(native_invocation::last_error(kernel))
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
                && (image.0,byte_words(image.1)) == (p,a) && byte_words(image.2) == e && install_effects(image,before,process),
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

    impl<K:KernelExec> NativeExec<K> {
        spec fn context(&self) -> (CallerState,Image,native_invocation::ExecFrame<K::Auxiliary>,Controls) {
            (self.state,self.initial@,self.frame@,self.prior@)
        }

        spec fn exec_environment(&self) -> (usize,Seq<Seq<u8>>) {
            original_environment::<K>(self.frame@.0)
        }

        spec fn ready(&self) -> bool {
            &&& self.exec_environment().0 != 0 && self.exec_environment().0 % WORD == 0
            &&& self.kernel matches Some(kernel) && !(kernel.errno_state() is Pending)
                && kernel.image().1 != libc::SIG_ERR
                && kernel.frame() == self.frame@.0 && kernel.self_links() == self.frame@.2 && kernel.shutdown()==self.frame@.3
                && attempted_transfer(self.frame@.1,&kernel,self.trace@)
                && setup_calls(K::fcntl_target(),self.trace@,self.state,self.initial@,kernel.image(),self.prior@,controls(&kernel))
                && frame(self.trace@,self.state,self.initial@,kernel.image())
                && reported_errno(self.trace@,kernel.errno_state())
        }

        fn reset_pipe(&mut self) -> (r:Result<(),i32>)
            requires old(self).ready(), old(self).trace@.len() == 0,
            ensures final(self).ready(), final(self).context() == old(self).context(),
                final(self).trace@ == seq![Attempt::DefaultPipe(r)],
        {
            let mut kernel = self.kernel.take().unwrap();
            let r = native_invocation::default_pipe(&mut kernel);
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::DefaultPipe(r)));
            proof {
                assert(self.trace@[0]==Attempt::DefaultPipe(r));
                assert(self.trace@ =~= seq![Attempt::DefaultPipe(r)]);
                assert(self.kernel.unwrap().pipe_calls() == self.prior@.0.push((libc::SIG_DFL,
                    if r is Ok {self.initial@.1} else {libc::SIG_ERR})));
                assert(setup_calls(K::fcntl_target(),self.trace@,self.state,self.initial@,self.kernel.unwrap().image(),self.prior@,controls(&self.kernel.unwrap())));
                assert(self.ready());
            }
            r
        }

        fn restore_caller(&mut self) -> (r:Result<(),i32>)
            requires old(self).ready(), old(self).trace@ == seq![Attempt::DefaultPipe(Ok(()))],
            ensures final(self).ready(), final(self).context() == old(self).context(),
                final(self).trace@ == old(self).trace@.push(Attempt::Hook(old(self).state,r)),
        {
            proof { assert(self.trace@.last() == self.trace@[0]); }
            let (kernel,r) = native_invocation::call_restore(self.kernel.take().unwrap(), self.state);
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::Hook(self.state,r)));
            r
        }

        fn transfer(&mut self, line: &CommandLine, address:usize, environment: Ghost<Seq<Seq<u8>>>) -> (r:Result<(),i32>)
            requires old(self).ready(), old(self).trace@.len() == caller_hooks(old(self).state).len() + 1,
                successful_hooks(old(self).trace@,caller_hooks(old(self).state)), old(self).exec_environment() == (address,environment@),
                line.live(), line.program().contains(b'/'),
            ensures final(self).ready(), final(self).context() == old(self).context(),
                final(self).trace@ == old(self).trace@.push(Attempt::Transfer(line.program(),line.argv(),environment@,r)),
        {
            proof {
                let log = self.trace@;
                if !caller::restore_needed(self.state) {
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
            let r = native_execve(&mut kernel,line,address);
            proof {
                if let Some(image) = kernel.installed() {
                    raw::observes_environment(&K::entry_memory(self.frame@.0),address,byte_words(image.2));
                }
            }
            self.kernel = Some(kernel);
            self.trace = Ghost(self.trace@.push(Attempt::Transfer(line.program(),line.argv(),environment@,r)));
            r
        }

        fn overlay(&mut self, line:&CommandLine, address:usize, environment:Ghost<Seq<Seq<u8>>>) -> (r:Result<(),i32>)
            requires old(self).ready(), old(self).trace@.len() == 0,
                old(self).exec_environment() == (address,environment@), line.live(), line.program().contains(b'/'),
            ensures final(self).ready(), final(self).context() == old(self).context(),
                exec_prefix(final(self).trace@,caller_hooks(old(self).state),line.program(),line.argv(),environment@,r),
        {
            self.reset_pipe()?;
            if caller::needs_restore(self.state) {
                let restored = self.restore_caller();
                proof {
                    assert(self.trace@.drop_last() =~= seq![Attempt::DefaultPipe(Ok(()))]);
                    assert(successful_hooks(self.trace@.drop_last(),caller_hooks(self.state)));
                }
                restored?;
            }
            proof { assert(successful_hooks(self.trace@,caller_hooks(self.state))); }
            let ghost prior = self.trace@;
            let reply = self.transfer(line,address,environment);
            proof { assert(self.trace@.drop_last() =~= prior); }
            reply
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

    spec fn plan_words(plan:CommandTool) -> Seq<Seq<u8>> {
        seq![plan.argv0_bytes()] + plan.args@.map_values(|w:Vec<u8>| w@)
    }

    spec fn installed_plan(
        plan: CommandTool, caller:CallerState, environment: Seq<Seq<u8>>, runtime: Image, context: ProcessContext,
        installed: native_invocation::InstalledImage,
    ) -> bool {
        &&& installed.0 == plan.vendor_bytes()
        &&& byte_words(installed.1) == plan_words(plan)
        &&& byte_words(installed.2) == environment
        &&& install_effects(installed,restore_after((runtime.0,libc::SIG_DFL),caller),context)
    }

    struct OverlayTrace {
        caller:CallerState,
        attempts: Seq<Attempt<i32>>,
        words: execvp::Words,
    }

    // The packaged invocation consumes the resolved plan. Linux supplies a
    // new image only after the actual restoration and direct replacement.
    fn native_overlay<K:KernelExec>(
        kernel:K, plan:&CommandTool, caller:CallerState, envp:usize, environment:Ghost<Seq<Seq<u8>>>,
    ) -> (outcome:(K,Result<(),i32>,Ghost<OverlayTrace>,command_runtime::Command))
        requires
            kernel.installed() is None, !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR,
            original_environment::<K>(kernel.frame()) == (envp,environment@), envp != 0, envp % WORD == 0,
            plan.vendor_bytes().contains(b'/'), nul_free(plan.vendor_bytes()), nul_free(plan.argv0_bytes()),
            forall|i:int| 0 <= i < plan.args.len() ==> nul_free((#[trigger] plan.args@[i])@),
        ensures
            outcome.0.installed() is Some <==> outcome.1 is Ok,
            outcome.3.program()==plan.vendor_bytes(), outcome.3.inherits(),
            outcome.0.frame() == kernel.frame(), outcome.0.self_links() == kernel.self_links(), outcome.0.shutdown()==kernel.shutdown(),
            outcome.0.image().1 != libc::SIG_ERR,
            outcome.1 matches Err(e) ==> outcome.0.errno_state() == Errno::Read(e),
            frame(outcome.2@.attempts,caller,kernel.image(),outcome.0.image()),
            attempted_transfer(kernel.native_calls(),&outcome.0,outcome.2@.attempts),
            setup_calls(K::fcntl_target(),outcome.2@.attempts,caller,kernel.image(),outcome.0.image(),controls(&kernel),controls(&outcome.0)),
            outcome.2@.caller == caller, overlay_reply(outcome.2@.attempts) == outcome.1,
            exec_prefix(outcome.2@.attempts,caller_hooks(caller),
                plan.vendor_bytes(),outcome.2@.words,environment@,outcome.1),
            outcome.2@.words == plan_words(*plan),
            outcome.0.installed() matches Some(image) ==>
                installed_plan(*plan,caller,environment@,kernel.image(),kernel.frame().0,image),
    {
        let state = caller;
        let ghost initial = kernel.image();
        let ghost initial_frame = native_invocation::exec_frame(&kernel);
        let mut session = NativeExec { prior:Ghost(controls(&kernel)),kernel:Some(kernel), initial:Ghost(initial),
            frame:Ghost(initial_frame), state, trace:Ghost(Seq::empty()) };
        let command = command_runtime::prepare(
            plan.vendor().as_os_str().as_bytes(),plan.argv0().as_bytes(),state,&plan.args);
        let reply = session.overlay(command.line(),envp,environment);
        let ghost argv = command.line_view().argv();
        let ghost log = session.trace@;
        let ghost expected = session.kernel->Some_0;
        let kernel = session.kernel.unwrap();
        proof {
            assert(kernel == expected);
            let before = kernel.image();
            assert(exec_prefix(log,caller_hooks(state),plan.vendor_bytes(),argv,environment@,reply));
            if reply is Ok {
                assert(log.len() > 0 && (log.last() matches Attempt::Transfer(p,a,e,r) &&
                    p == plan.vendor_bytes() && a == argv && e == environment@ && r is Ok));
                assert(before == restore_after((initial.0,libc::SIG_DFL),state));
                assert(before.0 =~= after_flags(initial.0,|fd:u32| missing(state,fd),true));
                assert(kernel.installed() is Some);
                let image = kernel.installed()->Some_0;
                assert(kernel.installed() == Some(image));
                assert(install_effects(image,before,initial_frame.0.0));
                assert(installed_plan(*plan,caller,environment@,initial,initial_frame.0.0,image));
            } else {
                assert(!(log.last() matches Attempt::Transfer(_,_,_,r) && r is Ok));
                assert(overlay_reply(log) == reply);
            }
        }
        (kernel,reply,Ghost(OverlayTrace { caller,attempts:log,words:argv }),command)
    }

    pub(super) trait ReadLink: Linux {
        spec fn installed_path(frame:(ProcessContext,Self::Auxiliary)) -> Seq<u8>;

        // The public read_link returns the complete target of the procfs entry.
        fn record_self_link(&mut self, observed: Ghost<Seq<Lookup<i32>>>, reply: Ghost<Result<Seq<u8>,i32>>)
            requires !(old(self).errno_state() is Pending),
                startup_path::target() == Self::installed_path(old(self).frame()),
                startup_path::resolution(observed@,b"/proc/self/exe"@,startup_path::target(),reply@),
            ensures final(self).frame() == old(self).frame(), final(self).image() == old(self).image(),
                final(self).native_calls() == old(self).native_calls(),
                final(self).installed() == old(self).installed(),
                controls(final(self)) == controls(old(self)), final(self).marks() == old(self).marks(),
                final(self).shutdown() == old(self).shutdown(),
                final(self).self_links() == old(self).self_links() + observed@,
                final(self).errno_state() == match reply@ { Ok(_) => Errno::Clear, Err(e) => Errno::Read(e) },
            no_unwind;
    }

    spec fn entry_ready<K:KernelExec + ReadLink>(kernel:K, argc:usize, argv:usize,
        envp:usize) -> bool
    {
        let path = K::installed_path(kernel.frame());
        &&& kernel.installed() is None && !(kernel.errno_state() is Pending)
        &&& (kernel.image().1 == libc::SIG_DFL || kernel.image().1 == libc::SIG_IGN)
        &&& startup_path::target() == path
        &&& rooted(path) && nul_free(path) && path.len() < isize::MAX
        &&& argc <= isize::MAX && argv != 0
        &&& raw::admitted(Saved {argc:argc as isize,argv},&K::entry_memory(kernel.frame()))
        &&& raw::reached(&K::entry_memory(kernel.frame()),argv,argc as int)
        &&& original_environment::<K>(kernel.frame()).0 == envp
        &&& exists|words: Seq<Seq<u8>>| raw::terminated(&K::entry_memory(kernel.frame()),envp,words)
        &&& forall|fd:u32| fd < 3 && #[trigger] kernel.image().0.contains_key(fd) ==>
                !kernel.image().0[fd].close_on_exec
    }

    spec fn entry_words<K:KernelExec + ReadLink>(entry:K, argc:usize, argv:usize,
        words:Seq<Seq<u8>>) -> bool
    {
        if argc == 0 { words == seq![name_bytes(K::installed_path(entry.frame())).unwrap()] } else {
            words.len() == argc && raw::entries(&K::entry_memory(entry.frame()),argv,words)
        }
    }

    spec fn transferred<K:KernelExec + ReadLink>(entry:K, image:native_invocation::InstalledImage,
        argc:usize, argv:usize, basis:(CallerState,Image)) -> bool
    {
        let target = K::installed_path(entry.frame());
        &&& image.0 == vendor_at(target)
        &&& entry_words(entry,argc,argv,byte_words(image.1))
        &&& byte_words(image.2) == original_environment::<K>(entry.frame()).1
        &&& raw::terminated(&K::entry_memory(entry.frame()),original_environment::<K>(entry.frame()).0,byte_words(image.2))
        &&& basis.1.1 == libc::SIG_IGN && startup_stdio(entry.image().0,basis.1.0)
        &&& install_effects(image,restore_after((basis.1.0,libc::SIG_DFL),basis.0),entry.frame().0)
    }

    enum RunOutcome {
        Transferred,
        StartupFailed(u8, Option<i32>, WriteResult),
        ExecFailed(i32, i32, Option<WriteResult>),
    }

    // Keep the native observations independently of the wrapper's report.
    // The lookup and overlay histories come from the same sessions that
    // make the calls. 'before' is the process just before any diagnostic.
    struct Observations<K> {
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
        argc:usize, argv:usize, error:Option<i32>) -> bool
    {
        let program = vendor_at(K::installed_path(entry.frame()));
        &&& seen.lookup.last().2 matches Ok(path) && path == K::installed_path(entry.frame())
            && name_bytes(path) is Some
        &&& seen.overlay matches Some(trace) && {
            let reply = overlay_reply(trace.attempts);
            &&& caller::decodes(seen.capture.1.1,trace.caller)
            &&& frame(trace.attempts,trace.caller,seen.runtime.image(),seen.before.image())
            &&& attempted_transfer(entry.native_calls(),&seen.before,trace.attempts)
            &&& setup_calls(K::fcntl_target(),trace.attempts,trace.caller,seen.runtime.image(),seen.before.image(),
                controls(&seen.runtime),controls(&seen.before))
            &&& exec_prefix(trace.attempts,caller_hooks(trace.caller),program,trace.words,
                original_environment::<K>(entry.frame()).1,reply)
            &&& error == match reply { Err(e) => Some(e), Ok(_) => None }
            &&& entry_words(entry,argc,argv,trace.words)
        }
    }

    spec fn packaged_result<K:KernelExec + ReadLink + diag::Linux + Formatter>(
        entry:K, after:K, result:RunOutcome, seen:Observations<K>, argc:usize, argv:usize) -> bool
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
        &&& runtime_ready(&entry,&seen.runtime,argc as isize,argv)
        &&& seen.lookup.len() > 0
        &&& startup_path::resolution(seen.lookup,(b"/proc/self/exe")@,path,seen.lookup.last().2)
        &&& match result {
            RunOutcome::Transferred => after == before && attempted(entry,seen,argc,argv,None)
                && (after.installed() matches Some(image)
                    && transferred(entry,image,argc,argv,(seen.overlay->Some_0.caller,seen.runtime.image()))),
            RunOutcome::StartupFailed(code,error,receipt) => {
                &&& code == 1 && seen.overlay is None && before.image() == seen.runtime.image()
                &&& match seen.lookup.last().2 {
                    Err(e) => error == Some(e) && before.errno_state() == Errno::Read(e),
                    Ok(bytes) => error is None && bytes == path && name_bytes(path) is None,
                }
                &&& after.pipe_calls() == before.pipe_calls() && diag::stderr_after(&before,&after)
                &&& diag::printed(&before,&after,diag::message(K::spelling(),(b"tool")@,None,error),receipt)
            },
            RunOutcome::ExecFailed(code,error,report) => {
                &&& code == 127 && attempted(entry,seen,argc,argv,Some(error))
                &&& before.errno_state() == Errno::Read(error) && before.image().0 == after.image().0
                &&& native_invocation::guard_attempt(&before,&after,report is Some)
                &&& match report {
                    Some(receipt) => diag::stderr_after(&before,&after) &&
                        diag::printed(&before,&after,diag::message(K::spelling(),name_bytes(path).unwrap(),
                            Some(vendor_at(path)),Some(error)),receipt),
                    None => after.image() == before.image() && after.frame() == before.frame(),
                }
            },
        }
    }

    proof fn captured_transfer<K:PackagedProcess>(initial:K, seen:Observations<K>,
        image:native_invocation::InstalledImage, argc:usize, argv:usize)
        requires
            initial.image().1==libc::SIG_DFL || initial.image().1==libc::SIG_IGN,
            native_invocation::recorded(&initial,&seen.capture.0,seen.capture.1),
            seen.overlay is Some, caller::decodes(seen.capture.1.1,seen.overlay->Some_0.caller),
            transferred(initial,image,argc,argv,(seen.overlay->Some_0.caller,seen.runtime.image())),
        ensures streams(initial.image(),seen.capture.1,image),
    {
        let entry = initial.image();
        let log = seen.capture.1.0;
        let a = caller::answers(log);
        let state = seen.overlay->Some_0.caller;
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

    type Arguments = (Option<Vec<u8>>, Vec<Vec<u8>>);
    type InstalledPath = Result<PathBuf,i32>;
    type StartupLaunch = (Option<Vec<u8>>, LauncherArgs);
    type StartupEvent = entry::Event<StartupLaunch,CommandTool,(),StartupError<()>,CommandTool>;
    type StartupReport = (Option<i32>, WriteResult);

    impl LaunchSource for Option<InstalledPath> {
        type Error = i32;

        closed spec fn read_ready(&self) -> bool { self is Some }

        closed spec fn lookup_receipt(&self, after:&Self, reply:InstalledPath) -> bool {
            self == &Some(reply) && after is None
        }

        fn executable(&mut self) -> InstalledPath { self.take().unwrap() }
    }

    struct PackagedStartup<K> {
        kernel: K,
        source: Option<(Arguments,InstalledPath)>,
        frame: Ghost<(K,Arguments,InstalledPath)>,
        events: Ghost<Seq<StartupEvent>>,
        receipt: Option<StartupReport>,
    }

    spec fn startup_error(error:StartupError<()>) -> Option<i32> {
        match error { StartupError::Executable(errno) => Some(errno), _ => None }
    }

    spec fn admitted_event(source:(Arguments,InstalledPath), event:StartupEvent) -> bool {
        match event {
            entry::Event::Resolved(result) => match source.1 {
                Err(error) => result == Err(StartupError::Executable(error)),
                Ok(path) => result matches Ok((first,launch)) && first == source.0.0
                    && launch.path == path && launch.arguments == source.0.1 && launch.options.len() == 0,
            },
            entry::Event::Prepared((first,launch), result) =>
                library_entry::named_tool(&launch.path,None,first,launch.options@,launch.arguments@,result),
            entry::Event::Called(tool,(),result) => result == Ok(tool),
            entry::Event::Reported(_) => true,
        }
    }

    impl<K:diag::Linux + Formatter> entry::Startup<()> for PackagedStartup<K> {
        type Frame = (K,Arguments,InstalledPath);
        type Launch = StartupLaunch;
        type Tool = CommandTool;
        type Error = StartupError<()>;
        // The callback is an overlay continuation. A successful image transfer
        // never delivers a returning adapter status.
        type Complete = CommandTool;

        closed spec fn frame(&self) -> Self::Frame { self.frame@ }
        closed spec fn events(&self) -> Seq<StartupEvent> { self.events@ }

        closed spec fn ready(&self) -> bool {
            let (before,words,path) = self.frame@;
            &&& diag::ready(&before)
            &&& self.events@.len() == 0 ==> self.source == Some((words,path))
            &&& forall|i:int| 0 <= i < self.events@.len() ==> admitted_event((words,path),#[trigger] self.events@[i])
            &&& match self.receipt {
                None => self.kernel == before && !(self.events@.len() > 0 && self.events@.last() is Reported),
                Some((error,receipt)) => self.events@.len() > 0 &&
                    (self.events@.last() matches entry::Event::Reported(failure) && error == startup_error(failure))
                    && self.kernel.pipe_calls() == before.pipe_calls()
                    && diag::stderr_after(&before,&self.kernel)
                    && diag::printed(&before,&self.kernel,diag::message(K::spelling(),b"tool"@,None,error),receipt),
            }
        }

        #[verifier::prophetic]
        closed spec fn callable(callback:()) -> bool { true }
        #[verifier::prophetic]
        closed spec fn called(callback:(), tool:CommandTool, result:Result<CommandTool,StartupError<()>>) -> bool {
            result == Ok(tool)
        }

        fn resolve(&mut self) -> (result:Result<StartupLaunch,StartupError<()>>) {
            let ((first,words),path) = self.source.take().unwrap();
            let result = match command_words::launch::<(),_>(command_words::Mode::Standalone(None),words,&mut Some(path), || -> i32 requires false { 0 }) {
                Ok(launch) => Ok((first,launch)),
                Err(error) => Err(StartupError::Executable(error)),
            };
            self.events = Ghost(self.events@.push(entry::Event::Resolved(result)));
            result
        }

        fn prepare(&mut self, launch:StartupLaunch) -> (result:Result<CommandTool,StartupError<()>>) {
            let ghost input = launch;
            let (first,launch) = launch;
            let result = library_entry::prepare::<()>(&launch.path,None,first,launch.options,launch.arguments);
            self.events = Ghost(self.events@.push(entry::Event::Prepared(input,result)));
            result
        }

        fn invoke(&mut self, ():(), tool:CommandTool) -> (result:Result<CommandTool,StartupError<()>>) {
            self.events = Ghost(self.events@.push(entry::Event::Called(tool,(),Ok(tool))));
            Ok(tool)
        }

        fn report(&mut self, failure:StartupError<()>) {
            let error = match failure { StartupError::Executable(errno) => Some(errno), _ => None };
            let receipt = self.kernel.write_errno(Line::Startup(b"tool",error));
            self.receipt = Some((error,receipt));
            self.events = Ghost(self.events@.push(entry::Event::Reported(failure)));
        }
    }

    fn run_packaged<K:KernelExec + ReadLink + diag::Linux + Formatter>(
        mut kernel:K, capture:native_invocation::Saved,
        argc:usize, argv_address:usize,
        envp:usize,
    ) -> (outcome:(K,RunOutcome,Ghost<Observations<K>>))
        requires entry_ready(kernel,argc,argv_address,envp),
        ensures packaged_result(kernel,outcome.0,outcome.1,outcome.2@,argc,argv_address),
            outcome.2@.capture == (kernel,capture.record()),
    {
        let ghost initial = kernel;
        let ghost entry = kernel.image();
        assert(libc::SIG_ERR != libc::SIG_DFL && libc::SIG_ERR != libc::SIG_IGN);
        kernel.complete_startup(argc as isize,argv_address);
        let ghost mut seen = Observations { capture:(initial,capture.record()),runtime:kernel,
            lookup:Seq::empty(),overlay:None,before:kernel };
        let ghost words = sampled_words();
        let captured = arguments::capture();
        let (path, observed) = startup_path::read_installed();
        let ghost reply = startup_path::reply(path);
        kernel.record_self_link(observed,Ghost(reply));
        let ghost (first,arguments) = captured;
        let ghost executable = path;
        proof { seen.lookup = observed@; }
        let mut startup = PackagedStartup {
            kernel,
            source:Some((captured,path)),
            frame:Ghost((kernel,captured,path)),
            events:Ghost(Seq::empty()),
            receipt:None,
        };
        proof { seen.before = startup.kernel; }
        let result = entry::run(&mut startup,());
        let ghost events = startup.events@;
        let kernel = startup.kernel;
        let plan = match result {
            Ok(plan) => plan,
            Err(status) => {
                let (error,receipt) = startup.receipt.unwrap();
                return (kernel,RunOutcome::StartupFailed(status,error,receipt),Ghost(seen));
            },
        };
        let caller = capture.read();
        proof {
            startup_path::resolved(path_bytes(&executable.unwrap()));
            assert(words.len() == argc) by {
                if words.len() < argc { assert(raw::slot(&K::entry_memory(kernel.frame()),argv_address,words.len() as int) != 0); }
            }
            assert forall|i:int| 0 <= i < arguments.len() implies nul_free((#[trigger] arguments@[i])@) by {
                assert(0 <= i + 1 < argc);
                assert(words[i+1] == arguments@[i]@);
                raw::no_nul(&K::entry_memory(kernel.frame()),argv_address,words,i+1);
            }
            if argc > 0 {
                assert(first matches Some(word) && word@ == words[0]);
                raw::no_nul(&K::entry_memory(kernel.frame()),argv_address,words,0);
                assert(first matches Some(word) && nul_free(word@));
            }
        }
        let ghost target = K::installed_path(kernel.frame());
        proof {
            let expected = if argc == 0 { seq![name_bytes(target).unwrap()] }
                else { words };
            assert(plan_words(plan) =~= expected) by {
                assert forall|i:int| 0 <= i < expected.len() implies #[trigger] plan_words(plan)[i] == expected[i] by {
                    if argc > 0 && i > 0 { assert(plan.args@[i-1]@ == words[i]); }
                }
            }
        }
        let ghost runtime = kernel.image();
        let environment = Ghost(original_environment::<K>(kernel.frame()).1);
        let (kernel,reply,attempts,command) = native_overlay(kernel,&plan,caller,envp,environment);
        proof {
            seen.overlay = Some(attempts@);
            seen.before = kernel;
            assert(attempted(initial,seen,argc,argv_address,match reply { Err(e) => Some(e), Ok(_) => None }));
            if let Some(image) = kernel.installed() {
                assert(installed_plan(plan,caller,environment@,runtime,initial.frame().0,image));
                assert(runtime.1 == libc::SIG_IGN && startup_stdio(entry.0,runtime.0));
                assert(image.0 == vendor_at(K::installed_path(initial.frame())));
                assert(byte_words(image.2) == original_environment::<K>(initial.frame()).1);
                assert(transferred(initial,image,argc,argv_address,(caller,runtime)));
            }
        }
        let (kernel,result) = match reply {
            Ok(()) => (kernel,RunOutcome::Transferred),
            Err(error) => {
                let (kernel,code,receipt) = diagnostic_exit::exec_failure(kernel,plan.name().as_bytes(),command,error);
                (kernel,RunOutcome::ExecFailed(code,error,receipt))
            },
        };
        (kernel,result,Ghost(seen))
    }

    trait PackagedProcess: KernelExec + ReadLink + diag::Linux + Formatter + static_exit::Linux {}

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

    spec fn stack_entry<K:PackagedProcess>(kernel:K, sp:usize) -> bool {
        let count = stack_count(kernel,sp);
        &&& K::stack_pointer(kernel.frame()) == sp
        &&& count <= i32::MAX && sp + (count as int + 2) * WORD <= usize::MAX
        &&& K::entry_memory(kernel.frame()).slots().contains_key(sp)
        &&& K::entry_memory(kernel.frame()).slots().contains_key((sp + (count as int + 1) * WORD) as usize)
        &&& raw::slot(&K::entry_memory(kernel.frame()),(sp+WORD) as usize,count as int) == 0
        &&& entry_ready(kernel,count as usize,(sp + WORD) as usize,
            (sp + (count as int + 2) * WORD) as usize)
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

    type Entry<K> = (K,RunOutcome,Ghost<(K,Observations<K>)>,Option<Termination>);

    spec fn loaded<K:PackagedProcess>(initial:K, arch:static_exit::Arch, sp:usize, entry:Entry<K>) -> bool {
        let (after, report, evidence, terminal) = entry;
        let (before_exit, seen) = evidence@;
        &&& native_invocation::recorded(&initial,&seen.capture.0,seen.capture.1)
        &&& packaged_result(initial,before_exit,report,seen,stack_count(initial,sp),(sp + WORD) as usize)
        &&& finish_after(initial,arch,(before_exit,report),after,terminal,initial.frame().0.0)
        &&& (before_exit.installed() matches Some(image) ==> streams(initial.image(),seen.capture.1,image))
    }

    // Only the observations after the wrapper entry condition this result.
    spec fn ordinary<K:PackagedProcess>(initial:K,seen:Observations<K>) -> bool {
        let calls = seen.before.pipe_calls();
        let reads = seen.before.self_links();
        let marks = seen.before.marks();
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
    spec fn caller_result<K:PackagedProcess>(initial:K,sp:usize,entry:Entry<K>) -> bool {
        let (after,report,snapshot,terminal) = entry;
        let seen = snapshot@.1;
        let calls = after.native_calls();
        let request = calls.last();
        let failure = setup_errno(&seen.runtime,&seen.before);
        let links = after.self_links();
        let status = |code:int| static_exit::uninterrupted(initial.shutdown().len(),after.shutdown())
            ==> (terminal matches Some(Ok(t)) && t.pid == initial.frame().0.0 && t.wait_word == code * 256);
        &&& ordinary(initial,seen) && name_bytes(K::installed_path(initial.frame())) is Some
            ==> calls.len() == initial.native_calls().len() + 1
        &&& if calls == initial.native_calls() {
            &&& initial.self_links().len() < links.len()
            &&& match links.last().2 {
                Err(error) => status(1) && (report matches RunOutcome::StartupFailed(1,e,_) && e == Some(error)),
                Ok(path) if name_bytes(path) is None => status(1) && (report matches RunOutcome::StartupFailed(1,None,_)),
                Ok(_) => status(127) && (report matches RunOutcome::ExecFailed(127,e,_)
                    && failure == Some(e) && seen.before.errno_state() == Errno::Read(e)),
            }
        } else {
            &&& failure is None
            &&& initial.self_links().len() < links.len() && (links.last().2 matches Ok(path)
                && path == K::installed_path(initial.frame()) && name_bytes(path) is Some)
            &&& calls == initial.native_calls().push(request)
            &&& request.origin is Command && request.path == vendor_at(K::installed_path(initial.frame()))
            &&& entry_words(initial,stack_count(initial,sp),(sp+WORD) as usize,request.args)
            &&& request.context.process == initial.frame().0
            &&& seen.overlay is Some && caller::decodes(seen.capture.1.1,seen.overlay->Some_0.caller)
            &&& request.context.ready == restore_after((seen.runtime.image().0,libc::SIG_DFL),seen.overlay->Some_0.caller)
            &&& request.image_agrees()
            &&& (request.context.envp,request.context.environment) == original_environment::<K>(initial.frame())
            &&& match request.result {
                Ok(image) => report is Transferred && terminal is None && after.shutdown() == initial.shutdown()
                    && after.installed() == Some(image) && streams(initial.image(),seen.capture.1,image),
                Err(error) => status(127) && (report matches RunOutcome::ExecFailed(127,e,_) && e == error),
            }
        }
    }

    proof fn explain_entry<K:PackagedProcess>(initial:K,arch:static_exit::Arch,sp:usize,entry:Entry<K>)
        requires loaded(initial,arch,sp,entry),
        ensures caller_result(initial,sp,entry),
    {
        let (_,_,snapshot,_) = entry;
        let seen = snapshot@.1;
        let log = seen.before.marks().skip(seen.runtime.marks().len() as int);
        if let Some(trace) = seen.overlay {
            if trace.attempts.last() is Transfer {
                if trace.attempts.len() > 2 { assert(trace.attempts.drop_last()[1] == trace.attempts[1]); }
                assert(libc::SIG_ERR != libc::SIG_IGN && libc::SIG_ERR != libc::SIG_DFL);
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

    // At the constructor boundary the inherited state is still intact.
    // The linked-image check identifies one capture before the Rust entry.
    fn run_entry<K:PackagedProcess>(kernel:K, arch:static_exit::Arch, sp:usize) -> (outcome:Entry<K>)
        requires stack_entry(kernel,sp), K::architecture(kernel.frame()) == architecture(arch),
        ensures loaded(kernel,arch,sp,outcome), caller_result(kernel,sp,outcome),
            (K::fcntl_target() == native_task::linked(true)) <==> arch == linked_arch(),
    {
        proof { kernel.linked_abi(); }
        let ghost initial = kernel;
        let count = kernel.memory().pointer_at(sp);
        let argc = count;
        let argv = sp + WORD;
        let envp = sp + (count + 2) * WORD;
        let (kernel,caller) = native_invocation::startup(kernel);
        let (mut kernel,app,seen) = run_packaged(kernel,caller,argc,argv,envp);
        proof {
            if let Some(image)=kernel.installed() {
                captured_transfer(initial,seen@,image,argc,argv);
            }
        }
        let snapshot = Ghost((kernel,seen@));
        let terminal = match &app {
            RunOutcome::StartupFailed(code,_,_) => Some(kernel.finish(arch,*code)),
            RunOutcome::ExecFailed(code,_,_) => Some(kernel.finish(arch,*code as u8)),
            RunOutcome::Transferred => None,
        };
        let out = (kernel,app,snapshot,terminal);
        proof { explain_entry(initial,arch,sp,out); }
        out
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
