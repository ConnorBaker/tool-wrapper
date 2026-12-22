//! Refine the pinned Rust exec tail for the packaged pass-through command.

use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use vstd::prelude::*;

use crate::arguments::{self, sampled_words};
use crate::caller::{self, CallerState};
use crate::child::WaitError;
use crate::command_runtime::nul_free;
use crate::command_words::{self, LauncherArgs};
use crate::diagnostic::Line;
use crate::diagnostic_exit::WriteResult;
use crate::entry;
use crate::entry::ExecFailure;
use crate::execvp;
use crate::execvp::Observed;
use crate::inheritance::{DescriptorTable, after_exec};
use crate::library_entry::{self, Error as StartupError};
use crate::musl_startup::{WORD, runtime_ready, startup_stdio};
use crate::native_arguments::{self as raw, Memory, Saved, byte_words};
use crate::native_commit::{self, Abi};
use crate::native_diagnostic::{self as diag, FormatError, WriteLine};
use crate::native_fcntl::Target;
use crate::native_invocation::{self, Errno, Image, Linux, ProcessContext, controls, libc};
use crate::native_pipes::Command;
use crate::native_stdio_guard::LaunchError;
use crate::native_task;
use crate::path_coordinates::{name_bytes, rooted};
use crate::public_exec::{self, Overlay};
use crate::startup_path::{self, Lookup, vendor_at};
use crate::static_exit;
use crate::std_path::path_bytes;
use crate::supervised_command::{self as native, ChildState, Effect, End, ImageState, InPlace};
use crate::tool::Tool;

#[verus_spec(copy => ensures copy@ == bytes@,)]
pub(super) fn copy_word(bytes: &[u8]) -> Vec<u8> {
    let mut copy = Vec::new();
    copy.extend_from_slice(bytes);
    copy
}

verus! {
    trait KernelExec: Linux + InPlace + Sized {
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
                inherited_environment(final(self)) == stack_environment(
                    &Self::entry_memory(old(self).frame()),Self::stack_pointer(old(self).frame())),
                raw::original(Saved { argc, argv },&Self::entry_memory(old(self).frame()),sampled_words());

    }

    spec fn original_environment<K:KernelExec>(frame:(ProcessContext,K::Auxiliary)) -> (usize,Seq<Seq<u8>>) {
        stack_environment(&K::entry_memory(frame),K::stack_pointer(frame))
    }

    spec fn stack_environment<M:Memory>(memory:&M,sp:usize) -> (usize,Seq<Seq<u8>>) {
        let count = memory.slots()[sp];
        let envp = (sp + (count as int + 2) * WORD) as usize;
        (envp,raw::environment(memory,envp))
    }

    pub(super) closed spec fn inherited_environment<K:InPlace>(process:&K) -> (usize,Seq<Seq<u8>>) {
        let address = process.tail().environ();
        (address,process.tail().environment_at(address).map_values(|row:Vec<u8>| row@))
    }

    spec fn restore_after(start: Image, state: CallerState) -> Image {
        (native_invocation::prefix_closed(start.0,state,3),
            if state.sigpipe_ignored { libc::SIG_IGN } else { start.1 })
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

    spec fn plan_words(plan:Tool) -> Seq<Seq<u8>> {
        seq![plan.argv0_bytes()] + plan.args@.map_values(|w:Vec<u8>| w@)
    }

    pub(super) trait ReadLink: Linux + InPlace + Sized {
        spec fn installed_path(frame:(ProcessContext,Self::Auxiliary)) -> Seq<u8>;

        // The public read_link returns the complete target of the procfs entry.
        fn record_self_link(&mut self, observed: Ghost<Seq<Lookup<i32>>>, reply: Ghost<Result<Seq<u8>,i32>>)
            requires !(old(self).errno_state() is Pending),
                startup_path::target() == Self::installed_path(old(self).frame()),
                startup_path::resolution(observed@,b"/proc/self/exe"@,startup_path::target(),reply@),
            ensures final(self).frame() == old(self).frame(), final(self).image() == old(self).image(),
                final(self).startup() == old(self).startup(),
                inherited_environment(final(self)) == inherited_environment(old(self)),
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

    enum RunOutcome {
        Transferred,
        StartupFailed(u8, Ghost<StartupError<()>>, WriteResult),
        ExecFailed(i32, Ghost<i32>, Ghost<Option<WriteResult>>),
    }

    // Keep the native observations independently of the wrapper's report.
    // The lookup and overlay histories come from the same sessions that
    // make the calls. 'before' is the process just before any diagnostic.
    struct Observations<K> {
        capture: (K,native_invocation::CaptureRecord),
        runtime: K,
        caller: Option<CallerState>,
        before: K,
    }

    // The static projection consumes the raw prefix of the public overlay.
    // Only the readlink calls after the entry history belong to this run.
    spec fn requested<K:PackagedProcess>(entry:K,seen:Observations<K>,argc:usize,argv:usize,
        reply:Result<(),i32>) -> bool
    {
        let start = seen.runtime;
        let cut = seen.before;
        let calls = cut.native_calls();
        let reset = cut.pipe_calls()[start.pipe_calls().len() as int];
        let links = cut.self_links().skip(entry.self_links().len() as int);
        &&& links.last().2 matches Ok(path) && path == K::installed_path(entry.frame())
            && name_bytes(path) is Some
        &&& seen.caller matches Some(state) && {
            &&& caller::decodes(seen.capture.1.1,state)
            &&& start.pipe_calls().is_prefix_of(cut.pipe_calls())
            &&& cut.pipe_calls().len() > start.pipe_calls().len()
            &&& reset.0 == libc::SIG_DFL
            &&& if reset.1 == libc::SIG_ERR {
                cut.image() == start.image() && cut.marks() == start.marks()
                && cut.pipe_calls() == start.pipe_calls().push(reset)
                && cut.native_calls() == entry.native_calls()
            } else {
                let ready = (start.image().0,libc::SIG_DFL);
                let base = (start.pipe_calls().push(reset),start.marks());
                let hook = if cut.native_calls() == entry.native_calls() { reply } else { Ok(()) };
                &&& reset.1 == start.image().1
                &&& if caller::restore_needed(state) {
                    native_invocation::restore_calls(K::fcntl_target(),base,controls(&cut),ready,cut.image(),state,hook)
                    && native_invocation::restore_effect(ready,cut.image(),state,hook)
                } else { controls(&cut) == base && cut.image() == ready }
            }
            &&& if calls == entry.native_calls() {
                reply matches Err(error) && setup_errno(&start,&cut) == Some(error) && cut.installed() is None
            } else {
                let call = calls.last();
                &&& calls == entry.native_calls().push(call)
                &&& setup_errno(&start,&cut) is None
                &&& (call.origin,call.path) == (execvp::Origin::Command,vendor_at(K::installed_path(entry.frame())))
                &&& entry_words(entry,argc,argv,call.args)
                &&& call.context.process == entry.frame().0 && call.context.ready == cut.image()
                &&& (call.context.envp,call.context.environment) == original_environment::<K>(entry.frame())
                &&& cut.image() == restore_after((start.image().0,libc::SIG_DFL),state)
                &&& call.reply() == reply && call.image_agrees()
                &&& cut.installed() == match call.result { Ok(image) => Some(image), Err(_) => None }
            }
        }
    }

    spec fn packaged_result<K:PackagedProcess>(
        entry:K, after:K, result:RunOutcome, seen:Observations<K>, argc:usize, argv:usize) -> bool
    {
        let before = seen.before;
        let links = before.self_links().skip(entry.self_links().len() as int);
        let path = K::installed_path(entry.frame());
        &&& native_invocation::exec_frame(&seen.runtime)==native_invocation::exec_frame(&entry)
        &&& seen.capture.0.pipe_calls()==entry.pipe_calls()
        &&& before.frame() == entry.frame() && after.frame().0 == entry.frame().0
        &&& entry.self_links().is_prefix_of(before.self_links()) && before.shutdown()==entry.shutdown()
        &&& before.installed() == after.installed() && native_invocation::same_activity(&before,&after)
        &&& seen.caller is None ==> before.native_calls() == entry.native_calls() && controls(&before) == controls(&seen.runtime)
        &&& after.installed() is Some <==> result is Transferred
        &&& runtime_ready(&entry,&seen.runtime,argc as isize,argv)
        &&& links.len() > 0
        &&& startup_path::resolution(links,(b"/proc/self/exe")@,path,links.last().2)
        &&& match result {
            RunOutcome::Transferred => after == before && requested(entry,seen,argc,argv,Ok(()))
                && raw::terminated(&K::entry_memory(entry.frame()),original_environment::<K>(entry.frame()).0,
                    original_environment::<K>(entry.frame()).1),
            RunOutcome::StartupFailed(code,error,receipt) => {
                &&& code == 1 && seen.caller is None && before.image() == seen.runtime.image()
                &&& match links.last().2 {
                    Err(e) => error@ == StartupError::Executable(e) && before.errno_state() == Errno::Read(e),
                    Ok(bytes) => error@ is InvalidName && bytes == path && name_bytes(path) is None,
                }
                &&& after.pipe_calls() == before.pipe_calls() && diag::stderr_after(&before,&after)
                &&& startup_spelling::<K>(error@)
                &&& diag::printed(&before,&after,startup_line::<K>(error@),receipt)
            },
            RunOutcome::ExecFailed(code,error,report) => {
                &&& code == 127 && requested(entry,seen,argc,argv,Err(error@))
                &&& before.image().0 == after.image().0
                &&& native_invocation::guard_attempt(&before,&after,report@ is Some)
                &&& match report@ {
                    Some(receipt) => diag::stderr_after(&before,&after) &&
                        diag::printed(&before,&after,public_exec::text::<K,_>(name_bytes(path).unwrap(),vendor_at(path),K::Error::os(error@)),receipt),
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
            seen.caller is Some, caller::decodes(seen.capture.1.1,seen.caller->Some_0),
            requested(initial,seen,argc,argv,Ok(())), seen.before.installed() == Some(image),
            startup_stdio(initial.image().0,seen.runtime.image().0),
        ensures streams(initial.image(),seen.capture.1,image),
    {
        let entry = initial.image();
        let log = seen.capture.1.0;
        let a = caller::answers(log);
        let state = seen.caller->Some_0;
        let runtime = seen.runtime.image().0;
        let ready = restore_after((runtime,libc::SIG_DFL),state);
        let call = seen.before.native_calls().last();
        assert(call.result == Ok(image));
        assert(call.context.ready == ready);
        assert(install_effects(image,ready,initial.frame().0));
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
    type StartupEvent = entry::Event<StartupLaunch,Tool,(),StartupError<()>,Tool>;

    struct PackagedStartup<K> {
        kernel: K,
        source: Option<(Arguments,InstalledPath)>,
        frame: Ghost<(K,Arguments,InstalledPath)>,
        events: Ghost<Seq<StartupEvent>>,
        receipt: Option<WriteResult>,
    }

    spec fn startup_line<K:WriteLine<StartupError<()>>>(error:StartupError<()>) -> Seq<u8> {
        diag::line_text::<K,_>(Line::Startup(b"tool"@,error))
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

    impl<K:WriteLine<StartupError<()>>> entry::Startup<()> for PackagedStartup<K> {
        type Frame = (K,Arguments,InstalledPath);
        type Launch = StartupLaunch;
        type Tool = Tool;
        type Error = StartupError<()>;
        // The callback is an overlay continuation. A successful image transfer
        // never delivers a returning adapter status.
        type Complete = Tool;

        closed spec fn frame(&self) -> Self::Frame { self.frame@ }
        closed spec fn events(&self) -> Seq<StartupEvent> { self.events@ }

        closed spec fn ready(&self) -> bool {
            let (before,words,path) = self.frame@;
            &&& diag::ready(&before)
            &&& self.events@.len() == 0 ==> self.source == Some((words,path))
            &&& forall|i:int| 0 <= i < self.events@.len() ==> admitted_event((words,path),#[trigger] self.events@[i])
            &&& match self.receipt {
                None => self.kernel == before && !(self.events@.len() > 0 && self.events@.last() is Reported),
                Some(receipt) => self.events@.len() > 0 &&
                    (self.events@.last() matches entry::Event::Reported(failure)
                    && self.kernel.pipe_calls() == before.pipe_calls()
                    && diag::stderr_after(&before,&self.kernel)
                    && diag::printed(&before,&self.kernel,startup_line::<K>(failure),receipt)),
            }
        }

        #[verifier::prophetic]
        closed spec fn callable(callback:()) -> bool { true }
        #[verifier::prophetic]
        closed spec fn called(callback:(), tool:Tool, result:Result<Tool,StartupError<()>>) -> bool {
            result == Ok(tool)
        }

        fn resolve(&mut self) -> (result:Result<StartupLaunch,StartupError<()>>) {
            let ((first,words),path) = self.source.take().unwrap();
            let mut lookup = Ghost(None);
            let result = match command_words::launch::<(),_>(command_words::Mode::Standalone(None),words,
                move || -> (r:InstalledPath) ensures r == path { path }, &mut lookup) {
                Ok(Some(launch)) => Ok((first,launch)),
                Ok(None) => Err(StartupError::LauncherOperand),
                Err(error) => Err(StartupError::Executable(error)),
            };
            self.events = Ghost(self.events@.push(entry::Event::Resolved(result)));
            result
        }

        fn prepare(&mut self, launch:StartupLaunch) -> (result:Result<Tool,StartupError<()>>) {
            let ghost input = launch;
            let (first,launch) = launch;
            let result = library_entry::prepare::<()>(&launch.path,None,first,launch.options,launch.arguments);
            self.events = Ghost(self.events@.push(entry::Event::Prepared(input,result)));
            result
        }

        fn invoke(&mut self, ():(), tool:Tool) -> (result:Result<Tool,StartupError<()>>) {
            self.events = Ghost(self.events@.push(entry::Event::Called(tool,(),Ok(tool))));
            Ok(tool)
        }

        fn report(&mut self, failure:StartupError<()>) {
            self.receipt = Some(self.kernel.write_line(Line::Startup(b"tool",&failure)));
            self.events = Ghost(self.events@.push(entry::Event::Reported(failure)));
        }
    }

    fn run_packaged<K:PackagedProcess>(
        mut kernel:K, capture:native_invocation::Saved,
        argc:usize, argv_address:usize,
        envp:usize,
    ) -> (outcome:(K,RunOutcome,Ghost<Observations<K>>))
        requires entry_ready(kernel,argc,argv_address,envp),
        ensures packaged_result(kernel,outcome.0,outcome.1,outcome.2@,argc,argv_address),
            outcome.2@.capture == (kernel,capture.record()),
    {
        let ghost initial = kernel;
        assert(libc::SIG_ERR != libc::SIG_DFL && libc::SIG_ERR != libc::SIG_IGN);
        kernel.complete_startup(argc as isize,argv_address);
        let ghost mut seen = Observations { capture:(initial,capture.record()),runtime:kernel,
            caller:None,before:kernel };
        let ghost words = sampled_words();
        let captured = arguments::capture();
        let (path, observed) = startup_path::read_installed();
        let ghost reply = startup_path::reply(path);
        kernel.record_self_link(observed,Ghost(reply));
        let ghost (first,arguments) = captured;
        let ghost executable = path;
        assert(kernel.self_links().skip(initial.self_links().len() as int) =~= observed@);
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
                let receipt = startup.receipt.unwrap();
                let ghost failure = events.last()->Reported_0;
                proof { K::startup_error_spelling(failure); }
                return (kernel,RunOutcome::StartupFailed(status,Ghost(failure),receipt),Ghost(seen));
            },
        };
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
        let input = capture.value();
        let ghost origin = kernel;
        let (overlay,report,command) = plan.forward_from(kernel,input,Ghost(capture.record().1),Ghost(0));
        let ghost before = overlay.after_exec();
        let ghost receipt = overlay.diagnostic();
        let ghost code = public_exec::observed_end(&overlay,command@,report);
        proof {
            public_exec::Kernel::observe_process(&origin);
            public_exec::observed_overlay(&overlay,command@,report);
            let restore = if caller::restore_needed(input) { Some(input) } else { None };
            assert(native::plain(&command@,restore)) by {
                let image = crate::command_runtime::materialization::expected(plan.vendor_bytes(),plan.argv0_bytes(),
                    byte_words(plan.args@));
                assert(image.arguments =~= byte_words(plan.args@));
                let state = choose|state:CallerState| #[trigger] caller::decodes(capture.record().1,state)
                    && command@.tool_caller(if caller::restore_needed(state) {Some(state)} else {None});
                assert(state.closed_stdio =~= input.closed_stdio);
                assert(state == input);
                native::accept_inherited(&command@);
            }
            native::plain_prefix(&origin,&before,&command@,overlay.attempt_steps(),code,restore);
            seen.caller = Some(input);
            seen.before = before;
            let effects = overlay.attempt_steps()[2]->Run_3@;
            origin.observe_static_exec(&overlay,command@,report,effects,input);
            let result = native::overlay_reply(code).unwrap();
            let reset = effects[2]->BeforeHooks_2.unwrap();
            let ready = (seen.runtime.image().0,libc::SIG_DFL);
            let pipe = (libc::SIG_DFL,if reset is Ok { seen.runtime.image().1 } else { libc::SIG_ERR });
            let controls_before = (seen.runtime.pipe_calls().push(pipe),seen.runtime.marks());
            let marks = before.marks().skip(seen.runtime.marks().len() as int);
            assert(origin.image() == seen.runtime.image() && controls(&origin) == controls(&seen.runtime));
            assert(origin.native_calls() == initial.native_calls());
            if effects.len() > 3 && effects[3] is Hook {
                let hook = effects[3];
                reveal(crate::native_pipes::native_parent::matching_capture);
                reveal(crate::native_pipes::native_parent::callback_effect);
                assert(command@.fork_fields().1[0] == crate::native_pipes::Capture::Restore(input));
                assert(hook->Hook_3.0 == ready);
                assert(native_invocation::restore_calls(K::fcntl_target(),controls_before,controls(&before),
                    ready,before.image(),input,hook->Hook_4));
                assert(native_invocation::restore_effect(ready,before.image(),input,hook->Hook_4));
            }
            if !caller::restore_needed(input) {
                assert(native_invocation::prefix_closed(ready.0,input,3) =~= ready.0);
            }
            assert(plan_words(plan) == command@.line.argv());
            if let Effect::Exec(file,argv,lookup,_) = effects.last() {
                lookup.source.literal_musl(file,argv,lookup.context,lookup.calls,result);
                assert(lookup.calls =~= seq![lookup.calls[0]]);
                assert(before.native_calls() =~= initial.native_calls().push(lookup.calls[0]));
                assert(setup_errno(&seen.runtime,&before) is None);
            } else {
                assert(result is Err);
                if reset is Ok && native_invocation::rejected(marks) is None {
                    assert(input.sigpipe_ignored && before.pipe_calls().last().1 == libc::SIG_ERR);
                }
                assert(setup_errno(&seen.runtime,&before) == Some(result->Err_0));
            }
            assert(requested(initial,seen,argc,argv_address,result));
            if report is Ok {
                let retired = overlay.before_diagnostic();
                let done = overlay.final_actor();
                assert(before.frame() == retired.frame());
                assert(native_invocation::guard_attempt(&before,&done,receipt is Some));
                assert(native_invocation::same_activity(&before,&done));
                if let Some(receipt) = receipt {
                    assert(diag::stderr_after(&before,&done));
                    let error = code->Failure_0->Native_0;
                    let want = public_exec::text::<K,_>(plan.name_bytes(),command@.line.program(),error);
                    diag::through_guard(&before,&retired,&done,want,receipt);
                    assert(want == public_exec::text::<K,_>(name_bytes(target).unwrap(),vendor_at(target),K::Error::os(error.os_errno().unwrap())));
                }
            }
            let memory = K::entry_memory(initial.frame());
            let environment = choose|words:Seq<Seq<u8>>| raw::terminated(&memory,envp,words);
            raw::observes_environment(&memory,envp,environment);
        }
        let result = match report {
            Ok(status) => RunOutcome::ExecFailed(status,Ghost(code->Failure_0->Native_0.os_errno().unwrap()),Ghost(receipt)),
            Err(_) => RunOutcome::Transferred,
        };
        let final_state = overlay.finish();
        assert(before.installed() == final_state.installed());
        assert(final_state.frame().0 == initial.frame().0);
        assert(final_state.installed() is Some <==> result is Transferred);
        assert(packaged_result(initial,final_state,result,seen,argc,argv_address));
        (final_state,result,Ghost(seen))
    }

    trait OsSpelling {
        spec fn os_error_string(errno:i32) -> Seq<u8>;
        spec fn decimal(errno:i32) -> Seq<u8>;
    }

    spec fn startup_spelling<K:OsSpelling + FormatError<StartupError<()>>>(error:StartupError<()>) -> bool {
        &&& K::lossy(b"tool"@) == b"tool"@
        &&& match error {
            StartupError::Executable(e) => K::display(error)
                == K::os_error_string(e) + b" (os error "@ + K::decimal(e) + b")"@,
            StartupError::InvalidName => K::display(error) == b"invalid installed wrapper name"@,
            _ => false,
        }
    }

    // Native views of the selected command refer to the same task and cuts.
    // Neither observation supplies the command's argument or failure policy.
    trait PackagedProcess: KernelExec + ReadLink + WriteLine<StartupError<()>> + OsSpelling
        + static_exit::Linux + public_exec::Kernel
    {
        proof fn startup_error_spelling(error:StartupError<()>)
            requires error is Executable || error is InvalidName,
            ensures startup_spelling::<Self>(error);

        proof fn observe_static_exec(&self,io:&Overlay<Self>,command:Command,
            result:Result<i32,End<Self::Error>>,effects:Seq<Effect>,state:CallerState)
            requires io.initial() == *self, !self.startup().broken_pipe_used,
                public_exec::outcome(io,command,result), io.attempt_steps().len() >= 3,
                io.attempt_steps()[2] matches native::ExecStep::Run(_,_,_,observed,_) && observed@ == effects,
                command.line.restores(state), effects.len() >= 3,
                effects[2] matches Effect::BeforeHooks(_,_,Some(_)),
                native::plain(&command, if caller::restore_needed(state) { Some(state) } else { None }),
            ensures
                ({
                    let cut = io.after_exec();
                    let reset = effects[2]->BeforeHooks_2.unwrap();
                    let pipes = self.pipe_calls().push((libc::SIG_DFL,
                        if reset is Ok { self.image().1 } else { libc::SIG_ERR }));
                    &&& cut.frame() == self.frame() && cut.self_links() == self.self_links()
                    &&& cut.shutdown() == self.shutdown()
                    &&& if effects.len() > 3 && effects[3] is Hook {
                        effects[3]->Hook_1 matches crate::native_pipes::native_parent::Observation::Restore(_,target,first,last)
                            && target == Self::fcntl_target() && first == (pipes,self.marks())
                            && last == controls(&cut)
                        && cut.image() == effects[3]->Hook_3.1
                    } else {
                        controls(&cut) == (pipes,self.marks())
                            && cut.image() == (self.image().0,if reset is Ok {libc::SIG_DFL} else {self.image().1})
                    }
                    &&& if let Effect::Exec(_,_,lookup,_) = effects.last() {
                        &&& cut.native_calls() == self.native_calls() + lookup.calls
                        &&& lookup.source.abi is Musl && lookup.context.process == self.frame().0
                        &&& (lookup.context.envp,lookup.context.environment) == inherited_environment(self)
                        &&& lookup.context.ready == cut.image()
                        &&& cut.installed() == match lookup.calls.last().result { Ok(image) => Some(image), Err(_) => None }
                    } else { cut.native_calls() == self.native_calls() && cut.installed() is None }
                    &&& effects.last() matches Effect::Hook(_,_,_,_,Err(e)) ==>
                        cut.errno_state() == Errno::Read(e)
                    &&& reset matches Err(e) ==> cut.errno_state() == Errno::Read(e)
                    &&& result is Ok ==> {
                        let retired = io.before_diagnostic();
                        &&& native_invocation::exec_frame(&cut) == native_invocation::exec_frame(&retired)
                        &&& cut.image() == retired.image() && controls(&cut) == controls(&retired)
                        &&& cut.installed() == retired.installed()
                    }
                });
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
                Err(error) => status(1) && (report matches RunOutcome::StartupFailed(1,e,_) && e@ == StartupError::Executable(error)),
                Ok(path) if name_bytes(path) is None => status(1) && (report matches RunOutcome::StartupFailed(1,e,_) && e@ is InvalidName),
                Ok(_) => status(127) && (report matches RunOutcome::ExecFailed(127,e,_)
                    && failure == Some(e@)),
            }
        } else {
            &&& failure is None
            &&& initial.self_links().len() < links.len() && (links.last().2 matches Ok(path)
                && path == K::installed_path(initial.frame()) && name_bytes(path) is Some)
            &&& calls == initial.native_calls().push(request)
            &&& request.origin is Command && request.path == vendor_at(K::installed_path(initial.frame()))
            &&& entry_words(initial,stack_count(initial,sp),(sp+WORD) as usize,request.args)
            &&& request.context.process == initial.frame().0
            &&& seen.caller is Some && caller::decodes(seen.capture.1.1,seen.caller->Some_0)
            &&& request.context.ready == restore_after((seen.runtime.image().0,libc::SIG_DFL),seen.caller->Some_0)
            &&& request.image_agrees()
            &&& (request.context.envp,request.context.environment) == original_environment::<K>(initial.frame())
            &&& match request.result {
                Ok(image) => report is Transferred && terminal is None && after.shutdown() == initial.shutdown()
                    && after.installed() == Some(image) && streams(initial.image(),seen.capture.1,image),
                Err(error) => status(127) && (report matches RunOutcome::ExecFailed(127,e,_) && e@ == error),
            }
        }
    }

    proof fn explain_entry<K:PackagedProcess>(initial:K,arch:static_exit::Arch,sp:usize,entry:Entry<K>)
        requires loaded(initial,arch,sp,entry),
        ensures caller_result(initial,sp,entry),
    {
        let (_,_,snapshot,_) = entry;
        let seen = snapshot@.1;
        let marks = seen.before.marks().skip(seen.runtime.marks().len() as int);
        if ordinary(initial,seen) {
            if marks.len() > 0 {
                assert(marks.last() == seen.before.marks().last());
                assert(native_invocation::accepted(marks.last().1));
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
            RunOutcome::StartupFailed(code,_,_) => Some(static_exit::Linux::finish(&mut kernel,arch,*code)),
            RunOutcome::ExecFailed(code,_,_) => Some(static_exit::Linux::finish(&mut kernel,arch,*code as u8)),
            RunOutcome::Transferred => None,
        };
        let out = (kernel,app,snapshot,terminal);
        proof { explain_entry(initial,arch,sp,out); }
        out
    }

}
