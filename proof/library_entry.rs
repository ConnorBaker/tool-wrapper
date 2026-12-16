//! The library entry, interpreting Unix boundary values as their bytes.

use crate::{
    command_words::{self, LaunchError, LaunchSource, LauncherArgs, Location, UnixName},
    entry::{self, Startup as _},
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

use crate::diagnostic_exit::WriteResult;
use crate::exec_runtime::{ReadLink, begin_lookup};
use crate::native_arguments::{self, Memory, Saved};
use crate::native_diagnostic::{self as diag, ErrorLine};
use crate::native_invocation::{Errno, ProcessView};
use crate::startup_path::{self, Link, Lookup};

verus! {

pub enum Error<E> {
    Executable(i32),
    Callback(E),
    LauncherOperand,
    InvalidName,
}

// The public entry creates an empty collection; later prepared calls retain
// their actual shared file owners on this same Tool representation.
use crate::public_exec::CommandTool as Tool;

use crate::path_coordinates::{name_bytes,parent_bytes,file_name,parent};

impl UnixName for Vec<u8> {
    closed spec fn named(path:Seq<u8>) -> bool { name_bytes(path) is Some }
    fn has_name(path:&[u8]) -> bool {
        file_name(path).is_some()
    }
}

impl Location for Vec<u8> {
    open spec fn base(&self) -> Seq<u8> {
        match (parent_bytes(self@),name_bytes(self@)) {
            (Some(parent),Some(_)) => parent,
            _ => self@,
        }
    }
    open spec fn name(&self) -> Option<Seq<u8>> { name_bytes(self@) }
    fn directory(&self) -> &[u8] {
        let bytes = self.as_slice();
        match file_name(bytes) {
            Some(_) => parent(bytes).unwrap_or(bytes),
            None => bytes,
        }
    }
    fn basename(&self) -> Option<&[u8]> {
        file_name(self.as_slice())
    }
}

pub(crate) open spec fn view_name(name: Option<&[u8]>) -> Option<Seq<u8>> {
    match name { Some(bytes) => Some(bytes@), None => None }
}

pub type Invocation = command_words::Mode<&'static [u8]>;

type Launch = (Option<Vec<u8>>, LauncherArgs<Vec<u8>>);

pub open spec fn split(words: Seq<Vec<u8>>, argv0: Option<Vec<u8>>, args: Seq<Vec<u8>>) -> bool {
    match argv0 { Some(first) => words == seq![first] + args, None => words.len() == 0 && args.len() == 0 }
}

spec fn observed(log:Seq<Lookup<i32>>, target:Seq<u8>) -> bool {
    &&& log.len() > 0
    &&& startup_path::resolution(log,b"/proc/self/exe"@,target,log.last().2)
}

fn executable<R:ReadLink,E>(kernel:R, log:&mut Ghost<Seq<Lookup<i32>>>)
    -> (r:Result<Vec<u8>,Error<E>>)
    requires old(log)@.len() == 0, !(kernel.errno_state() is Pending), R::installed_path(kernel.frame()).len() < isize::MAX,
    ensures observed(final(log)@,R::installed_path(kernel.frame())), match final(log)@.last().2 {
        Err(e) => r == Err(Error::Executable(e)),
        Ok(bytes) => r matches Ok(path) && path@ == bytes@,
    },
{
    let mut io = begin_lookup(kernel);
    let result = startup_path::installed_executable(&mut io);
    *log = Ghost(io.log());
    match result {
        Ok(bytes) => Ok(bytes),
        Err(e) => Err(Error::Executable(e)),
    }
}

spec fn resolved<E>(
    mode: Invocation, words: Seq<Vec<u8>>, target:Seq<u8>, log:Seq<Lookup<i32>>, result: Result<Launch,Error<E>>,
) -> bool {
    match mode {
        Invocation::Standalone(_) => observed(log,target) && match log.last().2 {
            Err(e) => result == Err(Error::Executable(e)),
            Ok(bytes) => result matches Ok((argv0, launch)) && launch.path@ == bytes@
                && launch.options.len() == 0 && split(words, argv0, launch.arguments@),
        },
        Invocation::Launcher => log.len() == 0 && match result {
            Ok((argv0, launch)) => {
                let path = launch.path@;
                    &&& path.len() > 0 && path[0] == b'/' && Vec::<u8>::named(path)
                &&& exists|word:Vec<u8>| #[trigger] word@ == path && split(words, argv0, launch.options@ + seq![word] + launch.arguments@)
                &&& forall|i:int| 0 <= i < launch.options.len()
                    ==> command_words::launcher_option(#[trigger] launch.options@[i]@)
            },
            Err(error) => error == Error::LauncherOperand && {
                let args = if words.len() == 0 { words } else { words.skip(1) };
                forall|i:int| #[trigger] command_words::first_operand(args,i)
                    ==> args[i].len() == 0 || args[i]@[0] != b'/' || !Vec::<u8>::named(args[i]@)
            },
        },
    }
}

spec fn named_tool<E>(
    location: &Vec<u8>, explicit: Option<Seq<u8>>, argv0: Option<Vec<u8>>, options: Seq<Vec<u8>>, args: Seq<Vec<u8>>,
    result: Result<Tool, Error<E>>,
) -> bool {
    let name = if explicit is Some { explicit } else { location.name() };
    match name {
        None => result == Err(Error::InvalidName),
        Some(name) => result matches Ok(tool)
            && tool.name@ == name && tool.args@ == args && tool.launcher_options@ == options
            && tool.argv0@ == match argv0 { Some(word) => word@, None => name }
            && tool.installed@ == command_words::installed(location.base(), name)
            && tool.vendor@ == command_words::vendor_path(location.base(), name)
            && tool.inputs.0.len() == 0,
    }
}

fn invalid_name<E>() -> (error: Error<E>) ensures error == Error::InvalidName { Error::InvalidName }

fn bad_launcher<E>() -> (error: Error<E>) ensures error == Error::LauncherOperand { Error::LauncherOperand }

impl Tool {
    fn new<E>(
        executable: &Vec<u8>, name: Option<&'static [u8]>, argv0: Option<Vec<u8>>,
        launcher_options: Vec<Vec<u8>>, args: Vec<Vec<u8>>,
    ) -> (result: Result<Self,Error<E>>)
        ensures named_tool(executable, view_name(name), argv0, launcher_options@, args@, result),
    {
        match command_words::tool_names(executable, name, argv0) {
            Some(names) => Ok(Self {
                name: crate::exec_runtime::copy_word(names.name),
                args,
                launcher_options,
                argv0: names.argv0,
                installed: names.installed,
                vendor: names.vendor,
                inputs: crate::staged::Owners(Vec::new()),
            }),
            None => Err(invalid_name()),
        }
    }
}

pub(crate) trait Runtime<E>: Sized {
    spec fn target(&self) -> Seq<u8>;
    type Reader: ReadLink;
    fn reader(&self) -> (io:Self::Reader)
        ensures !(io.errno_state() is Pending), Self::Reader::installed_path(io.frame()) == self.target(),
            self.target().len() < isize::MAX;
    // Each lock samples the current process. The callback is free to
    // replace or close the earlier stderr and to change signal policy.
    type Actor: diag::Actor<Stderr: ErrorLine<Error<E>>>;
    spec fn locks(&self) -> Seq<Self::Actor>;
    fn at_lock(&mut self) -> (actor:Self::Actor)
        ensures final(self).target() == old(self).target(),
            final(self).locks() == old(self).locks().push(actor);
}

// Each lookup samples the runtime through the named /proc/self/exe contract.
struct LaunchLookup<'a,I,E> {
    io: &'a I,
    log: Ghost<Seq<Lookup<i32>>>,
    error_type: Ghost<Option<E>>,
}

impl<I: Runtime<E>, E> LaunchSource for LaunchLookup<'_,I,E> {
    type Path = Vec<u8>;
    type Error = Error<E>;

    closed spec fn spelling(path: Vec<u8>) -> Seq<u8> { path@ }

    closed spec fn lookup_receipt(&self, after: &Self, reply: Result<Vec<u8>,Error<E>>) -> bool {
        after.io == self.io && observed(after.log@, self.io.target()) && match after.log@.last().2 {
            Err(error) => reply == Err(Error::Executable(error)),
            Ok(path) => reply matches Ok(word) && word@ == path@,
        }
    }

    fn executable(&mut self) -> (r: Result<Vec<u8>,Error<E>>) {
        let mut log = Ghost(Seq::empty());
        let result = executable(self.io.reader(), &mut log);
        self.log = log;
        result
    }

    fn path(word: Vec<u8>) -> Vec<u8> { word }
}

type Line<K,E> = (Seq<u8>,Error<E>,K,WriteResult);

spec fn reported<K:diag::Actor,E>(before:&K,line:Line<K,E>,label:Seq<u8>,error:Error<E>) -> bool
    where K::Stderr: ErrorLine<Error<E>>,
{
    let text = K::Stderr::lossy_label(label) + b" wrapper: error: "@ + K::Stderr::display(error) + b"\n"@;
    &&& line.0 == label && line.1 == error
    &&& diag::actor_frame(before,&line.2)
    &&& diag::actor_message(before,&line.2,text,line.3)
}

fn report_line<K:diag::Actor,E>(mut actor:K,label:&[u8],error:Error<E>) -> (line:Ghost<Line<K,E>>)
    where K::Stderr: ErrorLine<Error<E>>,
    ensures reported(&actor,line@,label@,error),
{
    let io = actor.stderr_mut();
    let prefix = b" wrapper: error: ";
    let parts = io.line_fragments(Some(label),prefix,&error);
    let reply = diag::write_fragments(io,parts.as_slice());
    Ghost((label@,error,actor,reply))
}

spec fn diagnostic_label(invocation: Invocation, launcher: Option<Vec<u8>>) -> Seq<u8> {
    let basename = match launcher { Some(path) => path.name(), None => None };
    command_words::label(invocation.explicit(),basename)
}

struct Startup<I> {
    invocation: Invocation,
    launcher: Option<Vec<u8>>,
    io: I,
}

impl<I> Startup<I> {
    fn resolve_startup<E>(&self, original: Vec<Vec<u8>>,log:&mut Ghost<Seq<Lookup<i32>>>) -> (result: Result<Launch,Error<E>>)
        where I: Runtime<E>,
        requires old(log)@.len() == 0,
        ensures resolved(self.invocation,original@,self.io.target(),final(log)@,result),
    {
        let (argv0, args) = command_words::capture(original.into_iter());
        proof {
            let words = original@;
            assert(args@ =~= if words.len() == 0 { words } else { words.skip(1) });
        }
        let mut lookup = LaunchLookup { io: &self.io, log: *log, error_type: Ghost(None::<E>) };
        let result = command_words::launch(self.invocation, args, &mut lookup);
        *log = lookup.log;
        match result {
            Ok(launch) => Ok((argv0, launch)),
            Err(LaunchError::Executable(error)) => Err(error),
            Err(LaunchError::LauncherOperand) => Err(bad_launcher()),
        }
    }

    fn prepare_tool<E>(&mut self, (argv0, launch): Launch) -> (result: Result<Tool,Error<E>>)
        ensures named_tool(&launch.path, view_name(old(self).invocation.explicit()), argv0, launch.options@, launch.arguments@, result),
            final(self).launcher == if old(self).invocation is Launcher { Some(launch.path) } else { old(self).launcher },
            final(self).invocation == old(self).invocation,
            final(self).io == old(self).io,
    {
        let result = Tool::new(&launch.path,self.invocation.name(),argv0,launch.options,launch.arguments);
        command_words::remember_launcher(self.invocation,&mut self.launcher,launch.path);
        result
    }

    fn invoke_wrapper<C,E>(wrapper: C, tool: Tool) -> (result: Result<i32,Error<E>>)
        where C: FnOnce(Tool) -> Result<i32,Error<E>>,
        requires wrapper.requires((tool,)),
        ensures wrapper.ensures((tool,), result),
    {
        wrapper(tool)
    }

    fn report_startup<E>(&mut self, error: Error<E>) -> (line:Ghost<Line<I::Actor,E>>)
        where I: Runtime<E>,
        ensures final(self).invocation==old(self).invocation, final(self).launcher==old(self).launcher,
            final(self).io.target()==old(self).io.target(),
            final(self).io.locks()==old(self).io.locks().push(final(self).io.locks().last()),
            reported(&final(self).io.locks().last(),line@,diagnostic_label(old(self).invocation,old(self).launcher),error),
    {
        let label = command_words::diagnostic_label(self.invocation,self.launcher.as_ref());
        report_line(self.io.at_lock(),label,error)
    }
}


type Events<C,E> = Seq<entry::Event<Launch,Tool,C,Error<E>>>;
type Frame<K> = (Invocation, Seq<Vec<u8>>, Seq<u8>, Seq<K>);

spec fn launcher_path<E>(mode: Invocation, launch: Option<Launch>) -> Option<Vec<u8>> {
    match (mode, launch) { (Invocation::Launcher, Some((_,launch))) => Some(launch.path), _ => None }
}

spec fn trace_launcher<C: FnOnce(Tool) -> Result<i32,Error<E>>, E>(mode: Invocation, events: Events<C,E>) -> Option<Vec<u8>> {
    if events.len() < 2 { None } else {
        match events[1] {
            entry::Event::Prepared(launch, _) => launcher_path::<E>(mode, Some(launch)),
            _ => None,
        }
    }
}

spec fn valid_event<K,C: FnOnce(Tool) -> Result<i32,Error<E>>, E>(
    frame: Frame<K>, log:Seq<Lookup<i32>>, event: entry::Event<Launch,Tool,C,Error<E>>,
) -> bool {
    let (invocation, words, target, _) = frame;
    match event {
        entry::Event::Resolved(result) => resolved(invocation,words,target,log,result),
        entry::Event::Prepared((argv0, launch), result) =>
            named_tool(&launch.path, view_name(invocation.explicit()), argv0, launch.options@, launch.arguments@, result),
        entry::Event::Called(_, _, _) => true,
        entry::Event::Reported(_) => true,
    }
}

spec fn diagnostic<C:FnOnce(Tool) -> Result<i32,Error<E>>,E,K:diag::Actor>(
    frame:Frame<K>, events:Events<C,E>, locks:Seq<K>, line:Option<Line<K,E>>,
) -> bool
    where K::Stderr: ErrorLine<Error<E>>,
{
    if events.len() > 0 && events.last() is Reported {
        &&& locks == frame.3.push(locks.last())
        &&& line matches Some(attempt) &&
            reported(&locks.last(),attempt,diagnostic_label(frame.0,trace_launcher(frame.0,events)),events.last()->Reported_0)
    } else { line is None && locks == frame.3 }
}

#[verifier::reject_recursive_types(E)]
struct Checked<I: Runtime<E>, C: FnOnce(Tool) -> Result<i32,Error<E>>, E> {
    startup: Startup<I>,
    initial_locks: Ghost<Seq<I::Actor>>,
    initial_words: Ghost<Seq<Vec<u8>>>,
    original: Option<Vec<Vec<u8>>>,
    log: Ghost<Seq<Lookup<i32>>>,
    line: Ghost<Option<Line<I::Actor,E>>>,
    events: Ghost<Events<C,E>>,
}

impl<I: Runtime<E>, C: FnOnce(Tool) -> Result<i32,Error<E>>, E> entry::Startup<C> for Checked<I,C,E> {
    type Launch = crate::library_entry::Launch;
    type Tool = Tool;
    type Error = Error<E>;
    type Frame = Frame<I::Actor>;

    closed spec fn ready(&self) -> bool {
        &&& forall|i:int| 0 <= i < self.events@.len() ==> valid_event(self.frame(),self.log@, #[trigger] self.events@[i])
        &&& self.events@.len() == 0 ==> self.log@.len() == 0
        &&& self.events@.len() == 0 ==> (self.original matches Some(words) && words@ == self.initial_words@)
        &&& diagnostic(self.frame(),self.events@,self.startup.io.locks(),self.line@)
        &&& self.startup.launcher == trace_launcher(self.startup.invocation,self.events@)
        &&& self.events@.len() <= 4
        &&& self.events@.len() > 0 ==> self.events@[0] is Resolved
        &&& self.events@.len() > 1 && (self.events@[0] matches entry::Event::Resolved(Ok(_)))
            ==> self.events@[1] is Prepared
    }

    #[verifier::prophetic]
    closed spec fn callable(wrapper: C) -> bool { forall|tool: Tool| #[trigger] wrapper.requires((tool,)) }

    #[verifier::prophetic]
    closed spec fn called(wrapper: C, tool: Tool, result: Result<i32,Error<E>>) -> bool {
        wrapper.ensures((tool,), result)
    }

    closed spec fn events(&self) -> Events<C,E> { self.events@ }

    closed spec fn frame(&self) -> Frame<I::Actor> {
        (self.startup.invocation,self.initial_words@,self.startup.io.target(),self.initial_locks@)
    }

    fn resolve(&mut self) -> (result: Result<Launch,Error<E>>) {
        let result = self.startup.resolve_startup(self.original.take().unwrap(),&mut self.log);
        self.events = Ghost(self.events@.push(entry::Event::Resolved(result)));
        result
    }

    fn prepare(&mut self, launch: Launch) -> (result: Result<Tool,Error<E>>) {
        let result = self.startup.prepare_tool(launch);
        self.events = Ghost(self.events@.push(entry::Event::Prepared(launch,result)));
        result
    }

    fn invoke(&mut self, wrapper: C, tool: Tool) -> (result: Result<i32,Error<E>>) {
        let result = Startup::<I>::invoke_wrapper(wrapper,tool);
        self.events = Ghost(self.events@.push(entry::Event::Called(tool,wrapper,result)));
        result
    }

    fn report(&mut self, error: Error<E>) {
        let line = self.startup.report_startup(error);
        self.line = Ghost(Some(line@));
        self.events = Ghost(self.events@.push(entry::Event::Reported(error)));
    }
}

type Outcome<C,E,K> = (u8,Ghost<(Events<C,E>,Seq<Lookup<i32>>,Seq<K>,Option<Line<K,E>>)>);

#[verifier::prophetic]
spec fn returned<C: FnOnce(Tool) -> Result<i32,Error<E>>,E,K:diag::Actor>(
    frame: Frame<K>, callback: C, output: Outcome<C,E,K>,
) -> bool
    where K::Stderr: ErrorLine<Error<E>>,
{
    let (events,log,locks,line) = output.1@;
    &&& entry::returned(events,callback,output.0)
    &&& forall|i:int| 0 <= i < events.len() ==> valid_event(frame,log,#[trigger] events[i])
    &&& events.len() > 2 ==> match events[2] {
        entry::Event::Called(tool,used,result) => used.ensures((tool,),result),
        _ => true,
    }
    &&& diagnostic(frame,events,locks,line)
}

fn checked_run<I: Runtime<E>,C: FnOnce(Tool) -> Result<i32,Error<E>>,E>(
    startup: Startup<I>, wrapper: C, original: Vec<Vec<u8>>,
) -> (output: Outcome<C,E,I::Actor>)
    requires startup.launcher is None, forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures returned((startup.invocation,original@,startup.io.target(),startup.io.locks()),wrapper,output),
{
    let mut checked = Checked { initial_locks: Ghost(startup.io.locks()), initial_words: Ghost(original@),
        original: Some(original), log:Ghost(Seq::empty()), line: Ghost(None), startup, events: Ghost(Seq::empty()) };
    let byte = entry::run(&mut checked,wrapper);
    (byte,Ghost((checked.events@,checked.log@,checked.startup.io.locks(),checked.line@)))
}

fn wrapper_main<M: Memory,I: Runtime<E>,C: FnOnce(Tool) -> Result<i32,Error<E>>,E>(
    invocation: Invocation, wrapper: C, io: I, saved: &Saved, memory: &M,
) -> (output: Outcome<C,E,I::Actor>)
    requires native_arguments::admitted(*saved,memory), forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures exists|words: Seq<Vec<u8>>| #[trigger] native_arguments::original(*saved,memory,words) &&
        returned((invocation,words,io.target(),io.locks()),wrapper,output),
{
    let startup = Startup { invocation, launcher: None, io };
    checked_run(startup,wrapper,native_arguments::copy(saved,memory))
}

// Once Rust's main startup reached its argument initializer, both ABI
// variants use the process-supplied coordinates, irrespective of an earlier
// GNU constructor store. The callback can itself change external state.
fn main_after_arguments<M: Memory,I: Runtime<E>,C: FnOnce(Tool) -> Result<i32,Error<E>>,E>(
    invocation: Invocation, wrapper: C, io: I, memory: &M, mut prior: Saved, argc: isize, argv: usize,
) -> (output: Outcome<C,E,I::Actor>)
    requires native_arguments::admitted(Saved { argc, argv },memory),
        forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures exists|words: Seq<Vec<u8>>| #[trigger] native_arguments::original(Saved { argc, argv },memory,words) &&
        returned((invocation,words,io.target(),io.locks()),wrapper,output),
{
    prior.rust_init(argc,argv);
    wrapper_main(invocation,wrapper,io,&prior,memory)
}

} // verus!
