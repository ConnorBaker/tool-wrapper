//! The library entry, interpreting Unix boundary values as their bytes.

use crate::{
    command_words::{self, LauncherArgs, Location, UnixName},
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

// Rust supplies the Unix path views. The wrapper decides which view is
// observable, including the directory fallback when a name is absent.
pub(crate) trait Path: Sized {
    spec fn bytes(&self) -> Seq<u8>;
    spec fn parts(bytes:Seq<u8>) -> (Option<Seq<u8>>,Option<Seq<u8>>);
    fn from_word(word: Vec<u8>) -> (path: Self)
        ensures path.bytes() == word@;
    fn raw(&self) -> (s:&[u8]) ensures s@ == self.bytes();
    fn file_name(path:&[u8]) -> (name:Option<&[u8]>)
        ensures view_name(name) == Self::parts(path@).1;
    fn parent(path:&[u8]) -> (base:Option<&[u8]>)
        ensures view_name(base) == Self::parts(path@).0;
}

impl<P:Path> UnixName for P {
    closed spec fn named(path:Seq<u8>) -> bool { P::parts(path).1 is Some }
    fn has_name(path:&[u8]) -> bool {
        include!(concat!(env!("LIBRARY_ENTRY"), "/has-name.rs"))
    }
}

impl<P:Path> Location for P {
    closed spec fn base(&self) -> Seq<u8> {
        match P::parts(self.bytes()) {
            (Some(parent),Some(_)) => parent,
            _ => self.bytes(),
        }
    }
    closed spec fn name(&self) -> Option<Seq<u8>> { P::parts(self.bytes()).1 }
    fn directory(&self) -> &[u8] {
        include!(concat!(env!("LIBRARY_ENTRY"), "/directory.rs"))
    }
    fn basename(&self) -> Option<&[u8]> {
        include!(concat!(env!("LIBRARY_ENTRY"), "/basename.rs"))
    }
}

pub(crate) open spec fn view_name(name: Option<&[u8]>) -> Option<Seq<u8>> {
    match name { Some(bytes) => Some(bytes@), None => None }
}

#[derive(Clone, Copy)]
pub enum Invocation {
    Standalone(Option<&'static [u8]>),
    Launcher,
}

impl Invocation {
    pub open spec fn explicit(&self) -> Option<Seq<u8>> {
        match *self { Self::Standalone(Some(name)) => Some(name@), _ => None }
    }

    fn name(self) -> (name: Option<&'static [u8]>)
        ensures view_name(name) == self.explicit(),
    {
        include!(concat!(env!("LIBRARY_ENTRY"), "/name.rs"))
    }
}

type Launch<P> = (Option<Vec<u8>>, LauncherArgs<P>);

pub open spec fn split(words: Seq<Vec<u8>>, argv0: Option<Vec<u8>>, args: Seq<Vec<u8>>) -> bool {
    match argv0 { Some(first) => words == seq![first] + args, None => words.len() == 0 && args.len() == 0 }
}

spec fn observed(log:Seq<Lookup<i32>>, target:Seq<u8>) -> bool {
    &&& log.len() > 0
    &&& startup_path::resolution(log,b"/proc/self/exe"@,target,log.last().2)
}

fn executable<P:Path,R:ReadLink,E>(kernel:R, log:&mut Ghost<Seq<Lookup<i32>>>)
    -> (r:Result<P,Error<E>>)
    requires old(log)@.len() == 0, !(kernel.errno_state() is Pending), R::installed_path(kernel.frame()).len() < isize::MAX,
    ensures observed(final(log)@,R::installed_path(kernel.frame())), match final(log)@.last().2 {
        Err(e) => r == Err(Error::Executable(e)),
        Ok(bytes) => r matches Ok(path) && path.bytes() == bytes@,
    },
{
    let mut io = begin_lookup(kernel);
    let result = startup_path::installed_executable(&mut io);
    *log = Ghost(io.log());
    match result {
        Ok(bytes) => Ok(P::from_word(bytes)),
        Err(e) => Err(Error::Executable(e)),
    }
}

spec fn resolved<P: Path,E>(
    mode: Invocation, words: Seq<Vec<u8>>, target:Seq<u8>, log:Seq<Lookup<i32>>, result: Result<Launch<P>,Error<E>>,
) -> bool {
    match mode {
        Invocation::Standalone(_) => observed(log,target) && match log.last().2 {
            Err(e) => result == Err(Error::Executable(e)),
            Ok(bytes) => result matches Ok((argv0, launch)) && launch.path.bytes() == bytes@
                && launch.options.len() == 0 && split(words, argv0, launch.arguments@),
        },
        Invocation::Launcher => log.len() == 0 && match result {
            Ok((argv0, launch)) => {
                let path = launch.path.bytes();
                    &&& path.len() > 0 && path[0] == b'/' && P::named(path)
                &&& exists|word:Vec<u8>| #[trigger] word@ == path && split(words, argv0, launch.options@ + seq![word] + launch.arguments@)
                &&& forall|i:int| 0 <= i < launch.options.len()
                    ==> command_words::launcher_option(#[trigger] launch.options@[i]@)
            },
            Err(error) => error == Error::LauncherOperand && {
                let args = if words.len() == 0 { words } else { words.skip(1) };
                forall|i:int| #[trigger] command_words::first_operand(args,i)
                    ==> args[i].len() == 0 || args[i]@[0] != b'/' || !P::named(args[i]@)
            },
        },
    }
}

spec fn named_tool<P: Path,E>(
    location: &P, explicit: Option<Seq<u8>>, argv0: Option<Vec<u8>>, options: Seq<Vec<u8>>, args: Seq<Vec<u8>>,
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
    fn new<P: Path,E>(
        executable: &P, name: Option<&'static [u8]>, argv0: Option<Vec<u8>>,
        launcher_options: Vec<Vec<u8>>, args: Vec<Vec<u8>>,
    ) -> (result: Result<Self,Error<E>>)
        ensures named_tool(executable, view_name(name), argv0, launcher_options@, args@, result),
    {
        include!(concat!(env!("LIBRARY_ENTRY"), "/tool.rs"))
    }
}

fn read_launcher<P: Path,E>(args: Vec<Vec<u8>>) -> (result: Result<LauncherArgs<P>,Error<E>>)
    ensures match result {
        Ok(launch) => {
            let path = launch.path.bytes();
            &&& exists|word:Vec<u8>| #[trigger] word@ == path && args@ == launch.options@ + seq![word] + launch.arguments@
            &&& path.len() > 0 && path[0] == b'/' && P::named(path)
            &&& forall|i:int| 0 <= i < launch.options.len()
                ==> command_words::launcher_option(#[trigger] launch.options@[i]@)
        },
        Err(error) => error == Error::LauncherOperand &&
            forall|i:int| #[trigger] command_words::first_operand(args@,i)
                ==> args@[i].len() == 0 || args@[i]@[0] != b'/' || !P::named(args@[i]@),
    },
{
    include!(concat!(env!("LIBRARY_ENTRY"), "/launcher.rs"))
}

pub(crate) trait Runtime<P: Path,E>: Sized {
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
    let prefix:&[u8] = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/startup_text.rs"));
    let parts = io.line_fragments(Some(label),prefix,&error);
    let reply = diag::write_fragments(io,parts.as_slice());
    Ghost((label@,error,actor,reply))
}

spec fn diagnostic_label<P: Path>(invocation: Invocation, launcher: Option<P>) -> Seq<u8> {
    let basename = match launcher { Some(path) => path.name(), None => None };
    match basename {
        Some(name) => name,
        None => match invocation.explicit() { Some(name) => name, None => (b"tool")@ },
    }
}

struct Startup<I,P> {
    invocation: Invocation,
    launcher: Option<P>,
    io: I,
}

impl<I,P> Startup<I,P> {
    fn resolve_startup<E>(&self, original: Vec<Vec<u8>>,log:&mut Ghost<Seq<Lookup<i32>>>) -> (result: Result<Launch<P>,Error<E>>)
        where I: Runtime<P,E>, P: Path,
        requires old(log)@.len() == 0,
        ensures resolved(self.invocation,original@,self.io.target(),final(log)@,result),
    {
        include!(concat!(env!("LIBRARY_ENTRY"), "/resolve.rs"))
    }

    fn prepare_tool<E>(&mut self, (argv0, launch): Launch<P>) -> (result: Result<Tool,Error<E>>)
        where P: Path,
        ensures named_tool(&launch.path, old(self).invocation.explicit(), argv0, launch.options@, launch.arguments@, result),
            final(self).launcher == if old(self).invocation is Launcher { Some(launch.path) } else { old(self).launcher },
            final(self).invocation == old(self).invocation,
            final(self).io == old(self).io,
    {
        include!(concat!(env!("LIBRARY_ENTRY"), "/prepare.rs"))
    }

    fn invoke_wrapper<C,E>(wrapper: C, tool: Tool) -> (result: Result<i32,Error<E>>)
        where C: FnOnce(Tool) -> Result<i32,Error<E>>,
        requires wrapper.requires((tool,)),
        ensures wrapper.ensures((tool,), result),
    {
        include!(concat!(env!("LIBRARY_ENTRY"), "/invoke.rs"))
    }

    fn report_startup<E>(&mut self, error: Error<E>) -> (line:Ghost<Line<I::Actor,E>>)
        where I: Runtime<P,E>, P: Path,
        ensures final(self).invocation==old(self).invocation, final(self).launcher==old(self).launcher,
            final(self).io.target()==old(self).io.target(),
            final(self).io.locks()==old(self).io.locks().push(final(self).io.locks().last()),
            reported(&final(self).io.locks().last(),line@,diagnostic_label(old(self).invocation,old(self).launcher),error),
    {
        include!(concat!(env!("LIBRARY_ENTRY"), "/report.rs"))
    }
}


type Events<P,C,E> = Seq<entry::Event<Launch<P>,Tool,C,Error<E>>>;
type Frame<K> = (Invocation, Seq<Vec<u8>>, Seq<u8>, Seq<K>);

spec fn launcher_path<P,E>(mode: Invocation, launch: Option<Launch<P>>) -> Option<P> {
    match (mode, launch) { (Invocation::Launcher, Some((_,launch))) => Some(launch.path), _ => None }
}

spec fn trace_launcher<P, C: FnOnce(Tool) -> Result<i32,Error<E>>, E>(mode: Invocation, events: Events<P,C,E>) -> Option<P> {
    if events.len() < 2 { None } else {
        match events[1] {
            entry::Event::Prepared(launch, _) => launcher_path::<P,E>(mode, Some(launch)),
            _ => None,
        }
    }
}

spec fn valid_event<K,P: Path, C: FnOnce(Tool) -> Result<i32,Error<E>>, E>(
    frame: Frame<K>, log:Seq<Lookup<i32>>, event: entry::Event<Launch<P>,Tool,C,Error<E>>,
) -> bool {
    let (invocation, words, target, _) = frame;
    match event {
        entry::Event::Resolved(result) => resolved(invocation,words,target,log,result),
        entry::Event::Prepared((argv0, launch), result) =>
            named_tool(&launch.path, invocation.explicit(), argv0, launch.options@, launch.arguments@, result),
        entry::Event::Called(_, _, _) => true,
        entry::Event::Reported(_) => true,
    }
}

spec fn diagnostic<P:Path,C:FnOnce(Tool) -> Result<i32,Error<E>>,E,K:diag::Actor>(
    frame:Frame<K>, events:Events<P,C,E>, locks:Seq<K>, line:Option<Line<K,E>>,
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
struct Checked<I: Runtime<P,E>, P: Path, C: FnOnce(Tool) -> Result<i32,Error<E>>, E> {
    startup: Startup<I,P>,
    initial_locks: Ghost<Seq<I::Actor>>,
    initial_words: Ghost<Seq<Vec<u8>>>,
    original: Option<Vec<Vec<u8>>>,
    log: Ghost<Seq<Lookup<i32>>>,
    line: Ghost<Option<Line<I::Actor,E>>>,
    events: Ghost<Events<P,C,E>>,
}

impl<I: Runtime<P,E>, P: Path, C: FnOnce(Tool) -> Result<i32,Error<E>>, E> entry::Startup<C> for Checked<I,P,C,E> {
    type Launch = Launch<P>;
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

    closed spec fn events(&self) -> Events<P,C,E> { self.events@ }

    closed spec fn frame(&self) -> Frame<I::Actor> {
        (self.startup.invocation,self.initial_words@,self.startup.io.target(),self.initial_locks@)
    }

    fn resolve(&mut self) -> (result: Result<Launch<P>,Error<E>>) {
        let result = self.startup.resolve_startup(self.original.take().unwrap(),&mut self.log);
        self.events = Ghost(self.events@.push(entry::Event::Resolved(result)));
        result
    }

    fn prepare(&mut self, launch: Launch<P>) -> (result: Result<Tool,Error<E>>) {
        let result = self.startup.prepare_tool(launch);
        self.events = Ghost(self.events@.push(entry::Event::Prepared(launch,result)));
        result
    }

    fn invoke(&mut self, wrapper: C, tool: Tool) -> (result: Result<i32,Error<E>>) {
        let result = Startup::<I,P>::invoke_wrapper(wrapper,tool);
        self.events = Ghost(self.events@.push(entry::Event::Called(tool,wrapper,result)));
        result
    }

    fn report(&mut self, error: Error<E>) {
        let line = self.startup.report_startup(error);
        self.line = Ghost(Some(line@));
        self.events = Ghost(self.events@.push(entry::Event::Reported(error)));
    }
}

type Outcome<P,C,E,K> = (u8,Ghost<(Events<P,C,E>,Seq<Lookup<i32>>,Seq<K>,Option<Line<K,E>>)>);

#[verifier::prophetic]
spec fn returned<P: Path,C: FnOnce(Tool) -> Result<i32,Error<E>>,E,K:diag::Actor>(
    frame: Frame<K>, callback: C, output: Outcome<P,C,E,K>,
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

fn checked_run<I: Runtime<P,E>,P: Path,C: FnOnce(Tool) -> Result<i32,Error<E>>,E>(
    startup: Startup<I,P>, wrapper: C, original: Vec<Vec<u8>>,
) -> (output: Outcome<P,C,E,I::Actor>)
    requires startup.launcher is None, forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures returned((startup.invocation,original@,startup.io.target(),startup.io.locks()),wrapper,output),
{
    let mut checked = Checked { initial_locks: Ghost(startup.io.locks()), initial_words: Ghost(original@),
        original: Some(original), log:Ghost(Seq::empty()), line: Ghost(None), startup, events: Ghost(Seq::empty()) };
    let byte = entry::run(&mut checked,wrapper);
    (byte,Ghost((checked.events@,checked.log@,checked.startup.io.locks(),checked.line@)))
}

fn wrapper_main<M: Memory,I: Runtime<P,E>,P: Path,C: FnOnce(Tool) -> Result<i32,Error<E>>,E>(
    invocation: Invocation, wrapper: C, io: I, saved: &Saved, memory: &M,
) -> (output: Outcome<P,C,E,I::Actor>)
    requires native_arguments::admitted(*saved,memory), forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures exists|words: Seq<Vec<u8>>| #[trigger] native_arguments::original(*saved,memory,words) &&
        returned((invocation,words,io.target(),io.locks()),wrapper,output),
{
    include!(concat!(env!("LIBRARY_ENTRY"), "/wrapper.rs"))
}

// Once Rust's main startup reached its argument initializer, both ABI
// variants use the process-supplied coordinates, irrespective of an earlier
// GNU constructor store. The callback can itself change external state.
fn main_after_arguments<M: Memory,I: Runtime<P,E>,P: Path,C: FnOnce(Tool) -> Result<i32,Error<E>>,E>(
    invocation: Invocation, wrapper: C, io: I, memory: &M, mut prior: Saved, argc: isize, argv: usize,
) -> (output: Outcome<P,C,E,I::Actor>)
    requires native_arguments::admitted(Saved { argc, argv },memory),
        forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures exists|words: Seq<Vec<u8>>| #[trigger] native_arguments::original(Saved { argc, argv },memory,words) &&
        returned((invocation,words,io.target(),io.locks()),wrapper,output),
{
    prior.rust_init(argc,argv);
    wrapper_main(invocation,wrapper,io,&prior,memory)
}

} // verus!
