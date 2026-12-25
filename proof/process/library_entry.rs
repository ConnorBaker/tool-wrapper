//! The library entry, interpreting Unix boundary values as their bytes.

use crate::{
    command_words::{self, LauncherArgs},
    entry::{self, Invocation, Report},
};
use std::io;
use std::path::PathBuf;
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

use crate::arguments::sampled_words;
use crate::diagnostic;
use crate::diagnostic_exit::WriteResult;
use crate::native_arguments::{self, Memory, Saved, byte_words};
use crate::native_diagnostic::{self as diag, WriteLine};
use crate::startup_path;
use crate::std_command::errno;
use crate::std_path::path_bytes;

verus! {

pub enum Error {
    Executable(i32),
    Callback(io::Error),
    LauncherOperand,
    InvalidName,
}

use crate::tool::Tool;

use crate::path_coordinates::name_bytes;

pub(crate) open spec fn view_name(name: Option<&[u8]>) -> Option<Seq<u8>> {
    match name { Some(bytes) => Some(bytes@), None => None }
}

pub(super) fn os(error:io::Error) -> (e:Error)
    requires errno(&error) is Some,
    ensures e == Error::Executable(errno(&error).unwrap()),
{
    Error::Executable(error.raw_os_error().unwrap())
}

pub(super) fn invalid_name() -> (e:Error)
    ensures e == Error::InvalidName,
{ Error::InvalidName }

pub(super) fn missing_operand() -> (e:Error)
    ensures e == Error::LauncherOperand,
{ Error::LauncherOperand }

// The argument cursor and, for standalone programs, the entire readlink
// observation determine what the adapter may receive.
pub(super) enum Source {
    Standalone(io::Result<PathBuf>),
    Launcher(Option<LauncherArgs>),
}

pub(super) type Inputs = (Option<Vec<u8>>,Vec<Vec<u8>>,Source);

pub(super) open spec fn explicit(mode:Invocation) -> Option<Seq<u8>> {
    match mode { Invocation::Standalone(Some(name)) => Some(name.spec_bytes()), _ => None }
}

pub(super) open spec fn named(path:&PathBuf, explicit:Option<Seq<u8>>, first:Option<Vec<u8>>,
    options:Seq<Vec<u8>>, args:Seq<Vec<u8>>, result:Result<Tool,Error>) -> bool {
    &&& crate::tool::named(path_bytes(path),explicit,first,options,args,result.ok())
    &&& result matches Err(error) ==> error == Error::InvalidName
}

pub(super) open spec fn prepared(mode:Invocation, inputs:Inputs, output:(Option<PathBuf>,Result<Tool,Error>)) -> bool {
    let (first,args,source) = inputs;
    let (launcher,result) = output;
    let words = sampled_words();
    &&& match first { Some(head) => words == seq![head@] + byte_words(args@),
        None => words.len()==0 && args.len()==0 }
    &&& match source {
        Source::Standalone(reply) => {
            &&& mode is Standalone && launcher is None && startup_path::witnessed(reply)
            &&& match reply {
                Err(error) => result == Err(Error::Executable(errno(&error).unwrap())),
                Ok(path) => named(&path,explicit(mode),first,Seq::empty(),args@,result),
            }
        },
        Source::Launcher(parts) => {
            &&& mode is Launcher && command_words::launcher_arguments(byte_words(args@),parts)
            &&& match parts {
                None => launcher is None && result == Err(Error::LauncherOperand),
                Some(l) => launcher == Some(l.path) && named(&l.path,None,first,l.options@,l.arguments@,result),
            }
        },
    }
}

pub(crate) trait Runtime: Sized {
    spec fn target(&self) -> Seq<u8>;

    // Each lock samples the current process. The callback is free to
    // replace or close the earlier stderr and to change signal policy.
    type Actor: diag::Actor<Stderr: WriteLine<Error>>;
    spec fn locks(&self) -> Seq<Self::Actor>;
    fn at_lock(&mut self) -> (actor:Self::Actor)
        ensures final(self).target() == old(self).target(),
            final(self).locks() == old(self).locks().push(actor);
}

type Line<K> = (Seq<u8>,Error,K,WriteResult);

spec fn reported<K:diag::Actor>(before:&K,line:Line<K>,label:Seq<u8>,error:Error) -> bool
    where K::Stderr: WriteLine<Error>,
{
    let text = diag::line_text::<K::Stderr,_>(diagnostic::Line::Startup(label,error));
    &&& line.0 == label && line.1 == error
    &&& diag::actor_frame(before,&line.2)
    &&& diag::actor_message(before,&line.2,text,line.3)
}

fn report_line<K:diag::Actor>(mut actor:K,label:&[u8],error:Error) -> (line:Ghost<Line<K>>)
    where K::Stderr: WriteLine<Error>,
    ensures reported(&actor,line@,label@,error),
{
    let io = actor.stderr_mut();
    let reply = io.write_line(diagnostic::Line::Startup(label,&error));
    Ghost((label@,error,actor,reply))
}

pub(super) open spec fn diagnostic_label(invocation: Invocation, launcher: Option<PathBuf>) -> Seq<u8> {
    let basename = match launcher { Some(path) => name_bytes(path_bytes(&path)), None => None };
    match basename {
        Some(name) => name,
        None => explicit(invocation).unwrap_or(b"tool"@),
    }
}

struct Diagnostic<I:Runtime> {
    io:I,
    mode:Invocation,
    launcher:Option<PathBuf>,
    line:Ghost<Option<Line<I::Actor>>>,
}

impl<I:Runtime> Report<Error> for Diagnostic<I> {
    closed spec fn ready(&self) -> bool { self.line@ is None }

    closed spec fn reported(&self,after:&Self,error:Error) -> bool {
        &&& after.mode == self.mode && after.launcher == self.launcher
        &&& after.io.target() == self.io.target()
        &&& after.io.locks() == self.io.locks().push(after.io.locks().last())
        &&& after.line@ matches Some(l) && reported(&after.io.locks().last(),l,diagnostic_label(self.mode,self.launcher),error)
    }

    fn report(&mut self,error:Error) {
        let label = entry::label(self.mode,&self.launcher);
        let line = report_line(self.io.at_lock(),label,error);
        self.line = Ghost(Some(line@));
    }
}

type Outcome<I> = (u8,Ghost<(Inputs,Result<Tool,Error>,Result<i32,Error>,Diagnostic<I>)>);

#[verifier::prophetic]
spec fn returned<I:Runtime,C: FnOnce(Tool) -> Result<i32,Error>>(
    mode:Invocation, io:I, callback:C, output:Outcome<I>,
) -> bool {
    let (inputs,tool,reply,done) = output.1@;
    let initial = Diagnostic { io,mode,launcher:done.launcher,line:Ghost(None) };
    &&& prepared(mode,inputs,(done.launcher,tool))
    &&& match tool {
        Ok(t) => callback.ensures((t,),reply),
        Err(e) => reply == Err(e),
    }
    &&& match reply {
        Ok(code) => done == initial && output.0 == code as u8,
        Err(e) => initial.reported(&done,e) && output.0 == 1,
    }
}

fn wrapper_main<M: Memory,I: Runtime,C: FnOnce(Tool) -> Result<i32,Error>>(
    invocation: Invocation, wrapper: C, io: I, saved: &Saved, memory: &M,
) -> (output: Outcome<I>)
    requires native_arguments::original(*saved,memory,sampled_words()), invocation is Standalone ==> io.target() == startup_path::target(), forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures returned(invocation,io,wrapper,output),
{
    let mut inputs = Ghost(arbitrary());
    let (launcher,tool) = entry::prepare(invocation,&mut inputs);
    let mut diagnostic = Diagnostic {mode:invocation,launcher,io,line:Ghost(None)};
    let mut result = Ghost(arbitrary());
    let byte = entry::run_status(&mut diagnostic,tool,wrapper,&mut result);
    (byte,Ghost((inputs@,tool,result@,diagnostic)))
}

// Once Rust's main startup reached its argument initializer, both ABI
// variants use the process-supplied coordinates, irrespective of an earlier
// GNU constructor store. The callback can itself change external state.
fn main_after_arguments<M: Memory,I: Runtime,C: FnOnce(Tool) -> Result<i32,Error>>(
    invocation: Invocation, wrapper: C, io: I, memory: &M, mut prior: Saved, argc: isize, argv: usize,
) -> (output: Outcome<I>)
    requires native_arguments::original(Saved { argc, argv },memory,sampled_words()), invocation is Standalone ==> io.target() == startup_path::target(),
        forall|tool: Tool| #[trigger] wrapper.requires((tool,)),
    ensures returned(invocation,io,wrapper,output),
{
    prior.rust_init(argc,argv);
    wrapper_main(invocation,wrapper,io,&prior,memory)
}

} // verus!
