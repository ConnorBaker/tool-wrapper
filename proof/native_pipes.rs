//! Refine captured parent pipe ownership to the pinned Rust spawn path.

use vstd::prelude::*;

verus! {

struct FileDesc {
    slot: i32,
    object: Ghost<int>,
    writer: bool,
}

enum Stdio {
    Inherit,
    Null,
    MakePipe,
    Fd(FileDesc),
    StaticFd(FileDesc),
}

enum ChildStdio {
    Inherit,
    Explicit(i32),
    Owned(FileDesc),
}

struct StdioPipes {
    stdin: Option<FileDesc>,
    stdout: Option<FileDesc>,
    stderr: Option<FileDesc>,
}

struct ChildPipes {
    stdin: ChildStdio,
    stdout: ChildStdio,
    stderr: ChildStdio,
}

struct Command {
    stdin: Option<Stdio>,
    stdout: Option<Stdio>,
    stderr: Option<Stdio>,
}

struct Process {
    pid: i32,
}

struct Endpoint {
    inner: FileDesc,
}

struct Child {
    handle: Process,
    stdin: Option<Endpoint>,
    stdout: Option<Endpoint>,
    stderr: Option<Endpoint>,
}

struct LinuxChild<M> {
    handle: Child,
    watched: M,
    unrestored_stop: bool,
}

spec fn new_pair(reader: FileDesc, writer: FileDesc) -> bool {
    &&& reader.object@ == writer.object@
    &&& reader.slot >= 0 && writer.slot >= 0 && reader.slot != writer.slot
    &&& !reader.writer && writer.writer
}

trait Linux {
    type Error;
    spec fn allocated(&self) -> Seq<int>;
    spec fn closed_input(&self) -> Seq<FileDesc>;
    spec fn launches(&self) -> Seq<(ChildPipes,Result<Process,Self::Error>)>;
    spec fn null_device(&self) -> int;

    fn pipe2(&mut self, flags: i32) -> (r: Result<(FileDesc,FileDesc),Self::Error>)
        requires flags == 524288,
        ensures final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches(),
            match r {
                Ok((reader,writer)) => new_pair(reader,writer) &&
                    !old(self).allocated().contains(reader.object@) &&
                    final(self).allocated() == old(self).allocated().push(reader.object@),
                Err(_) => final(self).allocated() == old(self).allocated(),
            };

    fn duplicate(&mut self, fd: &FileDesc) -> (r: Result<FileDesc,Self::Error>)
        ensures r matches Ok(dup) ==> dup.slot >= 3 && dup.object@ == fd.object@ && dup.writer == fd.writer,
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches();

    fn open_null(&mut self, readable: bool) -> (r: Result<FileDesc,Self::Error>)
        ensures r matches Ok(file) ==> file.object@ == old(self).null_device() && file.writer != readable,
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches(), final(self).null_device() == old(self).null_device();

    // The already verified fork/errno channel supplies the returning Process
    // or original launch error. It does not reconstruct the parent pipes.
    fn start(&mut self, stdio: ChildPipes) -> (r: Result<Process,Self::Error>)
        ensures final(self).launches() == old(self).launches().push((stdio,r)),
            r matches Ok(process) ==> process.pid > 0,
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input();

    fn close(&mut self, end: FileDesc)
        ensures final(self).closed_input() == old(self).closed_input().push(end),
            final(self).launches() == old(self).launches(), final(self).allocated() == old(self).allocated();
}

spec fn parent_pipe(choice: Stdio, readable: bool, child: ChildStdio, parent: Option<FileDesc>) -> bool {
    if choice is MakePipe {
        parent matches Some(p) && child matches ChildStdio::Owned(c)
            && p.writer == readable && c.writer != readable
            && new_pair(if readable { c } else { p }, if readable { p } else { c })
    } else {
        parent is None
    }
}

spec fn requested(command: &Command) -> (bool,bool,bool) {
    (command.stdin matches Some(Stdio::MakePipe),
     command.stdout matches Some(Stdio::MakePipe),
     command.stderr matches Some(Stdio::MakePipe))
}

spec fn selected(setting: Option<Stdio>, default: Stdio) -> Stdio {
    match setting { Some(s) => s, None => default }
}

spec fn prepared(command: &Command, default: Stdio, needs_stdin: bool, ours: StdioPipes, theirs: ChildPipes) -> bool {
    &&& parent_pipe(selected(command.stdin,if needs_stdin { default } else { Stdio::Null }),
        true,theirs.stdin,ours.stdin)
    &&& parent_pipe(selected(command.stdout,default),false,theirs.stdout,ours.stdout)
    &&& parent_pipe(selected(command.stderr,default),false,theirs.stderr,ours.stderr)
}

spec fn allocated_pipe(parent: Option<FileDesc>) -> Seq<int> {
    match parent { Some(pipe) => seq![pipe.object@], None => Seq::empty() }
}

spec fn allocated_pipes(ours: StdioPipes) -> Seq<int> {
    allocated_pipe(ours.stdin) + allocated_pipe(ours.stdout) + allocated_pipe(ours.stderr)
}

spec fn endpoint(value: Option<Endpoint>) -> Option<FileDesc> {
    match value { Some(pipe) => Some(pipe.inner), None => None }
}

impl FileDesc {
    fn as_raw_fd(&self) -> (r: i32)
        ensures r == self.slot,
    {
        self.slot
    }
}

}

#[verus_spec(r =>
    ensures match r {
            Ok((reader,writer)) => new_pair(reader,writer) &&
                final(io).allocated() == old(io).allocated().push(reader.object@),
            Err(_) => final(io).allocated() == old(io).allocated(),
        },
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
)]
fn pipe<K: Linux>(io: &mut K) -> Result<(FileDesc, FileDesc), K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/pipe.rs"))
}

#[verus_spec(r =>
    ensures match r {
            Ok((child,parent)) => parent_pipe(*stdio,readable,child,parent)
                && final(io).allocated() == old(io).allocated() + allocated_pipe(parent),
            Err(_) => final(io).allocated() == old(io).allocated(),
        },
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
)]
fn to_child_stdio<K: Linux>(
    io: &mut K,
    stdio: &Stdio,
    readable: bool,
) -> Result<(ChildStdio, Option<FileDesc>), K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/stdio.rs"))
}

#[verus_spec(r =>
    ensures r matches Ok((ours,theirs)) ==> prepared(command,default,needs_stdin,ours,theirs)
            && final(io).allocated() == old(io).allocated() + allocated_pipes(ours),
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
)]
fn setup_io<K: Linux>(
    io: &mut K,
    command: &Command,
    default: Stdio,
    needs_stdin: bool,
) -> Result<(StdioPipes, ChildPipes), K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/setup.rs"))
}

#[verus_spec(r =>
    ensures final(io).closed_input() == old(io).closed_input(),
        r matches Ok((process,ours)) ==> process.pid > 0 &&
            final(io).launches() == old(io).launches().push(final(io).launches().last()) &&
            final(io).launches().last().1 == Ok(process) &&
            prepared(command,default,needs_stdin,ours,final(io).launches().last().0) &&
            final(io).allocated() == old(io).allocated() + allocated_pipes(ours),
)]
fn start<K: Linux>(
    io: &mut K,
    command: &Command,
    default: Stdio,
    needs_stdin: bool,
) -> Result<(Process, StdioPipes), K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/start.rs"))
}

#[verus_spec(r => ensures r.inner == pipe,)]
fn map_stdin(pipe: FileDesc) -> Endpoint {
    include!(concat!(env!("NATIVE_PIPES"), "/Stdin.rs"))
}
#[verus_spec(r => ensures r.inner == pipe,)]
fn map_stdout(pipe: FileDesc) -> Endpoint {
    include!(concat!(env!("NATIVE_PIPES"), "/Stdout.rs"))
}
#[verus_spec(r => ensures r.inner == pipe,)]
fn map_stderr(pipe: FileDesc) -> Endpoint {
    include!(concat!(env!("NATIVE_PIPES"), "/Stderr.rs"))
}

#[verus_spec(r =>
    ensures r.handle == pair.0, endpoint(r.stdin) == pair.1.stdin,
        endpoint(r.stdout) == pair.1.stdout, endpoint(r.stderr) == pair.1.stderr,
)]
fn from_inner(pair: (Process, StdioPipes)) -> Child {
    let (handle, io) = pair;
    include!(concat!(env!("NATIVE_PIPES"), "/child.rs"))
}

#[verus_spec(r =>
    ensures final(io).closed_input() == old(io).closed_input(),
        r matches Ok(child) ==> child.handle.pid > 0 &&
            final(io).launches() == old(io).launches().push(final(io).launches().last()) &&
            final(io).launches().last().1 == Ok(child.handle) &&
            final(io).allocated() == old(io).allocated() + allocated_pipes(StdioPipes {
                stdin:endpoint(child.stdin),stdout:endpoint(child.stdout),stderr:endpoint(child.stderr),
            }) &&
            prepared(command,Stdio::Inherit,true,
                StdioPipes { stdin:endpoint(child.stdin),stdout:endpoint(child.stdout),stderr:endpoint(child.stderr) },
                final(io).launches().last().0),
)]
fn spawn<K: Linux>(io: &mut K, command: &Command) -> Result<Child, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/spawn.rs"))
}

#[verus_spec(
    ensures final(io).closed_input() == match endpoint(input) {
        Some(end) => old(io).closed_input().push(end), None => old(io).closed_input(),
    }, final(io).launches() == old(io).launches(), final(io).allocated() == old(io).allocated(),
)]
fn close_input<K: Linux>(io: &mut K, input: Option<Endpoint>) {
    if let Some(end) = input {
        include!(concat!(env!("NATIVE_PIPES"), "/close.rs"));
    }
}

#[verus_spec(r =>
    ensures r matches Ok(child) ==> child.watched == *watched && !child.unrestored_stop &&
        child.handle.pid() > 0 && child.handle.stdin is None &&
        child.output_pipes() == (requested(command).1 || requested(command).2) &&
        final(io).launches() == old(io).launches().push(final(io).launches().last()) &&
        final(io).launches().last().1 == Ok(child.handle.handle) && (
            if requested(command).0 {
                let closed = final(io).closed_input().last();
                final(io).closed_input() == old(io).closed_input().push(closed) &&
                    parent_pipe(Stdio::MakePipe,true,final(io).launches().last().0.stdin,Some(closed))
            } else {
                final(io).closed_input() == old(io).closed_input()
            }
        ) && parent_pipe(selected(command.stdout,Stdio::Inherit),false,
            final(io).launches().last().0.stdout,endpoint(child.handle.stdout)) &&
            parent_pipe(selected(command.stderr,Stdio::Inherit),false,
            final(io).launches().last().0.stderr,endpoint(child.handle.stderr)) &&
        final(io).allocated() == old(io).allocated() + allocated_pipes(StdioPipes {
            stdin: if requested(command).0 { Some(final(io).closed_input().last()) } else { None },
            stdout: endpoint(child.handle.stdout), stderr: endpoint(child.handle.stderr),
        }),
        r is Err ==> final(io).closed_input() == old(io).closed_input(),
)]
fn launch_adapter<K: Linux, M: Copy>(
    io: &mut K,
    command: &Command,
    watched: &M,
) -> Result<LinuxChild<M>, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/adapter.rs"))
}

verus! {

impl<M> LinuxChild<M> {
    fn has_output_pipes(&self) -> (r: bool)
        ensures r == self.output_pipes(),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/admit.rs"))
    }

    spec fn output_pipes(&self) -> bool {
        self.handle.stdout is Some || self.handle.stderr is Some
    }
}

impl Child {
    spec fn pid(&self) -> i32 {
        self.handle.pid
    }
}

impl<M> LinuxChild<M> {
    fn child_id(&self) -> (r: i32)
        ensures r == self.handle.pid(),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/pid.rs"))
    }
}

}

#[verus_spec(r => ensures r == child.pid(),)]
fn pid(child: &Child) -> i32 {
    child.handle.pid
}
