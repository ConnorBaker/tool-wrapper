//! Refine captured parent pipe ownership to the pinned Rust spawn path.

use super::inheritance::{Descriptor, DescriptorTable, after_exec};
use super::stdio_guard::{occupied, prepared as guarded};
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
    &&& reader.slot >= 3 && writer.slot >= 3 && reader.slot != writer.slot
    &&& !reader.writer && writer.writer
}

trait Linux {
    type Error;
    spec fn allocated(&self) -> Seq<int>;
    spec fn closed_input(&self) -> Seq<FileDesc>;
    spec fn launches(&self) -> Seq<(ChildPipes,Result<Process,Self::Error>)>;
    spec fn null_device(&self) -> int;
    spec fn stdio(&self) -> DescriptorTable;

    fn pipe2(&mut self, flags: i32) -> (r: Result<(FileDesc,FileDesc),Self::Error>)
        requires flags == 524288, occupied(old(self).stdio(),3),
        ensures final(self).stdio() == old(self).stdio(),
            final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches(),
            match r {
                Ok((reader,writer)) => new_pair(reader,writer) &&
                    !old(self).allocated().contains(reader.object@) &&
                    final(self).allocated() == old(self).allocated().push(reader.object@),
                Err(_) => final(self).allocated() == old(self).allocated(),
            };

    fn fcntl_duplicate(&mut self, source: i32, command: u32, minimum: i32, fd: &FileDesc)
        -> (r: Result<FileDesc,Self::Error>)
        requires source == fd.slot, command == F_DUPFD_CLOEXEC, minimum == 3,
        ensures final(self).stdio() == old(self).stdio(),
            r matches Ok(dup) ==> dup.slot >= 3 && dup.object@ == fd.object@ && dup.writer == fd.writer,
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches();

    fn open_null(&mut self, readable: bool) -> (r: Result<FileDesc,Self::Error>)
        requires occupied(old(self).stdio(),3),
        ensures final(self).stdio() == old(self).stdio(),
            r matches Ok(file) ==> file.slot >= 3 && file.object@ == old(self).null_device() && file.writer != readable,
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches(), final(self).null_device() == old(self).null_device();

    // The already verified fork/errno channel supplies the returning Process
    // or original launch error. It does not reconstruct the parent pipes.
    fn start(&mut self, stdio: ChildPipes) -> (r: Result<Process,Self::Error>)
        requires occupied(old(self).stdio(),3),
        ensures final(self).stdio() == old(self).stdio(), final(self).launches() == old(self).launches().push((stdio,r)),
            r matches Ok(process) ==> process.pid > 0,
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input();

    fn close(&mut self, end: FileDesc)
        requires end.slot >= 3,
        ensures final(self).stdio() == old(self).stdio(), final(self).closed_input() == old(self).closed_input().push(end),
            final(self).launches() == old(self).launches(), final(self).allocated() == old(self).allocated();
}

spec fn same_description(original: FileDesc, duplicate: FileDesc) -> bool {
    duplicate.slot >= 3 && original.object@ == duplicate.object@ && original.writer == duplicate.writer
}

spec fn parent_pipe(choice: Stdio, readable: bool, child: ChildStdio, parent: Option<FileDesc>) -> bool {
    match choice {
        Stdio::MakePipe => parent matches Some(p) && child matches ChildStdio::Owned(c)
            && p.writer == readable && c.writer != readable
            && new_pair(if readable { c } else { p }, if readable { p } else { c }),
        Stdio::Fd(fd) => parent is None && (
            if fd.slot < 3 {
                child matches ChildStdio::Owned(copy) && same_description(fd,copy)
            } else {
                child == ChildStdio::Explicit(fd.slot)
            }),
        Stdio::StaticFd(fd) => parent is None && (child matches ChildStdio::Owned(copy)
            && same_description(fd,copy)),
        Stdio::Null => parent is None && (child matches ChildStdio::Owned(file)
            && file.slot >= 3 && file.writer != readable),
        Stdio::Inherit => parent is None && child == ChildStdio::Inherit,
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

spec fn peers_above_stdio(theirs: ChildPipes) -> bool {
    forall|i:int| 0 <= i < 3 ==> ((#[trigger] theirs.sources()[i]) matches Some(fd) ==> fd >= 3)
}

proof fn prepared_peers(command: &Command, default: Stdio, needs_stdin: bool, ours: StdioPipes, theirs: ChildPipes)
    requires prepared(command,default,needs_stdin,ours,theirs),
    ensures peers_above_stdio(theirs),
{
    assert forall|i:int| 0 <= i < 3 implies ((#[trigger] theirs.sources()[i]) matches Some(fd) ==> fd >= 3) by {
        if i == 0 {
            assert(theirs.sources()[i] == theirs.stdin.source());
        } else if i == 1 {
            assert(theirs.sources()[i] == theirs.stdout.source());
        } else {
            assert(theirs.sources()[i] == theirs.stderr.source());
        }
    }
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
    #[verifier::type_invariant]
    spec fn live_fd(&self) -> bool { self.slot >= 0 }

    fn as_raw_fd(&self) -> (r: i32)
        ensures r == self.slot, r >= 0,
    {
        proof { use_type_invariant(self); }
        self.slot
    }
}

}

#[verus_spec(r =>
    requires occupied(old(io).stdio(),3),
    ensures final(io).stdio() == old(io).stdio(),
        match r {
            Ok((reader,writer)) => new_pair(reader,writer) &&
                final(io).allocated() == old(io).allocated().push(reader.object@),
            Err(_) => final(io).allocated() == old(io).allocated(),
        },
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
)]
fn pipe<K: Linux>(io: &mut K) -> Result<(FileDesc, FileDesc), K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/pipe.rs"))
}

const F_DUPFD_CLOEXEC: u32 = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/F_DUPFD_CLOEXEC.rs"));

#[verus_spec(r =>
    ensures final(io).stdio() == old(io).stdio(), r matches Ok(duped) ==> same_description(*fd,duped),
        final(io).allocated() == old(io).allocated(), final(io).closed_input() == old(io).closed_input(),
        final(io).launches() == old(io).launches(),
)]
fn duplicate<K: Linux>(io: &mut K, fd: &FileDesc) -> Result<FileDesc, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/duplicate.rs"))
}

#[verus_spec(r =>
    requires occupied(old(io).stdio(),3),
    ensures final(io).stdio() == old(io).stdio(),
        match r {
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
    requires occupied(old(io).stdio(),3),
    ensures final(io).stdio() == old(io).stdio(),
        r matches Ok((ours,theirs)) ==> prepared(command,default,needs_stdin,ours,theirs)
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
    requires occupied(old(io).stdio(),3),
    ensures final(io).stdio() == old(io).stdio(),
        final(io).closed_input() == old(io).closed_input(),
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
    requires occupied(old(io).stdio(),3),
    ensures final(io).stdio() == old(io).stdio(),
        final(io).closed_input() == old(io).closed_input(),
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
    requires endpoint(input) matches Some(fd) ==> fd.slot >= 3,
    ensures final(io).stdio() == old(io).stdio(),
        final(io).closed_input() == match endpoint(input) {
        Some(end) => old(io).closed_input().push(end), None => old(io).closed_input(),
    }, final(io).launches() == old(io).launches(), final(io).allocated() == old(io).allocated(),
)]
fn close_input<K: Linux>(io: &mut K, input: Option<Endpoint>) {
    if let Some(end) = input {
        include!(concat!(env!("NATIVE_PIPES"), "/close.rs"));
    }
}

#[verus_spec(r =>
    requires occupied(old(io).stdio(),3),
    ensures final(io).stdio() == old(io).stdio(),
        r matches Ok(child) ==> child.watched == *watched && !child.unrestored_stop &&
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

const EINTR: i32 = 4;

verus! {

struct Move {
    source: i32,
    target: i32,
    result: Result<(), i32>,
}

struct Snapshot {
    table: DescriptorTable,
    moves: Seq<Move>,
}

spec fn moved(table: DescriptorTable, source: i32, target: i32) -> DescriptorTable {
    if source == target {
        table
    } else {
        table.insert(target as u32,Descriptor{ description: table[source as u32].description, close_on_exec: false })
    }
}

spec fn raw_outcome(raw: i32, errno: i32) -> Result<(),i32> {
    if raw == -1 { Err(errno) } else { Ok(()) }
}

trait ForkChild {
    spec fn trace(&self) -> Seq<Move>;
    spec fn table(&self) -> DescriptorTable;
    spec fn interruptions(&self) -> nat;

    fn raw_dup2(&mut self, source: i32, target: i32) -> (returned: (i32,i32))
        ensures
            returned.0 == -1 || returned.0 == target,
            returned.0 != -1 ==> old(self).table().contains_key(source as u32),
            final(self).trace() == old(self).trace().push(Move {
                source, target, result: raw_outcome(returned.0,returned.1),
            }),
            final(self).table() == if returned.0 == -1 { old(self).table() }
                else { moved(old(self).table(),source,target) },
            returned.0 == -1 && returned.1 == EINTR
                ==> final(self).interruptions() < old(self).interruptions();
}

spec fn interrupts(moves: Seq<Move>, start: int, source: i32, target: i32) -> bool {
    forall|i: int| start <= i < moves.len() ==>
        #[trigger] moves[i] == Move { source, target, result: Err(EINTR) }
}

spec fn prefix(prior: Seq<Move>, log: Seq<Move>) -> bool {
    prior.len() <= log.len() && log.take(prior.len() as int) =~= prior
}

spec fn finished(prior: Seq<Move>, after: Seq<Move>, source: i32, target: i32, result: Result<(),i32>) -> bool {
    &&& after.len() > prior.len()
    &&& prefix(prior,after)
    &&& interrupts(after.drop_last(),prior.len() as int,source,target)
    &&& after.last() == Move {source,target,result}
    &&& result != Err(EINTR)
}

proof fn retain_interrupt(before: Seq<Move>, after: Seq<Move>, start: Seq<Move>, source: i32, target: i32)
    requires prefix(start,before), interrupts(before,start.len() as int,source,target),
        after == before.push(Move {source,target,result:Err(EINTR)}),
    ensures prefix(start,after), interrupts(after,start.len() as int,source,target),
{
    assert(after.take(start.len() as int) =~= before.take(start.len() as int));
    assert forall|i: int| start.len() <= i < after.len() implies
        #[trigger] after[i] == Move {source,target,result:Err(EINTR)}
    by { if i < before.len() { assert(after[i] == before[i]); } }
}

proof fn finish_move(before: Seq<Move>, after: Seq<Move>, start: Seq<Move>, source: i32, target: i32, result: Result<(),i32>)
    requires prefix(start,before), interrupts(before,start.len() as int,source,target),
        after == before.push(Move {source,target,result}), result != Err(EINTR),
    ensures finished(start,after,source,target,result),
{
    assert(after.take(start.len() as int) =~= before.take(start.len() as int));
    assert(after.drop_last() =~= before);
}

impl ChildStdio {
    fn fd(&self) -> (r: Option<i32>)
        ensures r == self.source(),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/child-fd.rs"))
    }

    spec fn source(&self) -> Option<i32> {
        match self {
            ChildStdio::Inherit => None,
            ChildStdio::Explicit(fd) => Some(*fd),
            ChildStdio::Owned(fd) => Some(fd.slot),
        }
    }
}

impl ChildPipes {
    spec fn sources(&self) -> Seq<Option<i32>> {
        seq![self.stdin.source(),self.stdout.source(),self.stderr.source()]
    }
}

spec fn recorded<K: ForkChild>(io: &K) -> Snapshot {
    Snapshot {table:io.table(),moves:io.trace()}
}

spec fn evolved(before: DescriptorTable, after: DescriptorTable, source: i32, target: i32, r: Result<(),i32>) -> bool {
    if r is Ok {
        before.contains_key(source as u32) && after == moved(before,source,target)
    } else {
        after == before
    }
}

spec fn bound(source: Option<i32>, target: i32, before: Snapshot, after: Snapshot, r: Result<(),i32>) -> bool {
    match source {
        None => r == Ok(()) && before == after,
        Some(fd) => finished(before.moves,after.moves,fd,target,r)
            && evolved(before.table,after.table,fd,target,r),
    }
}

spec fn failure(reply: Result<(),i32>) -> Option<i32> {
    match reply { Ok(_) => None, Err(error) => Some(error) }
}

spec fn route_prefix(
    sources: Seq<Option<i32>>, before: Snapshot, after: Snapshot, r: Result<(),i32>,
    states: Seq<Snapshot>, results: Seq<Result<(),i32>>,
) -> bool {
    &&& 1 <= results.len() <= sources.len()
    &&& states.len() == results.len() + 1
    &&& states[0] == before && states.last() == after
    &&& failure(results.last()) == failure(r)
    &&& (r is Ok ==> results.len() == sources.len())
    &&& forall|i:int| 0 <= i < results.len() - 1 ==> (#[trigger] results[i]) is Ok
    &&& forall|i:int| 0 <= i < results.len() ==>
        bound(sources[i],i as i32,states[i],states[i+1],#[trigger] results[i])
}

spec fn routes(sources: Seq<Option<i32>>, before: Snapshot, after: Snapshot, r: Result<(),i32>) -> bool {
    exists|states: Seq<Snapshot>, results: Seq<Result<(),i32>>|
        #[trigger] route_prefix(sources,before,after,r,states,results)
}

proof fn preserved(
    sources: Seq<Option<i32>>, states: Seq<Snapshot>, results: Seq<Result<(),i32>>,
    before: int, after: int, fd: u32,
)
    requires 0 <= before <= after <= results.len(), after < states.len(),
        fd < before || after <= fd,
        forall|i:int| before <= i < after ==>
            bound(sources[i],i as i32,states[i],states[i+1],#[trigger] results[i]),
        after <= 3,
    ensures states[after].table.contains_key(fd) == states[before].table.contains_key(fd),
        states[before].table.contains_key(fd) ==> states[after].table[fd] == states[before].table[fd],
    decreases after - before,
{
    if after > before {
        preserved(sources,states,results,before,after-1,fd);
        assert(bound(sources[after-1],(after-1) as i32,
            states[after-1],states[after],results[after-1]));
    }
}

spec fn operand(sources: Seq<Option<i32>>, slot: u32, original: DescriptorTable, child: DescriptorTable) -> Option<int> {
    match sources[slot as int] {
        Some(fd) => Some(child[fd as u32].description),
        None => after_exec(slot,original),
    }
}

// The child inherits the guarded slots before remapping. Its prepared peer
// handles remain live above slot 2 and cannot be overwritten by those moves.
proof fn exec_projection(
    sources: Seq<Option<i32>>, original: DescriptorTable, before: Snapshot, after: Snapshot, slot: u32,
)
    requires sources.len() == 3, slot < 3, guarded(original,before.table),
        routes(sources,before,after,Ok(())),
        sources[slot as int] matches Some(fd) ==> fd >= 3,
    ensures after_exec(slot,after.table) == operand(sources,slot,original,before.table),
{
    let (states,results) = choose|states: Seq<Snapshot>, results: Seq<Result<(),i32>>|
        route_prefix(sources,before,after,Ok(()),states,results);
    let i = slot as int;
    assert(results[i] is Ok) by {
        if i == 2 { assert(results[i] == results.last()); }
    }
    assert(bound(sources[i],slot as i32,states[i],states[i+1],results[i]));
    preserved(sources,states,results,i+1,3,slot);
    match sources[i] {
        None => {
            preserved(sources,states,results,0,i,slot);
            assert(states[i+1] == states[i]);
            assert(before.table.contains_key(slot));
            assert(after.table.contains_key(slot));
            assert(after.table[slot] == before.table[slot]);
            if original.contains_key(slot) {
                assert(before.table[slot] == original[slot]);
            } else {
                assert(before.table[slot].close_on_exec);
            }
        },
        Some(fd) => {
            preserved(sources,states,results,0,i,fd as u32);
            assert(states[i].table.contains_key(fd as u32));
            assert(states[i+1].table.contains_key(slot));
            assert(after.table.contains_key(slot));
            assert(states[i+1].table[slot] == Descriptor {
                description: before.table[fd as u32].description, close_on_exec: false,
            });
        },
    }
}

}

#[verus_spec(r => ensures final(io).trace() == old(io).trace().push(Move {source,target,result:r}),
    evolved(old(io).table(),final(io).table(),source,target,r),
    r == Err(EINTR) ==> final(io).interruptions() < old(io).interruptions(),
)]
fn dup2<K: ForkChild>(io: &mut K, source: i32, target: i32) -> Result<(), i32> {
    let (raw, errno) = io.raw_dup2(source, target);
    include!(concat!(env!("NATIVE_PIPES"), "/dup-cvt.rs"))
}

#[verus_spec(r => ensures finished(old(io).trace(),final(io).trace(),source,target,r),
    evolved(old(io).table(),final(io).table(),source,target,r),
)]
fn dup_until<K: ForkChild>(io: &mut K, source: i32, target: i32) -> Result<(), i32> {
    proof_decl! { let ghost start = io.trace(); }
    include!(concat!(env!("NATIVE_PIPES"), "/dup-retry.rs"))
}

#[verus_spec(r => ensures bound(source,target,recorded(old(io)),recorded(final(io)),r),)]
fn bind<K: ForkChild>(io: &mut K, source: Option<i32>, target: i32) -> Result<(), i32> {
    match source {
        Some(fd) => dup_until(io, fd, target),
        None => Ok(()),
    }
}

#[verus_spec(r => ensures routes(stdio.sources(),recorded(old(io)),recorded(final(io)),r),)]
fn remap<K: ForkChild>(io: &mut K, stdio: &ChildPipes) -> Result<(), i32> {
    macro_rules! finished {
        ($reply:expr, ($($states:ident),+), ($($results:ident),+)) => {
            proof! {
                let snapshots = seq![$($states),+];
                let observations = seq![$($results),+];
                assert forall|i:int| 0 <= i < observations.len() - 1 implies (#[trigger] observations[i]) is Ok by {}
                assert forall|i:int| 0 <= i < observations.len() implies
                    bound(stdio.sources()[i],i as i32,snapshots[i],snapshots[i+1],#[trigger] observations[i])
                by {}
                assert(route_prefix(stdio.sources(), snapshots[0], recorded(io),
                    $reply, snapshots, observations));
                assert(routes(stdio.sources(), snapshots[0], recorded(io), $reply));
            }
        };
    }
    macro_rules! route {
        ($target:literal, $fd:expr, ($($past:ident),*), ($($states:ident),+), $reply:ident, $after:ident) => {
            let observed = bind(io,$fd,$target);
            proof_decl! { let ghost $after = recorded(io); }
            let $reply = match observed {
                Err(error) => {
                    let failed: Result<(),i32> = Err(error);
                    finished!(Err(error), ($($states),+, $after), ($($past,)* failed));
                    return Err(error);
                }
                Ok(_) => observed,
            };
        };
    }
    proof_decl! { let ghost s0 = recorded(io); }
    include!(concat!(env!("NATIVE_PIPES"), "/remap.rs"))
}

#[verus_spec(r =>
    requires prepared(command,Stdio::Inherit,true,ours@,*child),
        guarded(original@,old(io).table()),
    ensures routes(child.sources(),recorded(old(io)),recorded(final(io)),r),
        r == Ok(()) ==> forall|slot:u32| slot < 3 ==>
            #[trigger] after_exec(slot,final(io).table()) ==
                operand(child.sources(),slot,original@,old(io).table()),
)]
fn guarded_remap<K: ForkChild>(
    io: &mut K,
    command: &Command,
    ours: Ghost<StdioPipes>,
    child: &ChildPipes,
    original: Ghost<DescriptorTable>,
) -> Result<(), i32> {
    proof_decl! { let ghost before = recorded(io); }
    let result = remap(io, child);
    proof! {
        prepared_peers(command,Stdio::Inherit,true,ours@,*child);
        if result == Ok(()) {
            assert forall|slot:u32| slot < 3 implies
                #[trigger] after_exec(slot,io.table()) ==
                    operand(child.sources(),slot,original@,before.table)
            by {
                exec_projection(child.sources(),original@,before,recorded(io),slot);
            }
        }
    }
    result
}
