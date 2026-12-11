//! Refine captured parent pipe ownership to the pinned Rust spawn path.

use super::inheritance::{Descriptor, DescriptorTable, after_exec};
use super::native_commit::{
    Abi, Call, Reply, arm, extend as append_reply, fd_word, finished as open_finished,
    interrupted as open_interrupted, musl_return, x86,
};
use super::stdio_guard::{occupied, prepared as guarded};
use vstd::prelude::*;

mod null_constants {
    include!(concat!(env!("NATIVE_PIPES"), "/null-constants.rs"));
}
use null_constants::*;
use vstd::iset::ISet;
include!(concat!(env!("NATIVE_PIPES"), "/null-path.rs"));

verus! {

broadcast use {vstd::iset::group_iset_lemmas, vstd::set::group_set_lemmas};

struct FileDesc {
    slot: i32,
    object: Ghost<int>,
    description: Ghost<int>,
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
    &&& reader.object@ == writer.object@ && reader.description@ != writer.description@
    &&& reader.slot >= 3 && writer.slot >= 3 && reader.slot != writer.slot
    &&& !reader.writer && writer.writer
}

spec fn binding(fd: FileDesc) -> Descriptor {
    Descriptor { description: fd.description@, close_on_exec: true }
}

spec fn adopt(table: DescriptorTable, owner: Option<FileDesc>) -> DescriptorTable {
    match owner { Some(fd) => table.insert(fd.slot as u32,binding(fd)), None => table }
}

spec fn release(table: DescriptorTable, owner: Option<FileDesc>) -> DescriptorTable {
    match owner { Some(fd) => table.remove(fd.slot as u32), None => table }
}

spec fn fresh(table: DescriptorTable, owner: Option<FileDesc>) -> bool {
    owner matches Some(fd) ==> fd.slot >= 3 && !table.contains_key(fd.slot as u32)
}

spec fn bound_owner(table: DescriptorTable, owner: Option<FileDesc>) -> bool {
    owner matches Some(fd) ==> fd.slot >= 3 && table.contains_key(fd.slot as u32)
        && table[fd.slot as u32] == binding(fd)
}

spec fn peers(before: DescriptorTable, after: DescriptorTable, child: ChildStdio, parent: Option<FileDesc>) -> bool {
    let adopted = adopt(before,child.owned());
    &&& fresh(before,child.owned())
    &&& fresh(adopted,parent)
    &&& after == adopt(adopted,parent)
    &&& release(after,parent) == adopted
    &&& release(adopted,child.owned()) == before
    &&& bound_owner(after,parent)
    &&& bound_owner(adopted,child.owned())
    &&& occupied(before,3) ==> occupied(after,3)
}

proof fn adoption_preserves(before: DescriptorTable, owner: Option<FileDesc>)
    requires fresh(before,owner),
    ensures release(adopt(before,owner),owner) == before,
        bound_owner(adopt(before,owner),owner),
        occupied(before,3) ==> occupied(adopt(before,owner),3),
{
    if let Some(fd) = owner {
        let slot = fd.slot as u32;
        assert(before.insert(slot,binding(fd)).remove(slot) =~= before);
    }
}

proof fn prepared_pair(before: DescriptorTable, after: DescriptorTable, child: ChildStdio, parent: Option<FileDesc>)
    requires fresh(before,child.owned()), fresh(adopt(before,child.owned()),parent),
        after == adopt(adopt(before,child.owned()),parent),
    ensures peers(before,after,child,parent),
{
    adoption_preserves(before,child.owned());
    adoption_preserves(adopt(before,child.owned()),parent);
}

#[derive(Clone, Copy)]
enum OpenTarget { Gnu(Abi), Musl(Abi) }

struct RawOpen {
    word: i64,
    description: Ghost<int>,
}

spec fn null_call(target: OpenTarget, path: Seq<u8>, flags: i32) -> Call {
    match target {
        OpenTarget::Gnu(abi) => Call::Open(if abi is Arm { 56 } else { 257 },Some(-100i32),path,flags as u32,0),
        OpenTarget::Musl(abi) => super::native_commit::open_call(abi,path,flags as u32,0),
    }
}

spec fn opened(raw: RawOpen) -> Descriptor {
    Descriptor { description: raw.description@, close_on_exec: true }
}

spec fn open_reply<K: Linux>(result: Result<FileDesc,K::Error>) -> Reply {
    match result { Ok(fd) => Reply::Opened(fd.slot), Err(error) => Reply::Error(K::raw_errno(error)) }
}

trait Linux {
    type Error;
    spec fn allocated(&self) -> Seq<int>;
    spec fn closed_input(&self) -> Seq<FileDesc>;
    spec fn launches(&self) -> Seq<(ChildPipes,Result<Process,Self::Error>)>;
    spec fn null_device(&self) -> int;
    spec fn null_attempts(&self) -> Seq<(Call,Reply)>;
    spec fn target(&self) -> OpenTarget;
    fn open_target(&self) -> (r: OpenTarget) ensures r == self.target();
    spec fn open_interruptions(&self) -> nat;
    spec fn raw_errno(error: Self::Error) -> i32;
    fn error_number(&self, error: &Self::Error) -> (r: i32)
        ensures r == Self::raw_errno(*error);
    fn from_raw_error(&self, errno: i32) -> (r: Self::Error)
        ensures Self::raw_errno(r) == errno;
    spec fn stdio(&self) -> DescriptorTable;

    fn pipe2(&mut self, flags: i32) -> (r: Result<(FileDesc,FileDesc),Self::Error>)
        requires flags == 524288, occupied(old(self).stdio(),3),
        ensures final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches(),
            match r {
                Ok((reader,writer)) => new_pair(reader,writer)
                    && fresh(old(self).stdio(),Some(reader)) && fresh(old(self).stdio(),Some(writer))
                    && final(self).stdio() == adopt(adopt(old(self).stdio(),Some(reader)),Some(writer))
                    && !old(self).allocated().contains(reader.object@) &&
                    final(self).allocated() == old(self).allocated().push(reader.object@),
                Err(_) => final(self).allocated() == old(self).allocated()
                    && final(self).stdio() == old(self).stdio(),
            };

    fn fcntl_duplicate(&mut self, source: i32, command: u32, minimum: i32, fd: &FileDesc)
        -> (r: Result<FileDesc,Self::Error>)
        requires source == fd.slot, command == F_DUPFD_CLOEXEC, minimum == 3,
        ensures match r {
                Ok(dup) => same_description(*fd,dup) && fresh(old(self).stdio(),Some(dup)) &&
                    final(self).stdio() == adopt(old(self).stdio(),Some(dup)),
                Err(_) => final(self).stdio() == old(self).stdio(),
            },
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches();

    fn raw_open_null(&mut self, opcode: u32, dir: Option<i32>, path: &[u8], flags: u32, mode: u32)
        -> (r: RawOpen)
        requires path@ == b"/dev/null"@, occupied(old(self).stdio(),3),
            Call::Open(opcode,dir,path@,flags,mode) == null_call(old(self).target(),path@,0x80000) ||
            Call::Open(opcode,dir,path@,flags,mode) == null_call(old(self).target(),path@,0x80001),
        ensures -4095 <= r.word <= i32::MAX,
            final(self).null_attempts() == old(self).null_attempts().push((Call::Open(opcode,dir,path@,flags,mode),fd_word(r.word))),
            r.word == -4 ==> final(self).open_interruptions() < old(self).open_interruptions(),
            if r.word >= 0 {
                &&& r.word >= 3 && !old(self).stdio().contains_key(r.word as u32)
                &&& final(self).stdio() == old(self).stdio().insert(r.word as u32,opened(r))
            } else { final(self).stdio() == old(self).stdio() },
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches(), final(self).null_device() == old(self).null_device(),
            final(self).target() == old(self).target();

    // Musl repeats the flag write after atomic CLOEXEC allocation. A returning
    // flag call, successful or failed, preserves this already marked binding.
    fn repeat_cloexec(&mut self, fd: i32, command: i32, value: i32)
        requires fd >= 3, command == 2, value == 1,
            old(self).stdio().contains_key(fd as u32), old(self).stdio()[fd as u32].close_on_exec,
        ensures final(self).stdio() == old(self).stdio(), final(self).null_attempts() == old(self).null_attempts(),
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input(),
            final(self).launches() == old(self).launches(), final(self).null_device() == old(self).null_device(),
            final(self).target() == old(self).target(), final(self).open_interruptions() == old(self).open_interruptions();

    // The already verified fork/errno channel supplies the returning Process
    // or original launch error. It does not reconstruct the parent pipes.
    fn start(&mut self, stdio: &ChildPipes) -> (r: Result<Process,Self::Error>)
        requires occupied(old(self).stdio(),3),
        ensures final(self).stdio() == old(self).stdio(), final(self).launches() == old(self).launches().push((*stdio,r)),
            r matches Ok(process) ==> process.pid > 0,
            final(self).allocated() == old(self).allocated(), final(self).closed_input() == old(self).closed_input();

    // One Linux close consumes a live private slot even if the return value is
    // an error. `input` selects the explicit public parent-input projection.
    fn close(&mut self, end: FileDesc, input: bool)
        requires bound_owner(old(self).stdio(),Some(end)),
        ensures final(self).stdio() == release(old(self).stdio(),Some(end)),
            final(self).closed_input() == if input { old(self).closed_input().push(end) } else { old(self).closed_input() },
            final(self).launches() == old(self).launches(), final(self).allocated() == old(self).allocated();

}

spec fn same_description(original: FileDesc, duplicate: FileDesc) -> bool {
    duplicate.slot >= 3 && original.object@ == duplicate.object@
        && original.description@ == duplicate.description@ && original.writer == duplicate.writer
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
    ensures match r {
            Ok((reader,writer)) => new_pair(reader,writer)
                && fresh(old(io).stdio(),Some(reader)) && fresh(old(io).stdio(),Some(writer))
                && final(io).stdio() == adopt(adopt(old(io).stdio(),Some(reader)),Some(writer))
                && final(io).allocated() == old(io).allocated().push(reader.object@),
            Err(_) => final(io).allocated() == old(io).allocated() && final(io).stdio() == old(io).stdio(),
        },
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
)]
fn pipe<K: Linux>(io: &mut K) -> Result<(FileDesc, FileDesc), K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/pipe.rs"))
}

const F_DUPFD_CLOEXEC: u32 = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/F_DUPFD_CLOEXEC.rs"));

#[verus_spec(r =>
    ensures match r {
        Ok(duped) => same_description(*fd,duped) && fresh(old(io).stdio(),Some(duped))
            && final(io).stdio() == adopt(old(io).stdio(),Some(duped)),
        Err(_) => final(io).stdio() == old(io).stdio(),
    }, final(io).allocated() == old(io).allocated(), final(io).closed_input() == old(io).closed_input(),
        final(io).launches() == old(io).launches(),
)]
fn duplicate<K: Linux>(io: &mut K, fd: &FileDesc) -> Result<FileDesc, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/duplicate.rs"))
}

verus! {

struct OpenOptions {
    read: bool,
    write: bool,
    append: bool,
    truncate: bool,
    create: bool,
    create_new: bool,
    custom_flags: i32,
    mode: i32,
}

impl OpenOptions {
    spec fn unchanged_defaults(&self) -> bool {
        !self.append && !self.truncate && !self.create && !self.create_new
            && self.custom_flags == 0 && self.mode == 0o666
    }

    fn new() -> (r: Self)
        ensures r.unchanged_defaults(), !r.read, !r.write,
    {
        include!(concat!(env!("NATIVE_PIPES"), "/null-options.rs"))
    }

    fn read(&mut self, read: bool)
        ensures final(self).read == read, *final(self) == (Self { read, ..*old(self) }),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/null-read.rs"));
    }

    fn write(&mut self, write: bool)
        ensures final(self).write == write, *final(self) == (Self { write, ..*old(self) }),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/null-write.rs"));
    }

    fn access(&self) -> (r: Option<i32>)
        requires self.unchanged_defaults(), self.read != self.write,
        ensures r == Some(if self.read { 0 } else { 1 }),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/null-access.rs"))
    }

    fn creation(&self) -> (r: Option<i32>)
        requires self.unchanged_defaults(),
        ensures r == Some(0),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/null-create.rs"))
    }
}

fn interrupted<K: Linux>(io: &K, error: &K::Error) -> (r: bool)
    ensures r == (K::raw_errno(*error) == 4),
{
    io.error_number(error) == EINTR
}

fn gnu_return(raw: i64) -> (r: (i32,i32))
    requires -4095 <= raw <= i32::MAX,
    ensures if raw < 0 { r == (-1i32,(-(raw as int)) as i32) } else { r.0 == raw },
{
    assert(((raw as u64) > 0xfffffffffffff000u64) == (raw < 0)) by (bit_vector)
        requires -4095i64 <= raw <= i32::MAX as i64;
    include!(concat!(env!("NATIVE_PIPES"), "/gnu-open-return.rs"))
}

fn cvt_open(raw: i32, error: i32) -> (r: Result<i32,i32>)
    ensures r == if raw == -1 { Err(error) } else { Ok(raw) },
{
    include!(concat!(env!("NATIVE_PIPES"), "/open-cvt.rs"))
}

spec fn null_state<K: Linux>(before: &K, after: &K, flags: i32, result: Result<FileDesc,K::Error>) -> bool {
    &&& after.allocated() == before.allocated() && after.closed_input() == before.closed_input()
    &&& after.launches() == before.launches() && after.null_device() == before.null_device()
    &&& after.target() == before.target()
    &&& match result {
        Ok(file) => fresh(before.stdio(),Some(file)) && file.object@ == before.null_device()
            && file.writer == (flags == 0x80001) && after.stdio() == adopt(before.stdio(),Some(file)),
        Err(_) => after.stdio() == before.stdio(),
    }
}

fn open_once<K: Linux>(io: &mut K, path: &[u8], flags: i32, mode: i32) -> (r: Result<FileDesc,K::Error>)
    requires path@ == b"/dev/null"@, flags == 0x80000 || flags == 0x80001,
        mode == 0o666, occupied(old(io).stdio(),3),
    ensures null_state(old(io),final(io),flags,r),
        final(io).null_attempts() == old(io).null_attempts().push((null_call(old(io).target(),path@,flags),open_reply::<K>(r))),
        open_reply::<K>(r) == Reply::Error(4) ==> final(io).open_interruptions() < old(io).open_interruptions(),
{
    let target = io.open_target();
    let abi = match target { OpenTarget::Gnu(abi) | OpenTarget::Musl(abi) => abi };
    let flags_u32 = flags as u32;
    let tmpfile = if matches!(abi, Abi::Arm) { 0o20040000u32 } else { 0o20200000u32 };
    assert((flags_u32 & 0o100u32) == 0 && (flags_u32 & tmpfile) != tmpfile &&
        (flags_u32 & 0x80000u32) == 0x80000u32) by(bit_vector)
        requires flags_u32 == 0x80000u32 || flags_u32 == 0x80001u32,
            tmpfile == 0o20040000u32 || tmpfile == 0o20200000u32;
    let raw = match target {
        OpenTarget::Gnu(abi) => include!(concat!(env!("NATIVE_PIPES"), "/gnu-open.rs")),
        OpenTarget::Musl(abi) => include!(concat!(env!("NATIVE_PIPES"), "/musl-open.rs")),
    };
    assert(io.null_attempts() == old(io).null_attempts().push((null_call(old(io).target(),path@,flags),fd_word(raw.word))));
    let (value,error) = match target {
        OpenTarget::Gnu(_) => gnu_return(raw.word),
        OpenTarget::Musl(_) => musl_return(raw.word),
    };
    match cvt_open(value,error) {
        Ok(slot) => Ok(FileDesc {
            slot,
            object: Ghost(io.null_device()),
            description: raw.description,
            writer: flags == 0x80001,
        }),
        Err(errno) => Err(io.from_raw_error(errno)),
    }
}

}

#[verus_spec(r =>
    requires path@ == b"/dev/null"@, flags == 0x80000 || flags == 0x80001,
        mode == 0o666, occupied(old(io).stdio(),3),
    ensures open_finished(null_call(old(io).target(),path@,flags),old(io).null_attempts(),
            final(io).null_attempts(),open_reply::<K>(r)), null_state(old(io),final(io),flags,r),
)]
fn retry_null<K: Linux>(
    io: &mut K,
    path: &[u8],
    flags: i32,
    mode: i32,
) -> Result<FileDesc, K::Error> {
    proof_decl! { let ghost start = io.null_attempts(); let ghost call = null_call(io.target(),path@,flags); }
    include!(concat!(env!("NATIVE_PIPES"), "/null-retry.rs"))
}

#[verus_spec(r =>
    requires path@ == b"/dev/null"@, opts.unchanged_defaults(), opts.read != opts.write,
        occupied(old(io).stdio(),3),
    ensures open_finished(null_call(old(io).target(),path@,if opts.read { 0x80000 } else { 0x80001 }),
        old(io).null_attempts(),final(io).null_attempts(),open_reply::<K>(r)),
        null_state(old(io),final(io),if opts.read { 0x80000 } else { 0x80001 },r),
)]
fn open_null<K: Linux>(io: &mut K, path: &[u8], opts: &OpenOptions) -> Result<FileDesc, K::Error> {
    let access = opts.access().unwrap();
    let creation = opts.creation().unwrap();
    proof! {
        assert((0x80000i32 | 1i32 | 0i32 | (0i32 & !0o10000003i32)) == 0x80001i32) by (bit_vector);
        assert((0x80000i32 | 0i32 | 0i32 | (0i32 & !0o10000003i32)) == 0x80000i32) by (bit_vector);
    }
    include!(concat!(env!("NATIVE_PIPES"), "/null-open.rs"))
}

#[verus_spec(r =>
    requires occupied(old(io).stdio(),3),
    ensures match r {
            Ok((child,parent)) => parent_pipe(*stdio,readable,child,parent)
                && peers(old(io).stdio(),final(io).stdio(),child,parent)
                && final(io).allocated() == old(io).allocated() + allocated_pipe(parent),
            Err(_) => final(io).allocated() == old(io).allocated() && final(io).stdio() == old(io).stdio(),
        },
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
)]
fn to_child_stdio<K: Linux>(
    io: &mut K,
    stdio: &Stdio,
    readable: bool,
) -> Result<(ChildStdio, Option<FileDesc>), K::Error> {
    proof_decl! { let ghost before = io.stdio(); }
    let result = include!(concat!(env!("NATIVE_PIPES"), "/stdio.rs"));
    proof! {
        if let Ok((ref child,ref parent)) = result {
            if let Some(p) = parent {
                if let Some(c) = child.owned() {
                    assert(adopt(adopt(before,Some(c)),Some(*p)) =~= adopt(adopt(before,Some(*p)),Some(c)));
                }
            }
            prepared_pair(before,io.stdio(),*child,*parent);
        }
    }
    result
}

verus! {

impl StdioPipes {
    spec fn owners(self) -> Seq<Option<FileDesc>> { seq![self.stdin,self.stdout,self.stderr] }
}

impl ChildPipes {
    spec fn owners(self) -> Seq<Option<FileDesc>> { seq![self.stdin.owned(),self.stdout.owned(),self.stderr.owned()] }
}

spec fn leaf_set(owner: Option<FileDesc>) -> Set<u32> {
    match owner { Some(fd) => set![fd.slot as u32], None => Set::empty() }
}

spec fn slots(owners: Seq<Option<FileDesc>>) -> ISet<u32> {
    ISet::new(|slot:u32| exists|i:int| 0 <= i < owners.len() && #[trigger] leaf_set(owners[i]).contains(slot))
}

spec fn without(table: DescriptorTable, slots: ISet<u32>) -> DescriptorTable {
    Map::new(table.dom().filter(|slot:u32| !slots.contains(slot)), |slot:u32| table[slot])
}

spec fn exclusive(table: DescriptorTable, owners: Seq<Option<FileDesc>>) -> bool {
    &&& forall|i:int| 0 <= i < owners.len() ==> bound_owner(table,#[trigger] owners[i])
    &&& forall|i:int,j:int| 0 <= i < j < owners.len() ==>
        (#[trigger] leaf_set(owners[i])).disjoint(#[trigger] leaf_set(owners[j]))
}

spec fn setup_inventory(before: DescriptorTable, after: DescriptorTable, ours: StdioPipes, theirs: ChildPipes) -> bool {
    let owners = theirs.owners() + ours.owners();
    &&& exclusive(after,owners)
    &&& slots(owners).disjoint(before.dom().to_iset())
    &&& without(after,slots(owners)) == before
    &&& occupied(before,3) ==> occupied(after,3)
}

proof fn account(s0: DescriptorTable, s1: DescriptorTable, s2: DescriptorTable, s3: DescriptorTable,
    ours: StdioPipes, theirs: ChildPipes,
)
    requires peers(s0,s1,theirs.stdin,ours.stdin),
        peers(s1,s2,theirs.stdout,ours.stdout), peers(s2,s3,theirs.stderr,ours.stderr),
    ensures setup_inventory(s0,s3,ours,theirs),
{
    let owners = theirs.owners() + ours.owners();
    let live = slots(owners);
    assert forall|i:int| 0 <= i < owners.len() implies bound_owner(s3,#[trigger] owners[i]) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
        assert(owners[i] == if i < 3 { theirs.owners()[i] } else { ours.owners()[i-3] });
    }
    assert forall|i:int,j:int| 0 <= i < j < owners.len() implies
        (#[trigger] leaf_set(owners[i])).disjoint(#[trigger] leaf_set(owners[j])) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        assert(j == 1 || j == 2 || j == 3 || j == 4 || j == 5);
        assert(owners[i] == if i < 3 { theirs.owners()[i] } else { ours.owners()[i-3] });
        assert(owners[j] == if j < 3 { theirs.owners()[j] } else { ours.owners()[j-3] });
    }
    assert forall|fd:u32| live.contains(fd) implies !s0.contains_key(fd) by {
        let i = choose|i:int| 0 <= i < owners.len() && #[trigger] leaf_set(owners[i]).contains(fd);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
        assert(owners[i] == if i < 3 { theirs.owners()[i] } else { ours.owners()[i-3] });
    }
    assert forall|fd:u32| !live.contains(fd) implies {
        &&& s3.contains_key(fd) == s0.contains_key(fd)
        &&& s0.contains_key(fd) ==> s3[fd] == s0[fd]
    } by {
        assert(owners[0] == theirs.stdin.owned() && owners[1] == theirs.stdout.owned() && owners[2] == theirs.stderr.owned());
        assert(owners[3] == ours.stdin && owners[4] == ours.stdout && owners[5] == ours.stderr);
        assert(!leaf_set(owners[0]).contains(fd) && !leaf_set(owners[1]).contains(fd) && !leaf_set(owners[2]).contains(fd));
        assert(!leaf_set(owners[3]).contains(fd) && !leaf_set(owners[4]).contains(fd) && !leaf_set(owners[5]).contains(fd));
    }
    assert(without(s3,live) =~= s0);
}

}

#[verus_spec(
    requires bound_owner(old(io).stdio(),owner),
    ensures final(io).stdio() == release(old(io).stdio(),owner),
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
        final(io).allocated() == old(io).allocated(),
)]
fn close_scoped<K: Linux>(io: &mut K, owner: Option<FileDesc>) {
    if let Some(owner) = owner {
        include!(concat!(env!("NATIVE_PIPES"), "/scope-drop.rs"));
    }
}

#[verus_spec(
    requires peers(before@,old(io).stdio(),child,parent),
    ensures final(io).stdio() == before@,
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
        final(io).allocated() == old(io).allocated(),
)]
fn close_pair<K: Linux>(
    io: &mut K,
    before: Ghost<DescriptorTable>,
    child: ChildStdio,
    parent: Option<FileDesc>,
) {
    let owned = match child {
        ChildStdio::Owned(fd) => Some(fd),
        _ => None,
    };
    close_scoped(io, parent);
    close_scoped(io, owned);
}

#[verus_spec(r =>
    requires occupied(old(io).stdio(),3),
    ensures match r {
        Ok((ours,theirs)) => prepared(command,default,needs_stdin,ours,theirs)
            && final(io).allocated() == old(io).allocated() + allocated_pipes(ours)
            && setup_inventory(old(io).stdio(),final(io).stdio(),ours,theirs),
        Err(_) => final(io).stdio() == old(io).stdio(),
    }, final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
)]
fn setup_io<K: Linux>(
    io: &mut K,
    command: &Command,
    default: Stdio,
    needs_stdin: bool,
) -> Result<(StdioPipes, ChildPipes), K::Error> {
    macro_rules! step {
        ($stdio:expr, $readable:literal $(; $prior:ident, $child:ident, $parent:ident)*) => {
            match to_child_stdio(io,$stdio,$readable) {
                Ok(pair) => pair,
                Err(error) => {
                    $(close_pair(io,verus_exec_expr!(Ghost($prior)),$child,$parent);)*
                    return Err(error);
                },
            }
        };
    }
    proof_decl! { let ghost s0 = io.stdio(); }
    include!(concat!(env!("NATIVE_PIPES"), "/setup.rs"))
}

verus! {

proof fn slots_append(left: Seq<Option<FileDesc>>, right: Seq<Option<FileDesc>>)
    ensures slots(left + right) =~= slots(left).union(slots(right)),
{
    assert forall|fd:u32| #[trigger] slots(left + right).contains(fd) <==>
        slots(left).contains(fd) || slots(right).contains(fd) by {
        if slots(left + right).contains(fd) {
            let i = choose|i:int| 0 <= i < (left + right).len() && #[trigger] leaf_set((left + right)[i]).contains(fd);
            if i < left.len() { assert((left + right)[i] == left[i]); }
            else { assert((left + right)[i] == right[i-left.len()]); }
        } else if slots(left).contains(fd) {
            let i = choose|i:int| 0 <= i < left.len() && #[trigger] leaf_set(left[i]).contains(fd);
            assert((left + right)[i] == left[i]);
        } else if slots(right).contains(fd) {
            let i = choose|i:int| 0 <= i < right.len() && #[trigger] leaf_set(right[i]).contains(fd);
            assert((left + right)[i+left.len()] == right[i]);
        }
    }
}

proof fn survivors(table: DescriptorTable, removed: Seq<Option<FileDesc>>, kept: Seq<Option<FileDesc>>)
    requires exclusive(table, removed + kept),
    ensures exclusive(without(table,slots(removed)),kept),
        without(without(table,slots(removed)),slots(kept)) =~= without(table,slots(removed+kept)),
{
    slots_append(removed,kept);
    assert forall|i:int| 0 <= i < kept.len() implies
        bound_owner(without(table,slots(removed)),#[trigger] kept[i]) by {
        let n = removed.len();
        assert((removed+kept)[i+n] == kept[i]);
        if let Some(fd) = kept[i] {
            let slot = fd.slot as u32;
            if slots(removed).contains(slot) {
                let j = choose|j:int| 0 <= j < removed.len() && #[trigger] leaf_set(removed[j]).contains(slot);
                assert((removed+kept)[j] == removed[j]);
                assert(leaf_set((removed+kept)[j]).disjoint(leaf_set((removed+kept)[i+n])));
                assert(leaf_set(kept[i]).contains(slot));
            }
        }
    }
    assert forall|i:int,j:int| 0 <= i < j < kept.len() implies
        (#[trigger] leaf_set(kept[i])).disjoint(#[trigger] leaf_set(kept[j])) by {
        let n = removed.len();
        assert((removed+kept)[i+n] == kept[i] && (removed+kept)[j+n] == kept[j]);
    }
    assert(without(without(table,slots(removed)),slots(kept)) =~= without(table,slots(removed+kept)));
}

proof fn closed_input_frame(table: DescriptorTable, before: DescriptorTable,
    input: Option<FileDesc>, out: Option<FileDesc>, err: Option<FileDesc>,
)
    requires exclusive(table,seq![input,out,err]), without(table,slots(seq![input,out,err])) == before,
    ensures exclusive(release(table,input),seq![out,err]),
        without(release(table,input),slots(seq![out,err])) == before,
{
    let first = seq![input];
    let rest = seq![out,err];
    assert(first + rest =~= seq![input,out,err]);
    assert forall|slot:u32| slots(first).contains(slot) <==> leaf_set(input).contains(slot) by {
        if slots(first).contains(slot) {
            let i = choose|i:int| 0 <= i < first.len() && #[trigger] leaf_set(first[i]).contains(slot);
            assert(first[i] == input);
        } else { assert(first[0] == input); }
    }
    assert(without(table,slots(first)) =~= release(table,input));
    survivors(table,first,rest);
}

// Compose the low placeholders' scope with the returned high owners. The
// reservation proof accounts for the original table plus precisely its holes.
spec fn reserved_holes(original: DescriptorTable) -> ISet<u32> {
    ISet::new(|slot:u32| slot < 3 && !original.contains_key(slot))
}

proof fn restore_closed_stdio(original: DescriptorTable, prepared: DescriptorTable,
    after: DescriptorTable, returned: Seq<Option<FileDesc>>,
)
    requires guarded(original,prepared), without(prepared,reserved_holes(original)) == original,
        exclusive(after,returned), without(after,slots(returned)) == prepared,
    ensures exclusive(without(after,reserved_holes(original)),returned),
        without(without(after,reserved_holes(original)),slots(returned)) =~= original,
        forall|slot:u32| slot < 3 ==>
            #[trigger] without(after,reserved_holes(original)).contains_key(slot) == original.contains_key(slot),
{
    let holes = reserved_holes(original);
    let restored = without(after,holes);
    assert forall|i:int| 0 <= i < returned.len() implies bound_owner(restored,#[trigger] returned[i]) by {
        if let Some(fd) = returned[i] { assert(!holes.contains(fd.slot as u32)); }
    }
    assert(without(restored,slots(returned)) =~= without(without(after,slots(returned)),holes));
    assert forall|slot:u32| slot < 3 implies
        #[trigger] restored.contains_key(slot) == original.contains_key(slot) by {
        if slots(returned).contains(slot) {
            let i = choose|i:int| 0 <= i < returned.len() && #[trigger] leaf_set(returned[i]).contains(slot);
            assert(bound_owner(after,returned[i]));
            assert(returned[i] matches Some(fd) && fd.slot as u32 == slot);
        }
    }
}

proof fn close_frame(table: DescriptorTable, owner: Option<FileDesc>, keep: Option<FileDesc>)
    requires bound_owner(table,keep), leaf_set(owner).disjoint(leaf_set(keep)),
    ensures bound_owner(release(table,owner),keep),
{
    if let (Some(fd), Some(peer)) = (owner,keep) {
        assert(leaf_set(owner).contains(fd.slot as u32) && leaf_set(keep).contains(peer.slot as u32));
    }
}

}

#[verus_spec(
    requires exclusive(old(io).stdio(),seq![stdin,stdout,stderr]),
    ensures final(io).stdio() == without(old(io).stdio(),slots(seq![stdin,stdout,stderr])),
        final(io).closed_input() == old(io).closed_input(), final(io).launches() == old(io).launches(),
        final(io).allocated() == old(io).allocated(),
)]
fn close_streams<K: Linux>(
    io: &mut K,
    stdin: Option<FileDesc>,
    stdout: Option<FileDesc>,
    stderr: Option<FileDesc>,
) {
    proof_decl! { let ghost before = io.stdio(); }
    proof! {
        let owners = seq![stdin,stdout,stderr];
        assert(owners[0] == stdin && owners[1] == stdout && owners[2] == stderr);
        close_frame(before,stdin,stdout);
        close_frame(before,stdin,stderr);
        close_frame(release(before,stdin),stdout,stderr);
    }
    close_scoped(io, stdin);
    close_scoped(io, stdout);
    close_scoped(io, stderr);
    proof! {
        let owners = seq![stdin,stdout,stderr];
        assert forall|fd:u32| #[trigger] slots(owners).contains(fd) <==>
            leaf_set(stdin).contains(fd) || leaf_set(stdout).contains(fd) || leaf_set(stderr).contains(fd) by {
            assert(owners[0] == stdin && owners[1] == stdout && owners[2] == stderr);
            if slots(owners).contains(fd) {
                let i = choose|i:int| 0 <= i < owners.len() && #[trigger] leaf_set(owners[i]).contains(fd);
                assert(i == 0 || i == 1 || i == 2);
            }
        }
        assert(io.stdio() =~= without(before,slots(owners)));
    }
}

#[verus_spec(r =>
    requires occupied(old(io).stdio(),3), setup_inventory(origin@,old(io).stdio(),ours,theirs),
    ensures match r {
        Ok((process,kept)) => kept == ours && process.pid > 0 &&
            exclusive(final(io).stdio(),ours.owners()) && without(final(io).stdio(),slots(ours.owners())) == origin@,
        Err(_) => final(io).stdio() == origin@,
    }, final(io).launches() == old(io).launches().push((theirs,match r { Ok((p,_)) => Ok(p), Err(e) => Err(e) })),
        final(io).closed_input() == old(io).closed_input(), final(io).allocated() == old(io).allocated(),
)]
fn finish_spawn<K: Linux>(
    io: &mut K,
    origin: Ghost<DescriptorTable>,
    ours: StdioPipes,
    theirs: ChildPipes,
) -> Result<(Process, StdioPipes), K::Error> {
    let launch = io.start(&theirs);
    proof! {
        let child = theirs.owners();
        let both = child + ours.owners();
        assert forall|i:int| 0 <= i < child.len() implies bound_owner(io.stdio(),#[trigger] child[i]) by {
            assert(both[i] == child[i]);
        }
        assert forall|i:int,j:int| 0 <= i < j < child.len() implies
            (#[trigger] leaf_set(child[i])).disjoint(#[trigger] leaf_set(child[j])) by {
            assert(both[i] == child[i] && both[j] == child[j]);
        }
        survivors(io.stdio(),child,ours.owners());
    }
    let child_stdin = match theirs.stdin {
        ChildStdio::Owned(fd) => Some(fd),
        _ => None,
    };
    let child_stdout = match theirs.stdout {
        ChildStdio::Owned(fd) => Some(fd),
        _ => None,
    };
    let child_stderr = match theirs.stderr {
        ChildStdio::Owned(fd) => Some(fd),
        _ => None,
    };
    close_streams(io, child_stdin, child_stdout, child_stderr);
    let p = match launch {
        Ok(p) => p,
        Err(error) => {
            close_streams(io, ours.stdin, ours.stdout, ours.stderr);
            return Err(error);
        }
    };
    include!(concat!(env!("NATIVE_PIPES"), "/spawn-success.rs"))
}

#[verus_spec(r =>
    requires occupied(old(io).stdio(),3),
    ensures r is Err ==> final(io).stdio() == old(io).stdio(),
        final(io).closed_input() == old(io).closed_input(),
        r matches Ok((process,ours)) ==> process.pid > 0 &&
            exclusive(final(io).stdio(),ours.owners()) && without(final(io).stdio(),slots(ours.owners())) == old(io).stdio() &&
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
    proof_decl! { let ghost origin = io.stdio(); }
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
    ensures r is Err ==> final(io).stdio() == old(io).stdio(),
        final(io).closed_input() == old(io).closed_input(),
        r matches Ok(child) ==> child.handle.pid > 0 &&
            exclusive(final(io).stdio(),seq![endpoint(child.stdin),endpoint(child.stdout),endpoint(child.stderr)]) &&
            without(final(io).stdio(),slots(seq![endpoint(child.stdin),endpoint(child.stdout),endpoint(child.stderr)])) == old(io).stdio() &&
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
    requires bound_owner(old(io).stdio(),endpoint(input)),
    ensures final(io).stdio() == release(old(io).stdio(),endpoint(input)),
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
    ensures r is Err ==> final(io).stdio() == old(io).stdio(),
        r matches Ok(child) ==> child.watched == *watched && !child.unrestored_stop &&
        child.handle.pid() > 0 && child.handle.stdin is None &&
        exclusive(final(io).stdio(),seq![endpoint(child.handle.stdout),endpoint(child.handle.stderr)]) &&
        without(final(io).stdio(),slots(seq![endpoint(child.handle.stdout),endpoint(child.handle.stderr)])) == old(io).stdio() &&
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
    proof_decl! { let ghost initial = io.stdio(); }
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

    spec fn owned(&self) -> Option<FileDesc> {
        match self { ChildStdio::Owned(fd) => Some(*fd), _ => None }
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
