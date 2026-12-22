//! Relate wrapper-owned descriptors to the Linux and Rust process contracts.

#[path = "native_parent.rs"]
#[verus_verify]
pub(super) mod native_parent;

use super::inheritance::{
    Descriptor, DescriptorTable, after_exec, first_vacancy, retains, transitive_retention,
};
use super::launch_channel;
use super::native_commit::{
    self, Abi, Call, Reply, current_slots, fd_reply, finished as open_finished,
};
use super::native_directory::{Slots as PhysicalSlots, descriptors};
use super::native_fcntl::Target as OpenTarget;
use super::native_stdio_guard::{self as low, Channel, LaunchError, PipeHistory};
use super::signals::UnrestoredStop;
use super::stdio_guard::{
    Cut, Slots, Supervised, admit, child_pid, extended, has_output, no_peers, occupied,
    prepared as guarded, protect, same_stdio,
};
use crate::inheritance::{Hook, HookTarget};
use crate::launch::ChildSetup;
use crate::native_delivery::Mask;
use crate::native_signals::Action;
use crate::native_task::Current;
use crate::staged::OpenFile;
use crate::std_child;
use crate::supervised_command::ChildState;
use crate::supervised_command::{self, Env};
use crate::supervision::Peer;
use std::{os::fd::OwnedFd, process::Child};
use vstd::prelude::*;

use vstd::iset::ISet;

const EINTR: i32 = 4;
const F_DUPFD_CLOEXEC: u32 = 1030;

verus! {

broadcast use {vstd::iset::group_iset_lemmas, vstd::set::group_set_lemmas};

pub(super) struct FileDesc {
    slot: i32,
    object: Ghost<int>,
    description: Ghost<int>,
    writer: bool,
}

impl FileDesc {
    pub(super) closed spec fn owned_slot(&self) -> u32 { self.slot as u32 }
    pub(super) closed spec fn owned_description(&self) -> int { self.description@ }
}

pub(super) enum Stdio {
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

pub(super) struct StdioPipes {
    stdin: Option<FileDesc>,
    stdout: Option<FileDesc>,
    stderr: Option<FileDesc>,
}

pub(super) struct ChildPipes {
    stdin: ChildStdio,
    stdout: ChildStdio,
    stderr: ChildStdio,
}

pub(super) struct Lease {
    slot: u32,
    description: Ghost<int>,
    bytes: Ghost<Seq<u8>>,
    offset: Ghost<int>,
    cloexec: Ghost<bool>,
}

impl Lease {
    // Logical observation of a response owner's existing File in the launch
    // model. No dup, open, close or new physical owner occurs at this cut.
    pub(super) closed spec fn view_of<F:OpenFile>(f:F) -> Lease {
        Lease { slot:f.slot(), description:Ghost(f.description()), bytes:Ghost(f.bytes()),
            offset:Ghost(f.offset()), cloexec:Ghost(f.close_on_exec()) }
    }

    pub(super) proof fn preserves_owner<F:OpenFile>(f:F)
        ensures ({
            let v = Self::view_of(f);
            &&& v.slot() == f.slot() && v.description() == f.description()
            &&& v.bytes() == f.bytes() && v.offset() == f.offset() && v.close_on_exec() == f.close_on_exec()
        }),
    {}

    pub(super) fn opened_directory(slot: u32, Ghost(description): Ghost<int>) -> (r: Self)
        ensures r.slot() == slot, r.description() == description, r.close_on_exec(),
    {
        Lease { slot, description: Ghost(description), bytes: Ghost(Seq::empty()), offset: Ghost(0), cloexec: Ghost(true) }
    }
}

impl OpenFile for Lease {
    closed spec fn slot(&self) -> u32 { self.slot }
    closed spec fn description(&self) -> int { self.description@ }
    closed spec fn bytes(&self) -> Seq<u8> { self.bytes@ }
    closed spec fn offset(&self) -> int { self.offset@ }
    closed spec fn close_on_exec(&self) -> bool { self.cloexec@ }
    fn raw_slot(&self) -> u32 { self.slot }
}

pub(super) enum CommandHook {
    Caller(Ghost<int>),
    Restore(crate::caller::CallerState),
    Lease(Hook<Lease>),
    Supervisor(ChildSetup<Mask,Action>),
}

pub(super) enum Capture {
    Caller(int),
    Restore(crate::caller::CallerState),
    Lease(Seq<Lease>),
    Supervisor(ChildSetup<Mask,Action>),
}

pub(super) open spec fn captured_lease(hooks: Seq<Capture>, trailing: int) -> Option<Seq<Lease>> {
    let ordinal = hooks.len() - 1 - trailing;
    if 0 <= ordinal < hooks.len() {
        match hooks[ordinal] {
            Capture::Lease(owners) => Some(owners),
            _ => None,
        }
    } else { None }
}

impl CommandHook {
    pub(super) open spec fn capture(&self) -> Capture {
        match self {
            Self::Caller(key) => Capture::Caller(key@),
            Self::Restore(state) => Capture::Restore(*state),
            Self::Lease(hook) => Capture::Lease(hook.owners()),
            Self::Supervisor(setup) => Capture::Supervisor(*setup),
        }
    }
}

pub(super) struct ChildSettings {
    pub(super) credentials: crate::command_setup::Credentials,
    pub(super) cwd: Option<Seq<u8>>,
    pub(super) env: supervised_command::Environment,
}

pub(super) type ForkFields = ((int,Option<i32>),Seq<Capture>,(Seq<u8>,crate::execvp::Words),ChildSettings);

pub(super) type LaunchImage = (Seq<Capture>,(Seq<u8>,crate::execvp::Words),ChildSettings);

pub(super) struct Command {
    pub(super) line: crate::command_runtime::CommandLine,
    pub(super) env: supervised_command::Environment,
    pub(super) saw_nul: bool,
    pub(super) credentials: crate::command_setup::Credentials,
    pub(super) cwd: Option<Vec<u8>>,
    pub(super) stdin: Option<Stdio>,
    pub(super) stdout: Option<Stdio>,
    pub(super) stderr: Option<Stdio>,
    pub(super) hooks: Vec<CommandHook>,
    pub(super) identity: Ghost<int>,
}

impl HookTarget for Command {
    type File = Lease;
    type Image = LaunchImage;

    type Streams = Streams;
    closed spec fn stdio(&self) -> Streams { settings(self,Stdio::Inherit,true) }

    open spec fn rejects_input(&self) -> bool {
        supervised_command::rejects_environment(self.saw_nul,&self.env)
    }

    open spec fn image(&self) -> LaunchImage {
        let fields = self.fork_fields();
        (fields.1,fields.2,fields.3)
    }

    open spec fn with_lease(image:LaunchImage,owners:Seq<Lease>) -> LaunchImage {
        (image.0.push(Capture::Lease(owners)),image.1,image.2)
    }

    open spec fn invocation(&self) -> (int,Option<i32>) { (self.identity@,self.pgroup()) }

    closed spec fn captures(&self) -> Seq<Seq<Lease>> {
        self.hooks@.filter(|h: CommandHook| h is Lease).map_values(|h: CommandHook| h->Lease_0.owners())
    }

    type Registration=CommandHook;
    open spec fn registrations(&self)->Seq<CommandHook> { self.hooks@ }
    open spec fn snapshot(entry:CommandHook)->Option<Hook<Lease>> {
        match entry { CommandHook::Lease(hook) => Some(hook), _ => None }
    }

    fn install(&mut self, hook: Hook<Lease>) {
        let ghost entry = CommandHook::Lease(hook);
        let ghost prior = self.hooks@;
        let ghost owners = hook.owners();
        self.hooks.push(CommandHook::Lease(hook));
        proof {
            assert(self.hooks@.drop_last() =~= prior);
            prior.lemma_filter_push(entry,|h: CommandHook| h is Lease);
            broadcast use Seq::lemma_push_map_commute;
        }
    }
}

impl Command {
    pub(super) open spec fn pgroup(&self) -> Option<i32> { self.line.pgroup() }
    pub(super) open spec fn tool_caller(&self,restore:Option<crate::caller::CallerState>) -> bool {
        let first = match restore { Some(state) => seq![Capture::Restore(state)], None => Seq::empty() };
        self.fork_fields().1 == first + self.captures().map_values(|files:Seq<Lease>| Capture::Lease(files))
    }

    pub(super) fn from_tool(
        line:crate::command_runtime::CommandLine, saw_nul:bool,
        restore:Option<crate::caller::CallerState>, staged:Option<Hook<Lease>>, identity:Ghost<int>,
    ) -> (r:Self)
        ensures r.line == line, r.saw_nul == saw_nul, r.identity@ == identity@,
            supervised_command::environment(&r.env,None), r.pgroup() == line.pgroup() && r.cwd is None,
            r.credentials.uid is None && r.credentials.gid is None,
            r.stdin is None && r.stdout is None && r.stderr is None,
            r.tool_caller(restore),
            r.hooks@.len() == (if restore is Some {1nat} else {0nat}) + (if staged is Some {1nat} else {0nat}),
            r.captures() == match staged { Some(hook) => seq![hook.owners()], None => Seq::empty() },
    {
        let mut hooks = Vec::new();
        if let Some(state) = restore {
            let ghost prior = hooks@;
            hooks.push(CommandHook::Restore(state));
            proof { prior.lemma_filter_push(CommandHook::Restore(state),|h:CommandHook| h is Lease); }
        }
        let ghost caller = hooks@;
        proof {
            assert(caller.filter(|h:CommandHook| h is Lease) =~= Seq::<CommandHook>::empty());
        }
        if let Some(hook) = staged {
            let ghost entry = CommandHook::Lease(hook);
            hooks.push(CommandHook::Lease(hook));
            proof {
                caller.lemma_filter_push(entry,|h:CommandHook| h is Lease);
                broadcast use Seq::lemma_push_map_commute;
                assert(hooks@.filter(|h:CommandHook| h is Lease) =~= seq![entry]);
            }
        }
        let result = Self { line, env:supervised_command::Environment::inherited(), saw_nul,
            credentials:crate::command_setup::Credentials { uid:None,gid:None },
            cwd:None,stdin:None,stdout:None,stderr:None,hooks,identity };
        proof {
            let prefix = match restore { Some(state) => seq![Capture::Restore(state)], None => Seq::empty() };
            assert(result.fork_fields().1 =~=
                prefix + result.captures().map_values(|files:Seq<Lease>| Capture::Lease(files)));
        }
        result
    }

    pub(super) proof fn vacant(&self,i:int,table:DescriptorTable,slot:u32)
        requires crate::inheritance::captured_bindings(self.captures(),table), !table.contains_key(slot),
            0 <= i < self.hooks@.len(), self.hooks@[i] is Lease,
        ensures !crate::inheritance::captured(self.hooks@[i]->Lease_0.owners(),slot),
    {
        let lease=|h:CommandHook| h is Lease;
        self.hooks@.lemma_filter_contains(lease,i);
        let hooks=self.hooks@.filter(lease);
        let k=choose|k:int| 0 <= k < hooks.len() && hooks[k]==self.hooks@[i];
        assert(self.captures()[k]==self.hooks@[i]->Lease_0.owners());
    }

    pub(super) open spec fn lease_hook(&self,trailing:int) -> Option<Seq<Lease>> {
        captured_lease(self.fork_fields().1,trailing)
    }

    pub(super) proof fn preserves_captures(&self, prior: &Self, entry: CommandHook)
        requires !(entry is Lease), self.hooks@ == prior.hooks@.push(entry),
        ensures self.captures() == prior.captures(),
    {
        prior.hooks@.lemma_filter_push(entry,|h: CommandHook| h is Lease);
    }

    pub(super) open spec fn fork_fields(&self) -> ForkFields {
        (self.invocation(),self.hooks@.map_values(|entry:CommandHook| entry.capture()),
            (self.line.program(),self.line.argv()),
            ChildSettings { credentials:self.credentials, cwd:self.cwd_bytes(), env:self.env })
    }

    pub(super) open spec fn cwd_bytes(&self) -> Option<Seq<u8>> {
        match &self.cwd { Some(path) => Some(path@), None => None }
    }

    pub(super) fn program_word(&self) -> (name: &[u8])
        ensures name@ == self.line.program(),
    {
        self.line.get_program_cstr()
    }

    pub(super) fn get_cwd(&self) -> (r: Option<&[u8]>)
        ensures self.cwd_bytes() == match r { Some(path) => Some(path@), None => None },
    {
        match &self.cwd { Some(path) => Some(path.as_slice()), None => None }
    }

    pub(super) open spec fn unchanged_except_validation(&self, after: &Self) -> bool {
        *after == (Self { saw_nul: after.saw_nul, ..*self })
    }
}

pub(super) struct Process {
    pid: i32,
    origin: Ghost<Channel>,
}

impl Process {
    pub(super) closed spec fn channel(&self) -> Channel { self.origin@ }

    pub(super) closed spec fn key(&self) -> (int,i32) { (self.fork_origin().0.0,self.pid) }

    pub(super) closed spec fn fork_origin(&self) -> launch_channel::ForkOrigin { self.channel().origin()->Some_0 }

    pub(super) closed spec fn fork_fields(&self) -> ForkFields { self.fork_origin().1 }

    pub(super) closed spec fn streams(&self) -> ChildPipes { self.fork_origin().5 }

    pub(super) closed spec fn fork_table(&self) -> DescriptorTable { self.fork_origin().2 }

    pub(super) closed spec fn environment(&self) -> Option<Env> { self.fork_origin().4 }

    pub(super) closed spec fn fork_mask(&self) -> crate::fork_mask::Receipt { self.channel().mask()->Some_0 }

    #[verifier::type_invariant]
    pub(super) closed spec fn fork_observed(&self) -> bool {
        self.channel().admits(self.key()) && self.channel().mask() is Some
            && launch_channel::reports_fork(self.fork_mask(),Ok(self.pid))
    }

    pub(super) proof fn observed_fork(&self)
        requires self.fork_observed(),
        ensures self.fork_origin().0 == self.key(),
            crate::fork_mask::captured(self.fork_mask()), self.fork_mask().fork.1 == Ok(self.key().1),
    {}
}

// The actor connects the birth and descriptor receipt to the returned
// Child's PID, parent pipe slots and requested group.
pub(super) struct ChildReceipt {
    process: Process,
    pipes: StdioPipes,
}

impl ChildReceipt {
    pub(crate) closed spec fn input_bound(&self,table:DescriptorTable) -> bool {
        bound_owner(table,self.pipes.stdin)
    }

    pub(crate) closed spec fn input_retired<K:Linux>(&self,before:&K,after:&K) -> bool {
        let input=self.pipes.stdin;
        &&& after.table()==release(before.table(),input)
        &&& native_commit::retains(before,after)
        &&& current_slots(after)==release(current_slots(before),input)
        &&& match input {
            Some(end) => low::retired(before,after,end.slot),
            None => native_commit::unchanged_history(before,after),
        }
        &&& after.pipe_history()==before.pipe_history()
    }

    pub(crate) closed spec fn peers(&self) -> (Peer,Peer) {
        (peer(self.pipes.stdout),peer(self.pipes.stderr))
    }

    pub(crate) closed spec fn closed_input(&self) -> bool { self.pipes.stdin is None }

    pub(super) closed spec fn owns(&self, child: &Child) -> bool {
        &&& launch_channel::channel_endpoints(self.process.channel().begin,self.process.channel().end)
            matches Some(ends) && std_child::fork_point(child) == Some((self.process.key(),ends))
        &&& self.process.key().1 == std_child::pid(child)
        &&& self.pipes.slots() == std_child::pipes(child)
        &&& self.process.fork_fields().0.1 == std_child::launch_configuration(child).0
    }

    pub(super) closed spec fn without_input(&self) -> Self {
        Self { process: self.process, pipes: StdioPipes { stdin: None, ..self.pipes } }
    }

    pub(super) proof fn closed_input_of(&self, before: &Child, after: &Child)
        requires self.owns(before), std_child::pid(after) == std_child::pid(before),
            std_child::fork_point(after) == std_child::fork_point(before),
            std_child::pipes(after) == (None,std_child::pipes(before).1,std_child::pipes(before).2),
            std_child::launch_configuration(after) == std_child::launch_configuration(before),
        ensures self.without_input().owns(after),
    {}
}

pub(crate) struct Spawned {
    handle: Child,
    receipt: Ghost<ChildReceipt>,
}

spec fn process(child: &Spawned) -> Process { child.receipt@.process }
spec fn parent_pipes(child: &Spawned) -> StdioPipes { child.receipt@.pipes }
spec fn pid(child: &Spawned) -> i32 { process(child).key().1 }

pub(super) type LinuxChild<M> = Supervised<M, i32>;

spec fn new_pair(reader: FileDesc, writer: FileDesc) -> bool {
    &&& reader.object@ == writer.object@ && reader.description@ != writer.description@
    &&& reader.slot >= 0 && writer.slot >= 0 && reader.slot != writer.slot
    &&& !reader.writer && writer.writer
}

spec fn adopt_marked(table: DescriptorTable, fd: FileDesc) -> DescriptorTable {
    table.insert(fd.slot as u32,Descriptor { description:fd.description@, close_on_exec:true })
}

spec fn release<V>(table: Map<u32,V>, owner: Option<FileDesc>) -> Map<u32,V> {
    match owner { Some(fd) => table.remove(fd.slot as u32), None => table }
}

spec fn fresh(table: DescriptorTable, owner: Option<FileDesc>) -> bool {
    owner matches Some(fd) ==> fd.slot >= 0 && !table.contains_key(fd.slot as u32)
}

spec fn bound_owner(table: DescriptorTable, owner: Option<FileDesc>) -> bool {
    owner matches Some(fd) ==> fd.slot >= 0 && table.contains_key(fd.slot as u32)
        && table[fd.slot as u32].description == fd.description@
}

pub(super) open spec fn libc_call(target:OpenTarget, path:Seq<u8>, flags:i32, mode:u32) -> Call {
    match target {
        OpenTarget::Gnu(abi) => Call::Open(if abi is Arm { 56 } else { 257 },Some(-100i32),path,flags as u32,mode),
        OpenTarget::Musl(abi) => native_commit::open_call(abi,path,flags as u32,mode),
    }
}

pub(super) open spec fn device_call(target:OpenTarget, path:Seq<u8>, flags:i32) -> Call {
    libc_call(target,path,flags,0)
}

spec fn open_reply<K: Linux>(result: Result<FileDesc,K::Error>) -> Reply {
    match result { Ok(fd) => Reply::Opened(fd.slot), Err(error) => Reply::Error(error.os_errno()->Some_0) }
}

pub(super) open spec fn repeated_cloexec_call(target:OpenTarget, reply:Reply) -> Option<Call> {
    match (target,reply) {
        (OpenTarget::Musl(abi),Reply::Opened(fd)) =>
            Some(Call::SetFlags(super::native_fcntl::call(abi,fd,2,1).opcode,fd,1)),
        _ => None,
    }
}

pub(super) open spec fn device_terminal(target:OpenTarget, path:Seq<u8>, flags:i32, previous:Seq<(Call,Reply)>,
    observed:Seq<(Call,Reply)>, reply:Reply) -> bool
{
    &&& open_finished(device_call(target,path,flags),previous,
        device_attempts(target,observed,reply),reply)
    &&& repeated_cloexec_recorded(target,observed,reply)
}

pub(super) open spec fn device_attempts(target:OpenTarget, observed:Seq<(Call,Reply)>, reply:Reply) -> Seq<(Call,Reply)> {
    if repeated_cloexec_call(target,reply) is Some { observed.drop_last() } else { observed }
}

pub(super) open spec fn repeated_cloexec_recorded(target:OpenTarget, observed:Seq<(Call,Reply)>, reply:Reply) -> bool {
    repeated_cloexec_call(target,reply) matches Some(flag) ==>
        observed.last().0 == flag && (observed.last().1 is Done || observed.last().1 is Error)
}

pub(super) open spec fn device_cut<K: Linux>(before:&K, after:&K, path:Seq<u8>, flags:i32, reply:Reply)
    -> bool
{
    let end = device_attempts(before.target(),after.history(),reply).len() as int;
    let slots = current_slots(before);
    &&& native_commit::retains(before,after)
    &&& native_commit::allocated(slots,current_slots(after),device_call(before.target(),path,flags),reply)
    &&& forall|i:int| before.history().len() <= i < end ==> #[trigger] after.slots_at(i) == slots
    &&& current_slots(after) == after.slots_at(end)
    &&& reply matches Reply::Opened(fd) ==> first_vacancy(descriptors(slots),0,fd as u32)
        && current_slots(after)[fd as u32].directory is None
}

pub(super) open spec fn device_opened<K: Linux>(
    before:&K, after:&K, path:Seq<u8>, flags:i32, result:Result<i32,i32>,
) -> bool {
    &&& device_cut(before,after,path,flags,fd_reply(result))
    &&& device_terminal(before.target(),path,flags,before.history(),after.history(),fd_reply(result))
    &&& after.pipe_history() == before.pipe_history()
    &&& after.null_device() == before.null_device()
    &&& after.checks_ub() == before.checks_ub()
}

spec fn pipe_call(target: OpenTarget, flags:i32) -> Call {
    Call::Pipe2(if target.abi() is Arm { 59 } else { 293 },flags)
}

spec fn legacy_pipe_call(target:OpenTarget) -> Call {
    if target.abi() is Arm { Call::Pipe2(59,0) } else { Call::Pipe(22) }
}

spec fn pipe_setfd(target:OpenTarget, fd:i32) -> Call {
    Call::SetFlags(if target.abi() is Arm { 25 } else { 72 },fd,1)
}

spec fn pipe_layout<K: low::Linux>(before:&K, after:&K, reply:Reply) -> bool {
    let old_slots = current_slots(before);
    let new_slots = current_slots(after);
    &&& after.pipe_history().launches == before.pipe_history().launches
    &&& match reply {
        Reply::PipeEnds(rd,wr) => {
            let read = new_slots[rd as u32];
            let write = new_slots[wr as u32];
            let object = after.pipe_history().allocated.last();
            &&& rd >= 0 && wr >= 0 && rd != wr
            &&& !old_slots.contains_key(rd as u32) && !old_slots.contains_key(wr as u32)
            &&& read.directory is None && write.directory is None
            &&& read.descriptor.description != write.descriptor.description
            &&& forall|i:u32| #[trigger] old_slots.contains_key(i) ==>
                old_slots[i].descriptor.description != read.descriptor.description
                && old_slots[i].descriptor.description != write.descriptor.description
            &&& new_slots == old_slots.insert(rd as u32,read).insert(wr as u32,write)
            &&& !before.pipe_history().allocated.contains(object)
            &&& after.pipe_history().allocated == before.pipe_history().allocated.push(object)
        },
        _ => new_slots == old_slots && after.pipe_history().allocated == before.pipe_history().allocated,
    }
}

spec fn pipe_effect<K: low::Linux>(
    before:&K, after:&K, reply:Reply, read_marked:bool, write_marked:bool,
) -> bool {
    &&& pipe_layout(before,after,reply)
    &&& reply matches Reply::PipeEnds(rd,wr) ==>
        current_slots(after)[rd as u32].descriptor.close_on_exec == read_marked
        && current_slots(after)[wr as u32].descriptor.close_on_exec == write_marked
}

spec fn duplicate_call(target:OpenTarget, source:i32, command:u32, minimum:i32) -> Call {
    Call::Duplicate(if target.abi() is Arm { 25 } else { 72 },source,command,minimum)
}

spec fn pipe_route<K:low::Linux>(before:&K, after:&K, reply:Reply) -> bool {
    let cut = before.history().len() as int;
    let call = pipe_call(before.target(),524288);
    let primary = after.history()[cut];
    &&& native_commit::retains(before,after)
    &&& if before.target() is Musl && primary == (call,Reply::Error(38)) {
        &&& after.history()[cut+1] == (legacy_pipe_call(before.target()),reply)
        &&& match reply {
            Reply::PipeEnds(rd,wr) => {
                let (read_call,read_reply) = after.history()[cut+2];
                let (write_call,write_reply) = after.history()[cut+3];
                &&& after.history().len() == cut + 4
                &&& read_call == pipe_setfd(before.target(),rd)
                &&& write_call == pipe_setfd(before.target(),wr)
                &&& pipe_effect(before,after,reply,read_reply is Done,write_reply is Done)
            },
            _ => after.history().len() == cut + 2 && pipe_effect(before,after,reply,false,false),
        }
    } else {
        &&& primary == (call,reply)
        &&& after.history().len() == cut + 1
        &&& pipe_effect(before,after,reply,true,true)
    }
}

pub(super) trait Linux: low::Linux {
    spec fn null_device(&self) -> int;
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
            && file.slot >= 0 && file.writer != readable),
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

type Pair = (ChildStdio,Option<FileDesc>);
pub(super) type Streams = (Stdio,Stdio,Stdio);

// Each cut uses the existing native operation and its actual returned owners.
spec fn transfer<K:Linux>(a:&K,b:&K,setting:Stdio,read:bool,r:Result<Pair,K::Error>) -> bool {
    &&& native_commit::retains(a,b)
    &&& route(a,b,setting,read,r)
    &&& match r {
        Ok((child,parent)) => parent_pipe(setting,read,child,parent) && acquired(a.table(),b.table(),seq![child.owned(),parent]),
        Err(e) => low::descriptor_failure(a.history().len(),b,e) && b.table() == a.table(),
    }
}

#[verifier::opaque]
spec fn route<K:Linux>(a:&K,b:&K,setting:Stdio,read:bool,r:Result<Pair,K::Error>) -> bool {
    let file = match r { Ok((child,_)) => Ok(child.owned()->Some_0), Err(e) => Err(e) };
    match setting {
        Stdio::Inherit => *a == *b && r is Ok,
        Stdio::Fd(fd) if fd.slot >= 3 => *a == *b && r is Ok,
        Stdio::Fd(fd) | Stdio::StaticFd(fd) => fd.slot >= 0 && duplicate_effect(a,b,fd,file),
        Stdio::Null => {
            let flags = if read { 0x80000 } else { 0x80001 };
            null_state(a,b,flags,file) && device_terminal(a.target(),b"/dev/null"@,flags,
                a.history(),b.history(),open_reply::<K>(file))
        },
        Stdio::MakePipe => pipe_route(a,b,match r {
            Ok((child,parent)) => {
                let c = child.owned()->Some_0.slot;
                let p = parent->Some_0.slot;
                if read { Reply::PipeEnds(c,p) } else { Reply::PipeEnds(p,c) }
            },
            Err(e) => Reply::Error(e.os_errno()->Some_0),
        }),
    }
}

spec fn retired_owner<K:Linux>(a:&K,b:&K,end:Option<FileDesc>) -> bool {
    match end { None => *a == *b, Some(fd) => low::retired(a,b,fd.slot) }
}

spec fn pair_cut<K:Linux>(a:&K,mid:&K,b:&K,pair:Pair) -> bool {
    retired_owner(a,mid,pair.1) && retired_owner(mid,b,pair.0.owned())
}

spec fn retired_pair<K:Linux>(a:&K,b:&K,pair:Pair) -> bool {
    exists|mid:K| #[trigger] pair_cut(a,&mid,b,pair)
}

// A contiguous stdin, stdout, stderr prefix. A failure unwinds exactly
// the already-owned pairs in reverse order, parent before child.
spec fn partition<K:Linux>(settings:Streams,a:&K,b:&K,r:Result<(StdioPipes,ChildPipes),K::Error>,
    cuts:Seq<(K,Result<Pair,K::Error>)>,drops:Seq<K>) -> bool {
    let n = cuts.len();
    &&& 1 <= n <= 3
    &&& transfer(a,&cuts[0].0,settings.0,true,cuts[0].1)
    &&& n > 1 ==> cuts[0].1 is Ok && transfer(&cuts[0].0,&cuts[1].0,settings.1,false,cuts[1].1)
    &&& n > 2 ==> cuts[1].1 is Ok && transfer(&cuts[1].0,&cuts[2].0,settings.2,false,cuts[2].1)
    &&& match r {
        Ok((ours,theirs)) => n == 3 && cuts[2].0 == *b && drops.len() == 0
            && cuts[0].1 == Ok((theirs.stdin,ours.stdin))
            && cuts[1].1 == Ok((theirs.stdout,ours.stdout))
            && cuts[2].1 == Ok((theirs.stderr,ours.stderr)),
        Err(e) => {
            let unwind = seq![cuts.last().0] + drops;
            &&& cuts.last().1 == Err(e) && unwind.len() == n && unwind.last() == *b
            &&& n > 1 ==> retired_pair(&unwind[0],&unwind[1],cuts[n-2].1->Ok_0)
            &&& n > 2 ==> retired_pair(&unwind[1],&unwind[2],cuts[0].1->Ok_0)
        },
    }
}

spec fn ordered<K:Linux>(settings:Streams,a:&K,b:&K,r:Result<(StdioPipes,ChildPipes),K::Error>) -> bool {
    exists|cuts,drops| #[trigger] partition(settings,a,b,r,cuts,drops)
}

spec fn settings(command:&Command,default:Stdio,needs_stdin:bool) -> Streams {
    (selected(command.stdin,if needs_stdin { default } else { Stdio::Null }),
        selected(command.stdout,default),selected(command.stderr,default))
}

spec fn prepared(command: &Command, default: Stdio, needs_stdin: bool, ours: StdioPipes, theirs: ChildPipes) -> bool {
    let (input,output,error) = settings(command,default,needs_stdin);
    &&& parent_pipe(input,true,theirs.stdin,ours.stdin)
    &&& parent_pipe(output,false,theirs.stdout,ours.stdout)
    &&& parent_pipe(error,false,theirs.stderr,ours.stderr)
}

pub(super) closed spec fn peers_above_stdio(theirs: ChildPipes) -> bool {
    forall|i:int| 0 <= i < 3 ==> ((#[trigger] theirs.sources()[i]) matches Some(fd) ==> fd >= 3)
}

spec fn allocated_pipe(parent: Option<FileDesc>) -> Seq<int> {
    match parent { Some(pipe) => seq![pipe.object@], None => Seq::empty() }
}

spec fn allocated_pipes(ours: StdioPipes) -> Seq<int> {
    allocated_pipe(ours.stdin) + allocated_pipe(ours.stdout) + allocated_pipe(ours.stderr)
}

impl FileDesc {
    #[verifier::type_invariant]
    spec fn live_fd(&self) -> bool { self.slot >= 0 }
}

// The raw duplicate reply owns the new description. Musl repeats the
// close-on-exec mark on success. Only its plain F_DUPFD fallback depends
// on that second syscall to set the flag.
spec fn duplicate_end(target:OpenTarget, trace:Seq<(Call,Reply)>, call:Call, reply:Reply,
    atomic:bool, marked:bool) -> bool {
    &&& trace[0] == (call,reply)
    &&& trace.len() == if repeated_cloexec_call(target,reply) is Some { 2nat } else { 1nat }
    &&& repeated_cloexec_recorded(target,trace,reply)
    &&& marked == (reply is Opened && (atomic || trace.last().1 is Done))
}

spec fn duplicate_history(target:OpenTarget, trace:Seq<(Call,Reply)>, source:i32, reply:Reply, marked:bool) -> bool {
    let call = duplicate_call(target,source,F_DUPFD_CLOEXEC,3);
    if target is Musl && trace[0] == (call,Reply::Error(22)) {
        &&& trace[1].0 == duplicate_call(target,source,F_DUPFD_CLOEXEC,0)
        &&& match trace[1].1 {
            Reply::Error(22) => duplicate_end(target,trace.skip(2),duplicate_call(target,source,0,3),reply,false,marked)
                && trace.len() >= 3,
            Reply::Opened(fd) => reply == Reply::Error(22) && !marked && trace.len() == 3
                && trace[2].0 == super::native_direct_output::close_call(target.abi(),fd),
            Reply::Error(_) => reply == Reply::Error(22) && !marked && trace.len() == 2,
            _ => false,
        }
    } else { duplicate_end(target,trace,call,reply,true,marked) }
}

#[verifier::spinoff_prover]
proof fn musl_duplicate_after_failed_mark()
    ensures ({
        let target = OpenTarget::Musl(Abi::Arm);
        let trace = seq![(duplicate_call(target,0,F_DUPFD_CLOEXEC,3),Reply::Error(22)),
            (duplicate_call(target,0,F_DUPFD_CLOEXEC,0),Reply::Error(22)),
            (duplicate_call(target,0,0,3),Reply::Opened(3)),(pipe_setfd(target,3),Reply::Error(5))];
        duplicate_history(target,trace,0,Reply::Opened(3),false)
            && !duplicate_history(target,trace,0,Reply::Opened(3),true)
    }),
{}

spec fn duplicate_effect<K:Linux>(before:&K, after:&K, source:FileDesc, r:Result<FileDesc,K::Error>) -> bool {
    let marked = r matches Ok(copy) && current_slots(after)[copy.slot as u32].descriptor.close_on_exec;
    &&& native_commit::retains(before,after)
    &&& after.pipe_history() == before.pipe_history()
    &&& duplicate_history(before.target(),after.history().skip(before.history().len() as int),source.slot,open_reply::<K>(r),marked)
    &&& match r {
        Ok(copy) => {
            &&& same_description(source,copy) && fresh(before.table(),Some(copy))
            &&& first_vacancy(before.table(),3,copy.slot as u32)
            &&& after.table() == before.table().insert(copy.slot as u32,Descriptor { description:copy.description@,close_on_exec:marked })
            &&& native_commit::duplicate_slots(current_slots(before),current_slots(after),source.slot,3,marked,copy.slot as i64)
        },
        Err(error) => error.os_errno() is Some && after.table() == before.table() && current_slots(after) == current_slots(before),
    }
}

spec fn null_state<K: Linux>(before: &K, after: &K, flags: i32, result: Result<FileDesc,K::Error>) -> bool {
    &&& after.pipe_history().allocated == before.pipe_history().allocated
    &&& after.pipe_history().launches == before.pipe_history().launches && after.null_device() == before.null_device()
    &&& match result {
        Ok(file) => fresh(before.table(),Some(file)) && first_vacancy(before.table(),0,file.slot as u32)
            && file.object@ == before.null_device()
            && file.writer == (flags == 0x80001) && after.table() == adopt_marked(before.table(),file),
        Err(error) => error.os_errno() is Some && after.table() == before.table(),
    }
}

impl StdioPipes {
    pub(super) closed spec fn slots(&self) -> (Option<i32>,Option<i32>,Option<i32>) {
        let slot = |end:Option<FileDesc>| match end { Some(fd) => Some(fd.slot), None => None };
        (slot(self.stdin),slot(self.stdout),slot(self.stderr))
    }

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

proof fn stream_slots(owners: Seq<Option<FileDesc>>,
    stdin: Option<FileDesc>, stdout: Option<FileDesc>, stderr: Option<FileDesc>)
    requires owners == seq![stdin,stdout,stderr],
    ensures forall|fd:u32| #[trigger] slots(owners).contains(fd) <==>
        leaf_set(stdin).contains(fd) || leaf_set(stdout).contains(fd) || leaf_set(stderr).contains(fd),
{
    assert forall|fd:u32| #[trigger] slots(owners).contains(fd) <==>
        leaf_set(stdin).contains(fd) || leaf_set(stdout).contains(fd) || leaf_set(stderr).contains(fd) by {
        assert(owners[0] == stdin && owners[1] == stdout && owners[2] == stderr);
        if slots(owners).contains(fd) {
            let i = choose|i:int| 0 <= i < owners.len() && #[trigger] leaf_set(owners[i]).contains(fd);
            assert(i == 0 || i == 1 || i == 2);
        }
    }
}

spec fn without<V>(table: Map<u32,V>, slots: ISet<u32>) -> Map<u32,V> {
    Map::new(table.dom().filter(|slot:u32| !slots.contains(slot)), |slot:u32| table[slot])
}

spec fn exclusive(table: DescriptorTable, owners: Seq<Option<FileDesc>>) -> bool {
    &&& forall|i:int| 0 <= i < owners.len() ==> bound_owner(table,#[trigger] owners[i])
    &&& forall|i:int,j:int| 0 <= i < j < owners.len() ==>
        (#[trigger] leaf_set(owners[i])).disjoint(#[trigger] leaf_set(owners[j]))
}

spec fn bindings(table: DescriptorTable, owners: Seq<Option<FileDesc>>) -> DescriptorTable {
    Map::new(table.dom().filter(|fd:u32| slots(owners).contains(fd)),|fd:u32| table[fd])
}

proof fn binding_slots(table: DescriptorTable, owners: Seq<Option<FileDesc>>)
    requires exclusive(table,owners),
    ensures forall|fd:u32| #[trigger] bindings(table,owners).contains_key(fd) <==> slots(owners).contains(fd),
{
    assert forall|fd:u32| #[trigger] bindings(table,owners).contains_key(fd) <==> slots(owners).contains(fd) by {
        if slots(owners).contains(fd) {
            let i = choose|i:int| 0 <= i < owners.len() && #[trigger] leaf_set(owners[i]).contains(fd);
            assert(bound_owner(table,owners[i]));
        }
    }
}

proof fn each_suffix_owner(table:DescriptorTable, preceding:Seq<Option<FileDesc>>, owners:Seq<Option<FileDesc>>)
    requires exclusive(table,preceding+owners),
    ensures exclusive(table,owners),
{
    let all = preceding + owners;
    let n = preceding.len() as int;
    assert forall|i:int| 0 <= i < owners.len() implies bound_owner(table,#[trigger] owners[i]) by {
        assert(all[n+i] == owners[i]);
    }
    assert forall|i:int,j:int| 0 <= i < j < owners.len() implies
        (#[trigger] leaf_set(owners[i])).disjoint(#[trigger] leaf_set(owners[j])) by {
        assert(all[n+i] == owners[i] && all[n+j] == owners[j]);
    }
}

spec fn acquired(before: DescriptorTable, after: DescriptorTable, owners: Seq<Option<FileDesc>>) -> bool {
    exclusive(after,owners) && without(after,slots(owners)) == before
}

pub(super) closed spec fn in_place_prepared<K:Linux>(command:&Command,before:&K,after:&K,
    result:Result<(StdioPipes,ChildPipes),K::Error>) -> bool {
    &&& native_commit::retains(before,after)
    &&& low::same_launches(before,after)
    &&& ordered(settings(command,Stdio::Inherit,true),before,after,result)
    &&& match result {
        Ok((ours,theirs)) => prepared(command,Stdio::Inherit,true,ours,theirs)
            && acquired(before.table(),after.table(),theirs.owners()+ours.owners())
            && after.pipe_history().allocated == before.pipe_history().allocated + allocated_pipes(ours),
        Err(error) => after.table() == before.table() && low::descriptor_failure(before.history().len(),after,error),
    }
}

// Inheriting the standard streams allocates no owners and cannot fail.
pub(super) proof fn inherit_stdio<K:Linux>(command:&Command,before:&K,after:&K,
    r:Result<(StdioPipes,ChildPipes),K::Error>)
    requires command.stdin is None, command.stdout is None, command.stderr is None,
        in_place_prepared(command,before,after,r),
    ensures *after == *before, r is Ok,
        r->Ok_0.1.sources() == seq![None::<i32>,None::<i32>,None::<i32>],
{
    reveal(route);
    let streams = settings(command,Stdio::Inherit,true);
    let (cuts,drops) = choose|cuts:Seq<(K,Result<Pair,K::Error>)>,drops:Seq<K>| partition(streams,before,after,r,cuts,drops);
    assert(cuts[0].1 is Ok && cuts[0].0 == *before);
    if cuts.len() > 1 { assert(cuts[1].1 is Ok && cuts[1].0 == *before); }
    if cuts.len() > 2 { assert(cuts[2].1 is Ok && cuts[2].0 == *before); }
    assert(cuts.last().1 is Ok) by {
        assert(cuts.len() == 1 || cuts.len() == 2 || cuts.len() == 3);
    }
    assert(r->Ok_0.1.sources() =~= seq![None::<i32>,None::<i32>,None::<i32>]);
}

pub(super) closed spec fn retire_child(table:DescriptorTable,child:&ChildPipes) -> DescriptorTable {
    without(table,slots(child.owners()))
}

pub(super) closed spec fn retire_parent(table:DescriptorTable,parent:&StdioPipes) -> DescriptorTable {
    without(table,slots(parent.owners()))
}

pub(super) open spec fn retired_stream(stream:Option<Stdio>) -> Seq<u32> {
    if let Some(Stdio::Fd(file)) = stream { seq![file.owned_slot()] } else { Seq::empty() }
}

pub(super) open spec fn retired_stdio(command:&Command) -> Seq<u32> {
    retired_stream(command.stdin) + retired_stream(command.stdout) + retired_stream(command.stderr)
}

pub(super) proof fn same_stream_owners(original:&Command,command:&Command)
    requires original.stdio()==command.stdio(),
    ensures retired_stdio(original)==retired_stdio(command),
{}

pub(super) open spec fn retire_configured_stream(table:DescriptorTable,stream:Option<Stdio>) -> DescriptorTable {
    if let Some(Stdio::Fd(fd)) = stream { table.remove(fd.owned_slot()) } else { table }
}

pub(super) open spec fn retire_configured_stdio(table:DescriptorTable,command:&Command) -> DescriptorTable {
    let after_stdin = retire_configured_stream(table,command.stdin);
    let after_stdout = retire_configured_stream(after_stdin,command.stdout);
    retire_configured_stream(after_stdout,command.stderr)
}

// Consume stdin on the descriptor actor and project the two published
// peers directly. The returned output descriptions are stable across this close.
proof fn close_input_frame(before: DescriptorTable, table: DescriptorTable,
    fork: DescriptorTable, pipes: StdioPipes,
)
    requires
        exclusive(fork,pipes.owners()),
        extended(before,bindings(fork,pipes.owners()),table),
    ensures
        bound_owner(table,pipes.stdin),
        has_output_peers(release(table,pipes.stdin),(peer(pipes.stdout),peer(pipes.stderr))),
        crate::launch::parent_without_peers(release(table,pipes.stdin),(peer(pipes.stdout),peer(pipes.stderr))) == before,
{
    let (i,o,e) = (pipes.stdin,pipes.stdout,pipes.stderr);
    let owners = pipes.owners();
    let added = bindings(fork,owners);
    binding_slots(fork,owners);
    stream_slots(owners,i,o,e);
    assert forall|j:int| 0 <= j < owners.len() implies bound_owner(table,#[trigger] owners[j]) by {
        if let Some(owner) = owners[j] {
            assert(leaf_set(owners[j]).contains(owner.slot as u32));
            assert(added.contains_key(owner.slot as u32));
        }
    }
    assert(without(table,slots(owners)) =~= before);
    assert(leaf_set(i).disjoint(leaf_set(o)) && leaf_set(i).disjoint(leaf_set(e))
        && leaf_set(o).disjoint(leaf_set(e)));
    if let Some(output) = o {
        assert(leaf_set(o).contains(output.slot as u32));
        assert(slots(owners).contains(output.slot as u32));
        assert(bound_owner(release(table,i),o));
    }
    if let Some(error) = e {
        assert(leaf_set(e).contains(error.slot as u32));
        assert(slots(owners).contains(error.slot as u32));
        assert(bound_owner(release(table,i),e));
    }
    assert(crate::launch::parent_without_peers(release(table,i),(peer(o),peer(e))) =~=
        without(table,slots(owners)));
}

// A channel result is a cut of the descriptor actor's native trace.
// Stdio setup determines the prepared endpoints. If fork creates a child,
// its recorded origin carries those endpoints and the table at birth.
spec fn spawn_order<K:Linux>(choices:Streams,invalid:bool,a:&K,b:&K,
    reply:Result<Spawned,K::Error>) -> bool {
    let log = b.pipe_history().launches;
    if invalid {
        *a == *b && reply == Err(K::Error::embedded_nul())
    } else if low::same_launches(a,b) {
        reply matches Err(e) && ordered(choices,a,b,Err(e))
    } else {
        let channel = low::last_channel(b);
        &&& log == a.pipe_history().launches.push(log.last())
        &&& match reply {
            Ok(c) => log.last() == Ok(process(&c)),
            Err(e) => log.last() matches Err((error,_)) && e == error,
        }
        &&& exists|ready:K,ours:StdioPipes,child:ChildPipes|
            #[trigger] ordered(choices,a,&ready,Ok((ours,child)))
            && acquired(a.table(),ready.table(),child.owners()+ours.owners())
            && native_commit::retains(&ready,b)
            && ready.pipe_history().launches == a.pipe_history().launches
            && ready.pipe_history().allocated == b.pipe_history().allocated
            && channel.begin == ready.trace() && channel.end == b.trace()
            && (channel.origin() matches Some(origin) ==> {
                &&& retains(ready.table(),origin.2) && origin.5 == child
                &&& launch_channel::observed_birth(&ready,b,origin,origin.0.1,channel.mask())
            })
            && (reply matches Ok(c) ==> parent_pipes(&c) == ours && process(&c).streams() == child)
    }
}

spec fn fork_report<K:Linux>(command:&Command, entry:Mask, before:PipeHistory<K::Error>,
    after:PipeHistory<K::Error>, result:Result<Process,K::Error>, issued:Option<launch_channel::ParentFork>) -> bool {
    &&& issued matches Some(token) ==> token.belongs::<K::Task>(entry)
    &&& match result {
        Ok(process) => issued matches Some(token) && token.newborn() == Some(process.key()) && process.fork_observed()
            && token.mask() == process.fork_mask() && process.fork_origin().0 == process.key()
            && process.channel().mask() == Some(token.mask()),
        Err(error) => if after.launches == before.launches { issued is None } else {
            let channel = after.launches.last()->Err_0.1;
            &&& after.launches == before.launches.push(Err((error,channel)))
            &&& channel.reports(error) && channel.mask() == match issued { Some(token) => Some(token.mask()), None => None }
            &&& channel.origin() matches Some(origin) ==> origin.1 == command.fork_fields()
                && supervised_command::environment(&command.env,origin.4)
                && (issued matches Some(token) && token.newborn() == Some(origin.0))
        },
    }
}

struct Guarded<K:Linux> {
    start: Ghost<nat>,
    entry: Ghost<Mask>,
    issued: Tracked<Option<launch_channel::ParentFork>>,
    kernel: K,
}

impl<K:Linux> Guarded<K> {
    spec fn quiet(before:&Self,after:&Self) -> bool {
        &&& native_commit::retains(&before.kernel,&after.kernel)
        &&& before.start == after.start && before.entry == after.entry && before.issued == after.issued
        &&& before.kernel.pipe_history() == after.kernel.pipe_history()
    }
    spec fn decision(&self) -> (int,Call,Reply) {
        low::decision(self.kernel.history(),self.kernel.checks_ub())
    }
}

// The Rust boundary supplies just one fork and descriptor observation. The
// reservation scope adds a prefix and suffix on the same actor to this cut.
pub(crate) closed spec fn command_returned<K:Linux>(command:&Command,before:&K,after:&K,entry:Mask,
    issued:Option<launch_channel::ParentFork>,r:Result<Spawned,K::Error>) -> bool {
    &&& native_commit::retains(before,after)
    &&& spawn_order(command.stdio(),command.rejects_input(),before,after,r)
    &&& fork_report::<K>(command,entry,before.pipe_history(),after.pipe_history(),
        match r { Ok(c) => Ok(process(&c)), Err(e) => Err(e) },issued)
    &&& if command.rejects_input() {
        *after == *before && r == Err(K::Error::embedded_nul()) && K::Error::embedded_nul().os_errno() is None
    } else {
        r matches Err(e) ==> low::same_launches(before,after)
            ==> low::descriptor_failure(before.history().len(),after,e)
    }
    &&& match r {
        Ok(c) => {
            let ours = parent_pipes(&c);
            let streams = process(&c).streams();
            &&& c.receipt@.owns(&c.handle) && pid(&c) > 0 && process(&c).fork_fields() == command.fork_fields()
            &&& supervised_command::environment(&command.env,process(&c).environment())
            &&& retains(before.table(),process(&c).fork_table()) && retains(after.table(),process(&c).fork_table())
            &&& exclusive(process(&c).fork_table(),streams.owners()+ours.owners())
            &&& after.pipe_history().allocated == before.pipe_history().allocated + allocated_pipes(ours)
            &&& prepared_fork(command,ours,streams)
            &&& extended(before.table(),bindings(process(&c).fork_table(),ours.owners()),after.table())
        },
        Err(_) => after.table() == before.table(),
    }
}

impl<K:LaunchKernel> Slots for Guarded<K> {
    type Owner = OwnedFd;
    type Child = Spawned;
    type Command = Command;
    type Error = K::Error;

    closed spec fn table(&self) -> DescriptorTable { self.kernel.table() }
    closed spec fn reserved(&self, count:u32) -> bool {
        self.start@ <= self.kernel.history().len()
            && (count > 0 ==> low::reserved(self.start@,&self.kernel,(count-1) as u32))
    }
    closed spec fn descriptor(owner: OwnedFd) -> (u32,Descriptor) { low::placeholder(&owner) }
    closed spec fn peers(child: Spawned) -> DescriptorTable { bindings(process(&child).fork_table(),parent_pipes(&child).owners()) }
    closed spec fn admitted(command: &Command) -> bool { command.hooks@.len() > 0 }
    closed spec fn same_command(before: &Command, after: &Command) -> bool {
        before.unchanged_except_validation(after)
            && after.saw_nul == supervised_command::rejects_environment(before.saw_nul,&before.env)
    }
    closed spec fn entered(before:&Self,after:&Self) -> bool { Self::quiet(before,after) }
    closed spec fn exited(before:&Self,after:&Self) -> bool {
        Self::quiet(before,after) && before.decision() == after.decision()
    }
    closed spec fn scope(before:&Self,after:&Self,cut:Cut<Self>,r:Result<Spawned,K::Error>) -> bool {
        &&& native_commit::retains(&before.kernel,&after.kernel)
        &&& match cut {
            Cut::ReservationFailed(slot) => Self::quiet(before,after) && (r matches Err(error)
                && low::descriptor_failure(before.kernel.history().len(),&after.kernel,error)
                && low::reservation_failed(&after.kernel,slot)),
            Cut::Spawned(reserved,returned) =>
                Self::quiet(before,&reserved) && Self::exited(&returned,after)
                && low::reserved(before.start@,&reserved.kernel,2),
        }
    }
    proof fn unroll(before:&Self,held:&Self,used:&Self,after:&Self,cut:Cut<Self>,r:Result<Spawned,K::Error>) {
        native_commit::retain(&before.kernel,&held.kernel,&used.kernel);
        native_commit::retain(&before.kernel,&used.kernel,&after.kernel);
        if let Cut::Spawned(reserved,returned) = cut {
            native_commit::retain(&before.kernel,&held.kernel,&reserved.kernel);
            native_commit::retain(&returned.kernel,&used.kernel,&after.kernel);
        }
    }
    closed spec fn launched(command:&Command,before:&Self,after:&Self,r:Result<Spawned,K::Error>) -> bool {
        command_returned(command,&before.kernel,&after.kernel,before.entry@,after.issued@,r)
    }

    fn reserve(&mut self, slot: u32) -> (r: Result<Option<OwnedFd>,K::Error>) {
        low::reserve(&mut self.kernel,slot)
    }

    fn release(&mut self, owner: OwnedFd) {
        low::release(&mut self.kernel,owner)
    }

    fn launch(&mut self, command: &mut Command) -> (r: Result<Spawned,K::Error>) {
        let ghost before = self.kernel.table();
        let (reply,issued) = self.kernel.command_spawn(command,self.entry);
        self.issued = issued;
        proof { if reply is Err { no_peers(before); } }
        reply
    }
}

spec fn protected<K:Linux>(before:&K,after:&K,choices:Streams,invalid:bool,cut:Cut<Guarded<K>>,
    r:Result<Spawned,K::Error>) -> bool {
    match cut {
        Cut::ReservationFailed(slot) => r matches Err(e) && slot < 3 && low::same_launches(before,after)
            && low::descriptor_failure(before.history().len(),after,e) && low::reservation_failed(after,slot),
        Cut::Spawned(a,b) =>
            native_commit::retains(before,&a.kernel) && native_commit::retains(&b.kernel,after)
            && low::reserved(before.history().len(),&a.kernel,2) && guarded(before.table(),a.kernel.table())
            && a.kernel.pipe_history() == before.pipe_history() && b.kernel.pipe_history() == after.pipe_history()
            && spawn_order(choices,invalid,&a.kernel,&b.kernel,r),
    }
}

pub(super) type Admitted = ((int,i32),(Peer,Peer));

// The stdin writer in the returned child identifies the close on the same
// actor history. The output endpoints still belong to that child.
pub(super) closed spec fn stream_setup<K:Linux>(before:&K,after:&K,choices:Streams,invalid:bool,
    result:Result<Admitted,K::Error>) -> bool {
    exists|at:K,cut,r| #[trigger] protected(before,&at,choices,invalid,cut,r)
        && native_commit::retains(&at,after) && at.pipe_history() == after.pipe_history()
        && match r {
            Ok(c) => result == Ok((process(&c).key(),(peer(parent_pipes(&c).stdout),peer(parent_pipes(&c).stderr))))
                && (low::last_origin(after) matches Some(origin)
                    && same_stdio(before.table(),origin.2) && peers_above_stdio(origin.5))
                && match parent_pipes(&c).stdin {
                    Some(fd) => low::retired(&at,after,fd.slot),
                    None => native_commit::unchanged_history(&at,after),
                },
            Err(e) => at == *after && result == Err(e),
        }
}


// A successful launch carries the actual fork table through reservation,
// stream creation, the parent-side release and supervision.
pub(super) proof fn admitted_streams<K:Linux,M>(
    before:&K,after:&K,command:&Command,stage:crate::launch::Stage<M,K::Error>,origin:launch_channel::ForkOrigin,
)
    requires crate::launch::stream_report(before,after,command.stdio(),command.rejects_input(),stage),
        stage is Spawned, low::last_origin(after) == Some(origin),
    ensures peers_above_stdio(origin.5), same_stdio(before.table(),origin.2),
{
    reveal(crate::launch::stream_report);
    let reply = crate::launch::spawn_reply(stage)->Some_0;
    let (entry,returned) = choose|entry:K,returned:K|
        #[trigger] stream_setup(&entry,&returned,command.stdio(),command.rejects_input(),reply)
        && same_stdio(before.table(),entry.table())
        && low::same_launches(&returned,after);
    assert(same_stdio(entry.table(),origin.2));
}

fn assign_start<K:Linux>(io:&mut Guarded<K>,entry:Ghost<Mask>)
    ensures final(io).kernel == old(io).kernel, final(io).entry == entry, final(io).issued@ is None,
        final(io).start@ == old(io).kernel.history().len(),
{
    io.entry = entry;
    io.issued = Tracked(None);
    io.start = Ghost(io.kernel.history().len());
}

}

verus! {

// Command::spawn owns validation, private stream preparation and the fork
// protocol. The contract relates its reply to the descriptor and fork receipts
// consumed by the wrapper, including the failure before any launch.
pub(crate) trait LaunchKernel: Linux {
    fn command_spawn(&mut self, command: &mut Command, entry: Ghost<Mask>)
        -> (returned: (Result<Spawned,Self::Error>,Tracked<Option<launch_channel::ParentFork>>))
        requires occupied(old(self).table(),3), old(command).hooks@.len() > 0,
        ensures command_returned(old(command),old(self),final(self),entry@,returned.1@,returned.0),
            old(command).unchanged_except_validation(final(command)),
            final(command).saw_nul == supervised_command::rejects_environment(old(command).saw_nul,&old(command).env);


    // Frame the physical retirement performed by the shared stdio leaf.
    fn retired_input(&mut self, before: Ghost<ChildReceipt>, after: &Child, receipt: Ghost<ChildReceipt>)
        requires receipt@ == before@.without_input(), receipt@.owns(after),
            before@.input_bound(old(self).table()),
        ensures before@.input_retired(old(self),final(self));

    // The parent has already consumed stdin. Dropping Child releases its output peers.
    fn drop_child_handle(&mut self, child: Child, receipt: Ghost<ChildReceipt>)
        requires receipt@.owns(&child), receipt@.closed_input(),
            has_output_peers(old(self).table(),receipt@.peers()),
        ensures final(self).table() == crate::launch::parent_without_peers(old(self).table(),
                receipt@.peers()),
            native_commit::retains(old(self),final(self)),
            final(self).pipe_history() == old(self).pipe_history();

}

}

#[verus_spec(r =>
    requires child.closed_input(), child.owns_handle(), has_output_peers(old(io).table(),child.peers()),
    ensures final(io).table() == crate::launch::parent_without_peers(old(io).table(),child.peers()),
        native_commit::retains(old(io),final(io)),
        final(io).pipe_history() == old(io).pipe_history(), r == child.unrestored_stop,
)]
fn release_child<K: LaunchKernel, M>(
    io: &mut K,
    child: LinuxChild<M>,
) -> Option<UnrestoredStop<i32>> {
    io.drop_child_handle(child.handle, child.receipt);
    child.unrestored_stop
}

#[verus_spec(r =>
    requires old(command).hooks@.len() > 0,
    ensures stream_setup(&old(io).kernel,&final(io).kernel,old(command).stdio(),old(command).rejects_input(),
            match r { Ok(c) => Ok((c.process().key(),c.peers())), Err(e) => Err(e) }),
        fork_report::<K>(old(command),entry@,old(io).kernel.pipe_history(),final(io).kernel.pipe_history(),
            match r { Ok(child) => Ok(child.process()), Err(e) => Err(e) },final(io).issued@),
        old(command).unchanged_except_validation(final(command)), r is Err ==> final(io).kernel.table() == old(io).kernel.table(),
        native_commit::retains(&old(io).kernel,&final(io).kernel),
        r matches Err(e) ==> low::setup_error(&old(io).kernel,&final(io).kernel,e,
            old(command).rejects_input() && final(command).saw_nul),
        r is Ok ==> !old(command).rejects_input(),
        r matches Ok(child) ==> child.watched == *watched && child.unrestored_stop is None &&
        child.owns_handle() && child.pid() > 0 && child.process().fork_observed() && child.process().fork_fields() == old(command).fork_fields() && child.closed_input() &&
        supervised_command::environment(&old(command).env,child.process().environment()) &&
        retains(old(io).kernel.table(),child.process().fork_table()) &&
        has_output_peers(final(io).kernel.table(),child.peers()) &&
        crate::launch::parent_without_peers(final(io).kernel.table(),child.peers()) == old(io).kernel.table() &&
        child.output_pipes() == (requested(old(command)).1 || requested(old(command)).2) &&
        {
            let before = old(io).kernel.pipe_history();
            let after = final(io).kernel.pipe_history();
            let streams = child.process().streams();
            &&& after.launches == before.launches.push(Ok(child.process()))
            &&& exists|ours:StdioPipes| #[trigger] prepared_fork(old(command),ours,streams)
                && ours.stdout == child.receipt@.pipes.stdout && ours.stderr == child.receipt@.pipes.stderr
                && exclusive(child.process().fork_table(),streams.owners()+ours.owners())
                && after.allocated == before.allocated + allocated_pipes(ours)
        },
)]
fn launch_adapter<K: LaunchKernel, M: Copy>(
    io: &mut Guarded<K>,
    command: &mut Command,
    watched: &M,
    entry: Ghost<Mask>,
) -> Result<LinuxChild<M>, K::Error> {
    assign_start(io, entry);
    let mut cut = verus_exec_expr!(Ghost(Cut::ReservationFailed(0)));
    let reply = protect(io, command, 0, &mut cut);
    proof_decl! { let ghost spawned_at = io.kernel; }
    proof! {
        assert(protected(&old(io).kernel,&io.kernel,old(command).stdio(),old(command).rejects_input(),cut@,reply));
        if let Cut::Spawned(reserved,returned) = cut@ {
            native_commit::retain(&reserved.kernel,&returned.kernel,&io.kernel);
            native_commit::retain(&old(io).kernel,&reserved.kernel,&io.kernel);
        }
    }
    let handle = match reply {
        Err(error) => {
            proof! { assert(protected(&old(io).kernel,&io.kernel,old(command).stdio(),old(command).rejects_input(),cut@,reply)); }
            return Err(error);
        }
        Ok(handle) => handle,
    };
    proof_decl! { let ghost initial = old(io).kernel.table(); }
    proof! {
        let at = cut@->Spawned_0.kernel.table();
        let owners = parent_pipes(&handle).owners();
        each_suffix_owner(process(&handle).fork_table(),process(&handle).streams().owners(),owners);
        transitive_retention(initial,at,process(&handle).fork_table());
        let fork = process(&handle).fork_table();
        assert forall|fd:u32| fd < 3 implies #[trigger] after_exec(fd,fork) == after_exec(fd,initial) by {
            assert(at.contains_key(fd));
            assert(after_exec(fd,at) == after_exec(fd,initial));
        }
        close_input_frame(initial,io.table(),process(&handle).fork_table(),parent_pipes(&handle));
    }
    let before_close = handle.receipt;
    let child = admit(handle.handle, watched, before_close);
    io.kernel
        .retired_input(before_close, &child.handle, child.receipt);
    proof! { native_commit::retain(&old(io).kernel,&spawned_at,&io.kernel); }
    Ok(child)
}

verus! {

spec fn peer(end: Option<FileDesc>) -> Peer {
    match end {
        Some(file) => Some((file.slot,file.description@)),
        None => None,
    }
}

spec fn bound_peer(table: DescriptorTable, peer: Peer) -> bool {
    peer matches Some((slot,description)) ==> slot >= 3 && table.contains_key(slot as u32)
        && table[slot as u32].description == description
}

pub(super) closed spec fn has_output_peers(table: DescriptorTable, peers: (Peer, Peer)) -> bool {
    &&& bound_peer(table,peers.0)
    &&& bound_peer(table,peers.1)
    &&& match peers {
        (Some((out,_)),Some((err,_))) => out != err,
        _ => true,
    }
}

impl<M> LinuxChild<M> {
    pub(super) closed spec fn peers(&self) -> (Peer, Peer) {
        self.receipt@.peers()
    }

    pub(super) closed spec fn closed_input(&self) -> bool { self.receipt@.closed_input() }

    pub(super) closed spec fn owns_handle(&self) -> bool { self.receipt@.owns(&self.handle) }

    pub(super) fn has_output_pipes(&self) -> (r: bool)
        requires self.owns_handle(),
        ensures r == self.output_pipes(),
    {
        has_output(&self.handle)
    }

    pub(super) open spec fn output_pipes(&self) -> bool {
        self.pipes() != (false,false)
    }

    pub(super) open spec fn pipes(&self) -> (bool,bool) {
        (self.peers().0 is Some,self.peers().1 is Some)
    }

    pub(super) closed spec fn process(&self) -> Process { self.receipt@.process }

    pub(super) proof fn waiting_on(&self)
        requires self.owns_handle(), self.pid() > 0,
        ensures crate::waiting::bound(&self.handle,(self.identity(),self.pid())),
    { reveal(ChildReceipt::owns); }

    pub(super) closed spec fn identity(&self) -> int { self.process().key().0 }

    pub(super) closed spec fn pid(&self) -> i32 { self.process().key().1 }

    pub(super) proof fn same_handle(&self, prior: &Self)
        requires self.handle == prior.handle, self.receipt == prior.receipt,
        ensures self.pid() == prior.pid(), self.identity() == prior.identity(),
            self.process() == prior.process(), self.peers() == prior.peers(), self.closed_input() == prior.closed_input(),
            self.owns_handle() == prior.owns_handle(),
    {}


}

impl<M> LinuxChild<M> {
    pub(super) fn child_id(&self) -> (r: rustix::process::Pid)
        requires self.owns_handle(),
        ensures crate::std_child::number(r) == self.pid(),
    {
        child_pid(&self.handle)
    }
}

}

verus! {

pub(super) struct Move {
    pub(super) source: i32,
    pub(super) target: i32,
    pub(super) result: Result<(), i32>,
}

pub(super) struct Snapshot {
    table: DescriptorTable,
    moves: Seq<Move>,
}

pub(super) closed spec fn moved(table: DescriptorTable, source: i32, target: i32) -> DescriptorTable {
    if source == target {
        table
    } else {
        table.insert(target as u32,Descriptor{ description: table[source as u32].description, close_on_exec: false })
    }
}

pub(super) open spec fn preserves_launch_context<C: ChildState + ?Sized>(before: &C, after: &C) -> bool {
    &&& after.pid() == before.pid()
    &&& after.directory() == before.directory()
    &&& after.environ() == before.environ()
    &&& after.trace() == before.trace()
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

impl ChildStdio {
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
    pub(super) closed spec fn sources(&self) -> Seq<Option<i32>> {
        seq![self.stdin.source(),self.stdout.source(),self.stderr.source()]
    }
}

pub(super) closed spec fn recorded<K: ChildState + ?Sized>(io: &K) -> Snapshot {
    Snapshot {table:io.table(),moves:io.moves()}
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

pub(super) closed spec fn routes(sources: Seq<Option<i32>>, before: Snapshot, after: Snapshot, r: Result<(),i32>) -> bool {
    exists|states: Seq<Snapshot>, results: Seq<Result<(),i32>>|
        #[trigger] route_prefix(sources,before,after,r,states,results)
}

pub(super) proof fn inherited_route<A:ChildState,B:ChildState>(before:&A,after:&B,result:Result<(),i32>)
    requires routes(seq![None::<i32>,None::<i32>,None::<i32>],recorded(before),recorded(after),result),
    ensures recorded(before) == recorded(after), before.table() == after.table(),
        before.moves() == after.moves(), result == Ok(()),
{
    let sources = seq![None::<i32>,None::<i32>,None::<i32>];
    let (cuts,replies) = choose|cuts:Seq<Snapshot>,replies:Seq<Result<(),i32>>|
        route_prefix(sources,recorded(before),recorded(after),result,cuts,replies);
    assert(bound(sources[0],0,cuts[0],cuts[1],replies[0]));
    if replies.len() > 1 { assert(bound(sources[1],1,cuts[1],cuts[2],replies[1])); }
    if replies.len() > 2 { assert(bound(sources[2],2,cuts[2],cuts[3],replies[2])); }
    assert(replies.last() == Ok(())) by {
        assert(replies.len() == 1 || replies.len() == 2 || replies.len() == 3);
    }
    assert(result is Ok);
    assert(result->Ok_0 == ());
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

// A prepared CLOEXEC descriptor can already occupy its own target.
pub(super) proof fn in_place_self_dup<C:ChildState>(child:&ChildPipes,before:&C,after:&C,slot:u32)
    requires slot < 3, child.sources()[slot as int] == Some(slot as i32),
        routes(child.sources(),recorded(before),recorded(after),Ok(())),
        before.table().contains_key(slot), before.table()[slot].close_on_exec,
    ensures after_exec(slot,after.table()) is None,
{
    let sources = child.sources();
    let before = recorded(before);
    let after = recorded(after);
    let (states,results) = choose|states:Seq<Snapshot>,results:Seq<Result<(),i32>>|
        route_prefix(sources,before,after,Ok(()),states,results);
    let index = slot as int;
    preserved(sources,states,results,0,index,slot);
    assert(bound(sources[index],slot as i32,states[index],states[index+1],results[index]));
    assert(states[index+1].table == states[index].table);
    preserved(sources,states,results,index+1,3,slot);
}

// An inherited stream keeps its pre-guard exec view. A redirection must
// identify a live binding, even though map lookup alone is a total function.
pub(super) open spec fn assigned(sources: Seq<Option<i32>>, slot: u32, original: DescriptorTable,
    child: DescriptorTable, installed: Option<int>) -> bool {
    match sources[slot as int] {
        Some(fd) => child.contains_key(fd as u32) && installed == Some(child[fd as u32].description),
        None => installed == after_exec(slot,original),
    }
}


}

verus! {
pub(super) closed spec fn prepared_fork(command: &Command, ours: StdioPipes, child: ChildPipes) -> bool {
    prepared(command,Stdio::Inherit,true,ours,child) && peers_above_stdio(child)
}

pub(super) open spec fn same_high(before: DescriptorTable, after: DescriptorTable) -> bool {
    forall|fd:u32| 3 <= fd ==> (#[trigger] after.contains_key(fd)) == before.contains_key(fd)
        && (before.contains_key(fd) ==> after[fd] == before[fd])
}

// Each move writes only its standard slot. A redirected source is above
// all three targets, so earlier moves cannot change what that source names.
pub(super) proof fn routed_streams<C:ChildState>(
    child:ChildPipes, before:&C, after:&C, r:Result<(),i32>,
)
    requires peers_above_stdio(child),
        routes(child.sources(),recorded(before),recorded(after),r),
    ensures same_high(before.table(),after.table()),
        r is Ok ==> forall|fd:u32| fd < 3 ==> assigned(child.sources(),fd,before.table(),
            before.table(),#[trigger] after_exec(fd,after.table())),
{
    let sources = child.sources();
    let (cuts,replies) = choose|cuts:Seq<Snapshot>,replies:Seq<Result<(),i32>>|
        route_prefix(sources,recorded(before),recorded(after),r,cuts,replies);
    assert forall|fd:u32| 3 <= fd implies
        (#[trigger] after.table().contains_key(fd)) == before.table().contains_key(fd)
        && (before.table().contains_key(fd) ==> after.table()[fd] == before.table()[fd]) by {
        preserved(sources,cuts,replies,0,replies.len() as int,fd);
    }
    if r is Ok {
        assert forall|fd:u32| fd < 3 implies assigned(sources,fd,before.table(),
            before.table(),#[trigger] after_exec(fd,after.table())) by {
            let i = fd as int;
            assert(bound(sources[i],fd as i32,cuts[i],cuts[i+1],replies[i]));
            assert(replies[i] is Ok);
            if let Some(source) = sources[i] {
                assert(source >= 3);
                preserved(sources,cuts,replies,0,i,source as u32);
            } else {
                preserved(sources,cuts,replies,0,i,fd);
            }
            preserved(sources,cuts,replies,i+1,3,fd);
        }
    }
}
}
