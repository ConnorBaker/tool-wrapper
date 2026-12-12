//! Refine captured parent pipe ownership to the pinned Rust spawn path.

#[path = "native_parent.rs"]
#[verus_verify]
pub(super) mod native_parent;

use super::inheritance::{
    Descriptor, DescriptorTable, after_exec, first_vacancy, retains, transitive_retention,
};
use super::launch_channel;
use super::native_commit::{
    self, Abi, Call, OpenRequest, Reply, arm, current_slots, extend as append_reply, fd_reply,
    fd_word, finished as open_finished, interrupted as open_interrupted, musl_return, x86,
};
use super::native_directory::{
    Slot as PhysicalSlot, Slots as PhysicalSlots, descriptors, has_slot, marked,
};
use super::native_fcntl::Target as OpenTarget;
use super::native_stdio_guard::{self as low, Channel, Holder, LaunchError, PipeHistory};
use super::signals::UnrestoredStop;
use super::stdio_guard::{
    Phase, Slots, extended, no_peers, occupied, prepared as guarded, protect,
};
use crate::inheritance::{Hook, HookTarget};
use crate::launch::ChildSetup;
use crate::native_delivery::Mask;
use crate::native_signals::Action;
use crate::native_task::Current;
use crate::staged::OpenFile;
use crate::supervised_command::ChildState;
use crate::supervised_command::{self, Env};
use crate::supervision::Peer;
use std::sync::Arc;
use vstd::prelude::*;

mod null_constants {
    include!(concat!(env!("NATIVE_PIPES"), "/null-constants.rs"));
}
use null_constants::*;
use vstd::iset::ISet;
include!(concat!(env!("NATIVE_PIPES"), "/null-path.rs"));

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
    pub(super) closed spec fn view_of<F:OpenFile>(f:Arc<F>) -> Arc<Lease> {
        Arc::new(Lease { slot:f.slot(), description:Ghost(f.description()), bytes:Ghost(f.bytes()),
            offset:Ghost(f.offset()), cloexec:Ghost(f.close_on_exec()) })
    }

    pub(super) proof fn preserves_owner<F:OpenFile>(f:Arc<F>)
        ensures ({
            let v = Self::view_of(f);
            &&& v.slot() == f.slot() && v.description() == f.description()
            &&& v.bytes() == f.bytes() && v.offset() == f.offset() && v.close_on_exec() == f.close_on_exec()
        }),
    {}

    pub(super) fn inputs<F:OpenFile>(owners:&[Arc<F>]) -> (r:Vec<Arc<Lease>>)
        ensures r@ == owners@.map_values(|f:Arc<F>| Self::view_of(f)),
    {
        let mut out = Vec::new();
        let mut i = 0;
        while i < owners.len()
            invariant i <= owners.len(), out.len() == i,
                forall|j:int| 0 <= j < i ==> #[trigger] out@[j] == Self::view_of(owners@[j]),
            decreases owners.len()-i,
        {
            let file = &owners[i];
            out.push(Arc::new(Lease { slot:file.raw_slot(), description:Ghost(file.description()),
                bytes:Ghost(file.bytes()), offset:Ghost(file.offset()), cloexec:Ghost(file.close_on_exec()) }));
            i += 1;
        }
        assert(out@ =~= owners@.map_values(|f:Arc<F>| Self::view_of(f)));
        out
    }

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
    Lease(Seq<Arc<Lease>>),
    Supervisor(ChildSetup<Mask,Action>),
}

pub(super) open spec fn captured_lease(hooks: Seq<Capture>, trailing: int) -> Option<Seq<Arc<Lease>>> {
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
    pub(super) pgroup: Option<i32>,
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

    open spec fn with_lease(image:LaunchImage,owners:Seq<Arc<Lease>>) -> LaunchImage {
        (image.0.push(Capture::Lease(owners)),image.1,image.2)
    }

    open spec fn invocation(&self) -> (int,Option<i32>) { (self.identity@,self.pgroup) }

    closed spec fn captures(&self) -> Seq<Seq<Arc<Lease>>> {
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
        include!(concat!(env!("NATIVE_PARENT"), "/lease.rs"));
        proof {
            assert(self.hooks@.drop_last() =~= prior);
            prior.lemma_filter_push(entry,|h: CommandHook| h is Lease);
            broadcast use Seq::lemma_push_map_commute;
        }
    }
}

impl Command {
    pub(super) open spec fn tool_caller(&self,restore:Option<crate::caller::CallerState>) -> bool {
        let first = match restore { Some(state) => seq![Capture::Restore(state)], None => Seq::empty() };
        self.fork_fields().1 == first + self.captures().map_values(|files:Seq<Arc<Lease>>| Capture::Lease(files))
    }

    pub(super) fn from_tool(
        line:crate::command_runtime::CommandLine, saw_nul:bool,
        restore:Option<crate::caller::CallerState>, staged:Option<Hook<Lease>>, identity:Ghost<int>,
    ) -> (r:Self)
        ensures r.line == line, r.saw_nul == saw_nul, r.identity@ == identity@,
            supervised_command::environment(&r.env,None), r.pgroup is None && r.cwd is None,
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
            cwd:None,stdin:None,stdout:None,stderr:None,pgroup:None,hooks,identity };
        proof {
            let prefix = match restore { Some(state) => seq![Capture::Restore(state)], None => Seq::empty() };
            assert(result.fork_fields().1 =~=
                prefix + result.captures().map_values(|files:Seq<Arc<Lease>>| Capture::Lease(files)));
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

    pub(super) open spec fn lease_hook(&self,trailing:int) -> Option<Seq<Arc<Lease>>> {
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
        include!(concat!(env!("RUST_EXEC_TAIL"), "/program_word.rs"))
    }

    pub(super) fn get_cwd(&self) -> (r: Option<&[u8]>)
        ensures self.cwd_bytes() == match r { Some(path) => Some(path@), None => None },
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/child-cwd-getter.rs"))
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
    spec fn fork_observed(&self) -> bool {
        self.channel().admits(self.key()) && self.channel().mask() is Some
            && launch_channel::reports_fork(self.fork_mask(),Ok(self.pid))
    }

    pub(super) fn observed_fork(&self)
        ensures self.fork_origin().0 == self.key(),
            crate::fork_mask::captured(self.fork_mask()), self.fork_mask().fork.1 == Ok(self.key().1),
    { proof { use_type_invariant(self); } }
}

struct Endpoint {
    inner: FileDesc,
}

pub(super) struct Child {
    handle: Process,
    stdin: Option<Endpoint>,
    stdout: Option<Endpoint>,
    stderr: Option<Endpoint>,
}

pub(super) struct LinuxChild<M> {
    pub(super) handle: Child,
    pub(super) watched: M,
    pub(super) unrestored_stop: Option<UnrestoredStop<i32>>,
}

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

spec fn peers(before: DescriptorTable, after: DescriptorTable, child: ChildStdio, parent: Option<FileDesc>) -> bool {
    let adopted = release(after,parent);
    &&& fresh(before,child.owned())
    &&& fresh(adopted,parent)
    &&& release(adopted,child.owned()) == before
    &&& bound_owner(after,parent)
    &&& bound_owner(adopted,child.owned())
    &&& occupied(before,3) ==> occupied(after,3)
}

proof fn prepared_pair(before: DescriptorTable, after: DescriptorTable, child: ChildStdio, parent: Option<FileDesc>)
    requires fresh(before,child.owned()), fresh(before,parent),
        bound_owner(after,child.owned()), bound_owner(after,parent),
        match (child.owned(),parent) { (Some(c),Some(p)) => c.slot != p.slot, _ => true },
        release(release(after,parent),child.owned()) == before,
    ensures peers(before,after,child,parent),
{
    assert(occupied(before,3) ==> occupied(after,3)) by {
        assert forall|s:u32| s < 3 && before.contains_key(s) implies #[trigger] after.contains_key(s) by {}
    };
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

pub(super) open spec fn marker_call(target:OpenTarget,path:Seq<u8>) -> Call {
    libc_call(target,path,0x800c1,0o600)
}

pub(super) open spec fn device_request(path:Seq<u8>, flags:i32) -> bool {
    path == b"/dev/null"@ && (flags == 0x80000 || flags == 0x80001)
        || path == b"/dev/tty"@ && flags == 0x80100
}

pub(super) proof fn open_cloexec(target:OpenTarget, path:Seq<u8>, flags:i32, mode:u32)
    requires device_request(path,flags) || flags==0x800c1,
    ensures (libc_call(target,path,flags,mode)->Open_3 & 0x80000u32) != 0,
        (flags as u32 & 0x80000u32) != 0,
{
    let raw = libc_call(target,path,flags,mode)->Open_3;
    let flags = flags as u32;
    assert((raw & 0x80000u32) != 0 && (flags & 0x80000u32) != 0) by (bit_vector)
        requires flags == 0x80000u32 || flags == 0x80001u32 || flags == 0x80100u32 || flags == 0x800c1u32,
            raw == flags || raw == (flags | 0o400000u32) || raw == (flags | 0o100000u32);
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

pub(super) open spec fn device_cut<K: DeviceKernel>(before:&K, after:&K, path:Seq<u8>, flags:i32, reply:Reply)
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

pub(super) open spec fn device_opened<K: DeviceKernel>(
    before:&K, after:&K, path:Seq<u8>, flags:i32, result:Result<i32,i32>,
) -> bool {
    &&& device_cut(before,after,path,flags,fd_reply(result))
    &&& device_terminal(before.target(),path,flags,before.history(),after.history(),fd_reply(result))
    &&& after.pipe_history() == before.pipe_history()
    &&& after.null_device() == before.null_device()
    &&& after.checks_ub() == before.checks_ub()
}

proof fn carry_device<K: DeviceKernel>(before:&K, during:&K, after:&K, path:Seq<u8>, flags:i32, reply:Reply)
    requires native_commit::retains(before,during), native_commit::unchanged_slots(before,during),
        device_cut(during,after,path,flags,reply),
    ensures device_cut(before,after,path,flags,reply),
        reply == Reply::Error(4) ==> native_commit::unchanged_slots(before,after),
{
    native_commit::retain(before,during,after);
    let end = device_attempts(before.target(),after.history(),reply).len() as int;
    assert forall|i:int| before.history().len() <= i < end implies
        #[trigger] after.slots_at(i) == current_slots(before) by {
        if i < during.history().len() {
            assert(after.slots_at(i) == during.slots_at(i));
        }
    }
}

spec fn pipe_call(target: OpenTarget, flags:i32) -> Call {
    Call::Pipe2(if target.abi() is Arm { 59 } else { 293 },flags)
}

spec fn pipe_syscall(opcode:u32, flags:Option<i32>) -> Call {
    match flags { Some(flags) => Call::Pipe2(opcode,flags), None => Call::Pipe(opcode) }
}

spec fn legacy_pipe_call(target:OpenTarget) -> Call {
    if target.abi() is Arm { Call::Pipe2(59,0) } else { Call::Pipe(22) }
}

spec fn pipe_setfd(target:OpenTarget, fd:i32) -> Call {
    Call::SetFlags(if target.abi() is Arm { 25 } else { 72 },fd,1)
}

spec fn pipe_reply(fds:[i32;2], raw:i64) -> Reply {
    if raw == 0 { Reply::PipeEnds(fds@[0],fds@[1]) } else { native_commit::unit_word(raw) }
}

spec fn pipe_layout<K: low::Linux>(before:&K, after:&K, reply:Reply) -> bool {
    let old_slots = current_slots(before);
    let new_slots = current_slots(after);
    &&& after.pipe_history().closed_input == before.pipe_history().closed_input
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

trait PipeKernel: low::Linux {
    fn raw_pipe(&mut self, opcode:u32, flags:Option<i32>, fds:&mut [i32;2]) -> (raw:i64)
        requires pipe_syscall(opcode,flags) == pipe_call(old(self).target(),524288)
            || old(self).target() is Musl && pipe_syscall(opcode,flags) == legacy_pipe_call(old(self).target()),
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((
                pipe_syscall(opcode,flags),pipe_reply(*final(fds),raw))),
            native_commit::carries_slots(old(self),final(self)),
            pipe_effect(old(self),final(self),pipe_reply(*final(fds),raw),
                flags == Some(524288i32),flags == Some(524288i32)),
            final(self).target() == old(self).target();

    fn set_pipe_flag(&mut self, opcode:u32, fd:i32, command:u32, value:u64) -> (raw:i64)
        requires fd >= 0, has_slot(current_slots(old(self)),fd),
            command == 2, value == 1, Call::SetFlags(opcode,fd,value) == pipe_setfd(old(self).target(),fd),
        ensures -4095 <= raw <= 0,
            final(self).history() == old(self).history().push((
                Call::SetFlags(opcode,fd,value),native_commit::unit_word(raw))),
            native_commit::carries_slots(old(self),final(self)),
            current_slots(final(self)) == marked(current_slots(old(self)),fd,raw),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).target() == old(self).target();
}

proof fn pipe_marked<K: PipeKernel>(before:&K, opened:&K, after:&K, rd:i32, wr:i32, read:i64, write:i64)
    requires pipe_effect(before,opened,Reply::PipeEnds(rd,wr),false,false),
        current_slots(after) == marked(marked(current_slots(opened),rd,read),wr,write),
        after.pipe_history() == opened.pipe_history(),
    ensures pipe_effect(before,after,Reply::PipeEnds(rd,wr),read == 0,write == 0),
{
    let slots = current_slots(after);
    assert(slots =~= current_slots(before).insert(rd as u32,slots[rd as u32])
        .insert(wr as u32,slots[wr as u32]));
}

pub(super) trait DeviceKernel: low::Linux {
    spec fn null_device(&self) -> int;

    fn raw_open_device(&mut self, opcode: u32, dir: Option<i32>, path: &[u8], flags: u32, mode: u32,
        options: Ghost<i32>)
        -> (raw:i64)
        requires device_request(path@,options@),
            Call::Open(opcode,dir,path@,flags,mode) == device_call(old(self).target(),path@,options@),
        ensures -4095 <= raw <= i32::MAX,
            native_commit::retry_attempt(old(self),final(self),Call::Open(opcode,dir,path@,flags,mode),fd_word(raw)),
            native_commit::opening(old(self),final(self),Call::Open(opcode,dir,path@,flags,mode),fd_word(raw)),
            raw >= 0 ==> first_vacancy(descriptors(current_slots(old(self))),0,raw as u32)
                && current_slots(final(self))[raw as u32].directory is None,
            final(self).pipe_history().allocated == old(self).pipe_history().allocated, final(self).pipe_history().closed_input == old(self).pipe_history().closed_input,
            final(self).pipe_history().launches == old(self).pipe_history().launches, final(self).null_device() == old(self).null_device(),
            final(self).checks_ub() == old(self).checks_ub();

    // Musl repeats the flag write after atomic CLOEXEC allocation. A returning
    // flag call, successful or failed, preserves this already marked binding.
    fn raw_repeat_cloexec(&mut self, opcode:u32, fd:i32, command:i32, value:i32) -> (raw:i64)
        requires fd >= 0, command == 2, value == 1, old(self).target() is Musl,
            opcode == super::native_fcntl::call(old(self).target().abi(),fd,command,value).opcode,
            old(self).table().contains_key(fd as u32), old(self).table()[fd as u32].close_on_exec,
        ensures -4095 <= raw <= 0, native_commit::unchanged_slots(old(self),final(self)),
            final(self).history() == old(self).history().push((
                Call::SetFlags(opcode,fd,value as u64),native_commit::unit_word(raw))),
            final(self).pipe_history().allocated == old(self).pipe_history().allocated, final(self).pipe_history().closed_input == old(self).pipe_history().closed_input,
            final(self).pipe_history().launches == old(self).pipe_history().launches, final(self).null_device() == old(self).null_device(),
            final(self).checks_ub() == old(self).checks_ub();

}

trait Linux: PipeKernel + DeviceKernel {
    type EnvMap: supervised_command::Ordered;
    fn changed_path_search(&self, command: &Command) -> bool;

    // A live source and an implemented, unfiltered duplicate command leave
    // the soft fd limit as the reason the zero minimum can return EINVAL.
    spec fn descriptor_limit(&self) -> nat;
    fn fcntl_duplicate(&mut self, opcode:u32, source:i32, command:u32, minimum:i32, fd:&FileDesc)
        -> (raw:i64)
        requires source == fd.slot, source >= 0,
            command == F_DUPFD_CLOEXEC && (minimum == 3 || minimum == 0) || command == 0 && minimum == 3,
            Call::Duplicate(opcode,source,command,minimum) == duplicate_call(old(self).target(),source,command,minimum),
        ensures -4095 <= raw <= i32::MAX,
            raw == -22 && minimum == 0 ==> old(self).descriptor_limit() == 0,
            final(self).descriptor_limit() == old(self).descriptor_limit(),
            raw >= 0 ==> raw < old(self).descriptor_limit(),
            raw >= 0 ==> current_slots(old(self))[source as u32].descriptor.description == fd.description@
                && first_vacancy(old(self).table(),minimum as u32,raw as u32),
            native_commit::duplicate_slots(current_slots(old(self)),current_slots(final(self)),source,minimum,
                command == F_DUPFD_CLOEXEC,raw),
            final(self).history() == old(self).history().push((
                Call::Duplicate(opcode,source,command,minimum),fd_word(raw))),
            native_commit::carries_slots(old(self),final(self)),
            final(self).pipe_history() == old(self).pipe_history(),
            final(self).target() == old(self).target();

    // The parent trace already determines this receipt. Record its ghost
    // occurrence without any descriptor, wait or process operation.
    fn record_launch(&mut self, begin: Ghost<Seq<launch_channel::Event>>,
        launch: Ghost<(ChildPipes,Result<Process,Self::Error>)>)
        requires launch_channel::channel_origin(begin@,old(self).trace()) matches Some(origin) ==>
                launch@.0 == origin.5,
            match launch@.1 {
                Ok(process) => process.channel() == (Channel {begin:begin@,end:old(self).trace()})
                    && process.channel().admits(process.key()),
                Err(error) => (Channel {begin:begin@,end:old(self).trace()}).reports(error),
            },
        ensures final(self).table() == old(self).table(),
            native_commit::unchanged_history(old(self),final(self)),
            final(self).pipe_history().launches == old(self).pipe_history().launches.push((launch@.0,
                match launch@.1 {
                    Ok(p) => Ok(p),
                    Err(e) => Err((e,Channel {begin:begin@,end:old(self).trace()})),
                })),
            final(self).pipe_history().allocated == old(self).pipe_history().allocated,
            final(self).pipe_history().closed_input == old(self).pipe_history().closed_input;

    // Rust's assertion paths leave the returning spawn protocol. Their
    // unwind or abort outcomes are separate from an ordinary io::Error.
    fn spawn_panic(&mut self, begin: Ghost<Seq<launch_channel::Event>>,
        fault: launch_channel::Fault) -> (impossible: ())
        requires launch_channel::launch_trace(begin@,old(self).trace(),
            launch_channel::LaunchSide::Parent(launch_channel::Outcome::Panic(fault))),
        ensures false;

    fn record_closed_input(&mut self, end: Ghost<FileDesc>)
        ensures native_commit::unchanged_history(old(self),final(self)),
            final(self).checks_ub() == old(self).checks_ub(),
            final(self).table() == old(self).table(),
            final(self).pipe_history().closed_input == old(self).pipe_history().closed_input.push(end@),
            final(self).pipe_history().launches == old(self).pipe_history().launches,
            final(self).pipe_history().allocated == old(self).pipe_history().allocated;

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
        Ok((child,parent)) => parent_pipe(setting,read,child,parent) && peers(a.table(),b.table(),child,parent),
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

spec fn peers_above_stdio(theirs: ChildPipes) -> bool {
    forall|i:int| 0 <= i < 3 ==> ((#[trigger] theirs.sources()[i]) matches Some(fd) ==> fd >= 3)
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
    requires target == old(io).target(), target is Musl,
    ensures -4095 <= r <= 0, native_commit::retains(old(io),final(io)),
        final(io).history() == old(io).history().push((
            legacy_pipe_call(target),pipe_reply(*final(fds),r))),
        pipe_effect(old(io),final(io),pipe_reply(*final(fds),r),false,false),
)]
fn legacy_pipe<K: PipeKernel>(io: &mut K, fds: &mut [i32; 2], target: OpenTarget) -> i64 {
    match target.architecture() {
        Abi::Arm => include!(concat!(env!("NATIVE_PIPES"), "/musl-legacy-arm.rs")),
        Abi::X86 => include!(concat!(env!("NATIVE_PIPES"), "/musl-legacy-x86.rs")),
    }
}

#[verus_spec(raw =>
    requires target == old(io).target(), flags == O_CLOEXEC,
    ensures -4095 <= raw <= 0,
        pipe_route(old(io),final(io),pipe_reply(*final(fds),raw)),
        pipe_layout(old(io),final(io),pipe_reply(*final(fds),raw)),
)]
fn pipe_raw<K: PipeKernel>(io: &mut K, fds: &mut [i32; 2], target: OpenTarget, flags: i32) -> i64 {
    proof_decl! { let ghost before = *io; }
    let (opcode, flag_opcode) = if matches!(target.architecture(), Abi::Arm) {
        (59, 25)
    } else {
        (293, 72)
    };
    match target {
        OpenTarget::Gnu(_) => include!(concat!(env!("NATIVE_PIPES"), "/gnu-pipe.rs")),
        OpenTarget::Musl(_) => include!(concat!(env!("NATIVE_PIPES"), "/musl-pipe.rs")),
    }
}

#[verus_spec(r =>
    requires flags == O_CLOEXEC,
    ensures native_commit::retains(old(io),final(io)),
        if r is Ok {
            let read = final(fds)@[0] as u32;
            let write = final(fds)@[1] as u32;
            final(io).table() == old(io).table()
                .insert(read,current_slots(final(io))[read].descriptor)
                .insert(write,current_slots(final(io))[write].descriptor)
        } else { final(io).table() == old(io).table() },
        r matches Err(error) ==> error.os_errno() is Some,
        pipe_route(old(io),final(io),if let Err(error) = r { Reply::Error(error.os_errno()->Some_0) }
            else { Reply::PipeEnds(final(fds)@[0],final(fds)@[1]) }),
        pipe_layout(old(io),final(io),if let Err(error) = r { Reply::Error(error.os_errno()->Some_0) }
            else { Reply::PipeEnds(final(fds)@[0],final(fds)@[1]) }),
)]
fn allocate_pipe<K: Linux>(io: &mut K, fds: &mut [i32; 2], flags: i32) -> Result<(), K::Error> {
    proof_decl! { let ghost before = *io; }
    let target = io.open_target();
    proof! { io.descriptor_cut(); }
    let raw = pipe_raw(io, fds, target, flags);
    proof! {
        io.descriptor_cut();
        if raw == 0 {
            let read = fds@[0] as u32;
            let write = fds@[1] as u32;
            let slots = current_slots(io);
            assert(io.table() =~= before.table().insert(read,slots[read].descriptor)
                .insert(write,slots[write].descriptor));
        }
    }
    let (value, error) = match target {
        OpenTarget::Gnu(_) => gnu_return(raw),
        OpenTarget::Musl(_) => musl_return(raw),
    };
    match cvt_open(value, error) {
        Ok(_) => Ok(()),
        Err(error) => Err(K::Error::from_errno(error)),
    }
}

#[verus_spec(r =>
    requires fd >= 0, current_slots(io).contains_key(fd as u32), io.pipe_history().allocated.len() > 0,
    ensures r.slot == fd, r.writer == writer, r.object@ == io.pipe_history().allocated.last(),
        r.description@ == current_slots(io)[fd as u32].descriptor.description,
)]
fn pipe_endpoint<K: Linux>(io: &K, fd: i32, writer: bool) -> FileDesc {
    FileDesc {
        slot: fd,
        writer,
        object: verus_exec_expr!(Ghost(io.pipe_history().allocated.last())),
        description: verus_exec_expr!(Ghost(current_slots(io)[fd as u32].descriptor.description)),
    }
}

#[verus_spec(r =>
    ensures native_commit::retains(old(io),final(io)),
        r matches Err(error) ==> error.os_errno() is Some,
        pipe_route(old(io),final(io),match r {
            Ok((reader,writer)) => Reply::PipeEnds(reader.slot,writer.slot),
            Err(error) => Reply::Error(error.os_errno()->Some_0),
        }),
        match r {
            Ok((reader,writer)) => new_pair(reader,writer)
                && fresh(old(io).table(),Some(reader)) && fresh(old(io).table(),Some(writer))
                && final(io).table() == old(io).table()
                    .insert(reader.slot as u32,final(io).table()[reader.slot as u32])
                    .insert(writer.slot as u32,final(io).table()[writer.slot as u32])
                && bound_owner(final(io).table(),Some(reader)) && bound_owner(final(io).table(),Some(writer))
                && final(io).pipe_history().allocated == old(io).pipe_history().allocated.push(reader.object@)
                && current_slots(final(io)) == current_slots(old(io))
                    .insert(reader.slot as u32,current_slots(final(io))[reader.slot as u32])
                    .insert(writer.slot as u32,current_slots(final(io))[writer.slot as u32]),
            Err(error) => low::descriptor_failure(old(io).history().len(),final(io),error)
                && final(io).pipe_history().allocated == old(io).pipe_history().allocated
                && final(io).table() == old(io).table() && current_slots(final(io)) == current_slots(old(io)),
        },
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input, final(io).pipe_history().launches == old(io).pipe_history().launches,
)]
fn pipe<K: Linux>(io: &mut K) -> Result<(FileDesc, FileDesc), K::Error> {
    proof! { io.descriptor_cut(); }
    include!(concat!(env!("NATIVE_PIPES"), "/pipe.rs"))
}

const F_DUPFD_CLOEXEC: u32 = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/F_DUPFD_CLOEXEC.rs"));

verus! {

spec fn duplicate_effect<K:Linux>(before:&K, after:&K, source:FileDesc, r:Result<FileDesc,K::Error>) -> bool {
    let call = duplicate_call(before.target(),source.slot,F_DUPFD_CLOEXEC,3);
    let cut = before.history().len() as int;
    &&& native_commit::retains(before,after)
    &&& after.pipe_history() == before.pipe_history()
    &&& match r {
        Ok(copy) => {
            &&& same_description(source,copy) && fresh(before.table(),Some(copy))
            &&& first_vacancy(before.table(),3,copy.slot as u32)
            &&& after.table() == adopt_marked(before.table(),copy)
            &&& native_commit::duplicate_slots(current_slots(before),current_slots(after),source.slot,3,true,copy.slot as i64)
            &&& after.history()[cut] == (call,Reply::Opened(copy.slot))
            &&& if before.target() is Musl {
                after.history().len() == cut + 2
                && repeated_cloexec_recorded(before.target(),after.history(),Reply::Opened(copy.slot))
            } else { after.history().len() == cut + 1 }
        },
        Err(error) => {
            let errno = error.os_errno()->Some_0;
            &&& error.os_errno() is Some
            &&& after.table() == before.table() && current_slots(after) == current_slots(before)
            &&& if before.target() is Musl && after.history()[cut] == (call,Reply::Error(22)) {
                let (probe,reply) = after.history()[cut+1];
                &&& probe == duplicate_call(before.target(),source.slot,F_DUPFD_CLOEXEC,0)
                &&& match reply {
                    Reply::Opened(fd) => after.history().len() == cut + 3 && errno == 22
                        && after.history()[cut+2].0 == super::native_direct_output::close_call(before.target().abi(),fd),
                    Reply::Error(22) => after.history().len() == cut + 3
                        && after.history()[cut+2] ==
                            (duplicate_call(before.target(),source.slot,0,3),Reply::Error(errno)),
                    Reply::Error(_) => after.history().len() == cut + 2 && errno == 22,
                    _ => false,
                }
            } else {
                after.history().len() == cut + 1 && after.history()[cut] == (call,Reply::Error(errno))
            }
        },
    }
}

}

#[verus_spec(r =>
    requires source == fd.slot, source >= 0, command == F_DUPFD_CLOEXEC, minimum == 3,
    ensures duplicate_effect(old(io),final(io),*fd,r),
)]
fn duplicate_once<K: Linux>(
    io: &mut K,
    source: i32,
    command: u32,
    minimum: i32,
    fd: &FileDesc,
) -> Result<FileDesc, K::Error> {
    proof_decl! { let ghost before = *io; }
    let target = io.open_target();
    let (opcode, closing) = if matches!(target.architecture(), Abi::Arm) {
        (arm::__NR_FCNTL, arm::__NR_CLOSE)
    } else {
        (x86::__NR_FCNTL, x86::__NR_CLOSE)
    };
    proof! { io.descriptor_cut(); }
    let raw = match target {
        OpenTarget::Gnu(_) => include!(concat!(env!("NATIVE_PIPES"), "/gnu-owned-duplicate.rs")),
        OpenTarget::Musl(_) => include!(concat!(env!("NATIVE_PIPES"), "/musl-owned-duplicate.rs")),
    };
    proof! {
        io.descriptor_cut();
        if raw >= 0 {
            let cut = before.history().len() as int;
            assert(io.history()[cut] == (duplicate_call(target,source,command,minimum),fd_word(raw)));
            assert(io.history().len() == cut + if target is Musl { 2int } else { 1int });
            let copy = raw as u32;
            let slots = current_slots(io);
            assert(io.table() =~= before.table().insert(copy,slots[copy].descriptor));
        }
    }
    let (value, error) = match target {
        OpenTarget::Gnu(_) => gnu_return(raw),
        OpenTarget::Musl(_) => musl_return(raw),
    };
    match cvt_open(value, error) {
        Ok(slot) => Ok(FileDesc {
            slot,
            writer: fd.writer,
            object: fd.object,
            description: fd.description,
        }),
        Err(error) => Err(K::Error::from_errno(error)),
    }
}

#[verus_spec(r =>
    ensures duplicate_effect(old(io),final(io),*fd,r),
        r matches Err(e) ==> low::descriptor_failure(old(io).history().len(),final(io),e),
)]
fn duplicate<K: Linux>(io: &mut K, fd: &FileDesc) -> Result<FileDesc, K::Error> {
    proof! { reveal_with_fuel(low::decision,3); }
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

    fn mode(&mut self, mode:u32)
        requires mode <= i32::MAX,
        ensures *final(self) == (Self { mode: mode as i32, ..*old(self) }),
    { include!(concat!(env!("NATIVE_PIPES"), "/open-mode.rs")); }

    fn create_new(&mut self, create_new:bool)
        ensures *final(self) == (Self { create_new, ..*old(self) }),
    { include!(concat!(env!("NATIVE_PIPES"), "/open-create-new.rs")); }

    fn access(&self) -> (r: Option<i32>)
        requires !self.append, self.read != self.write,
        ensures r == Some(if self.read { 0 } else { 1 }),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/null-access.rs"))
    }

    fn creation(&self) -> (r: Option<i32>)
        requires !self.append, !self.create, !self.truncate, self.create_new ==> self.write,
        ensures r == Some(if self.create_new { 0xc0i32 } else { 0i32 }),
    {
        assert((64i32 | 128i32) == 0xc0i32) by(bit_vector);
        include!(concat!(env!("NATIVE_PIPES"), "/null-create.rs"))
    }
}

// Both stdio devices and scratch markers go through File::open_c. These
// two constructors have custom_flags == 0 for both access masks.
fn open_args(target: OpenTarget, opts:&OpenOptions) -> (r:(i32,i32))
    requires !opts.append, !opts.create, !opts.truncate, opts.custom_flags==0,
        opts.read != opts.write, opts.create_new ==> opts.write,
    ensures r==(if opts.create_new {0x800c1i32} else if opts.read {0x80000i32} else {0x80001i32},opts.mode),
{
    let access=opts.access().unwrap();
    let creation=opts.creation().unwrap();
    let mask=match target {OpenTarget::Gnu(_)=>GNU_ACCMODE, OpenTarget::Musl(_)=>O_ACCMODE};
    assert((0x80000i32 | access | creation | (0i32 & !mask)) ==
        (if creation == 192 {0x800c1i32} else if access == 0 {0x80000i32} else {0x80001i32})) by (bit_vector)
        requires (access == 0 || access == 1) && (creation == 0 || creation == 192 && access == 1);
    include!(concat!(env!("NATIVE_PIPES"), "/open-args.rs"))
}

fn libc_request(target:OpenTarget,path:&[u8],flags:i32,mode:i32)->(r:OpenRequest<'_>)
    requires flags==0x800c1 || device_request(path@,flags),
    ensures r.call()==libc_call(target,path@,flags,if flags==0x800c1 {mode as u32} else {0u32}),
{
    let abi=target.architecture();
    let flags_u32=flags as u32;
    let tmpfile=if matches!(abi, Abi::Arm) { 0o20040000u32 } else { 0o20200000u32 };
    assert(((flags_u32 & 0o100u32) != 0) == (flags_u32==0x800c1u32) && (flags_u32 & tmpfile) != tmpfile) by(bit_vector)
        requires flags_u32 == 0x80000u32 || flags_u32 == 0x80001u32 || flags_u32 == 0x80100u32 || flags_u32==0x800c1u32,
            tmpfile == 0o20040000u32 || tmpfile == 0o20200000u32;
    match target {
        OpenTarget::Gnu(_) => include!(concat!(env!("NATIVE_PIPES"), "/gnu-open.rs")),
        OpenTarget::Musl(_) => include!(concat!(env!("NATIVE_PIPES"), "/musl-open.rs")),
    }
}

pub(super) fn marker_request(target:OpenTarget,path:&[u8],write:bool,mode:u32,exclusive:bool)
    -> (r:OpenRequest<'_>)
    requires write, mode==0o600, exclusive,
    ensures r.call()==marker_call(target,path@), (r.flags & 0x80000u32)!=0,
{
    let mut opts=OpenOptions::new();
    opts.write(write);
    opts.mode(mode);
    opts.create_new(exclusive);
    let (flags,actual)=open_args(target,&opts);
    proof { open_cloexec(target,path@,flags,actual as u32); }
    libc_request(target,path,flags,actual)
}

pub(super) fn repeat_open_cloexec(target:OpenTarget,fd:i64,flags:u32)->(r:bool)
    ensures r==(target is Musl && fd>=0 && (flags & 0x80000u32)!=0),
{
    match target {
        OpenTarget::Gnu(_) => false,
        OpenTarget::Musl(_) => include!(concat!(env!("NATIVE_PIPES"), "/open-repeat.rs")),
    }
}

pub(super) fn open_result(target:OpenTarget,raw:i64)->(r:Result<i32,i32>)
    requires -4095 <= raw <= i32::MAX,
    ensures fd_reply(r)==fd_word(raw),
        r==if raw<0 {Err((-(raw as int)) as i32)} else {Ok(raw as i32)},
{
    let (value,error) = match target {
        OpenTarget::Gnu(_) => gnu_return(raw),
        OpenTarget::Musl(_) => musl_return(raw),
    };
    cvt_open(value,error)
}

pub(super) fn gnu_return(raw: i64) -> (r: (i32,i32))
    requires -4095 <= raw <= i32::MAX,
    ensures if raw < 0 { r == (-1i32,(-(raw as int)) as i32) } else { r.0 == raw },
    no_unwind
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
    &&& after.pipe_history().allocated == before.pipe_history().allocated && after.pipe_history().closed_input == before.pipe_history().closed_input
    &&& after.pipe_history().launches == before.pipe_history().launches && after.null_device() == before.null_device()
    &&& match result {
        Ok(file) => fresh(before.table(),Some(file)) && first_vacancy(before.table(),0,file.slot as u32)
            && file.object@ == before.null_device()
            && file.writer == (flags == 0x80001) && after.table() == adopt_marked(before.table(),file),
        Err(error) => error.os_errno() is Some && after.table() == before.table(),
    }
}

fn repeat_cloexec<K:DeviceKernel>(io:&mut K,fd:i32,command:i32,value:i32)
    requires fd >= 0, command == 2, value == 1, old(io).target() is Musl,
        old(io).table().contains_key(fd as u32), old(io).table()[fd as u32].close_on_exec,
    ensures native_commit::retains(old(io),final(io)),
        final(io).history().len() == old(io).history().len() + 1,
        final(io).history() == old(io).history().push(final(io).history().last()),
        final(io).history().drop_last() =~= old(io).history(),
        repeated_cloexec_recorded(old(io).target(),final(io).history(),Reply::Opened(fd)),
        current_slots(final(io)) == current_slots(old(io)), final(io).table() == old(io).table(),
        final(io).pipe_history() == old(io).pipe_history(), final(io).null_device() == old(io).null_device(),
        final(io).checks_ub() == old(io).checks_ub(),
{
    let request = super::native_fcntl::request(io.open_target(),fd,command,value);
    proof { io.descriptor_cut(); }
    let _ = io.raw_repeat_cloexec(request.opcode,fd,command,value);
    proof { io.descriptor_cut(); }
}

fn open_once<K: DeviceKernel>(io: &mut K, path: &[u8], flags: i32, mode: i32) -> (r: Result<i32,i32>)
    requires device_request(path@,flags), mode == 0o666,
    ensures device_cut(old(io),final(io),path@,flags,fd_reply(r)),
        final(io).pipe_history() == old(io).pipe_history(), final(io).null_device() == old(io).null_device(),
        final(io).checks_ub() == old(io).checks_ub(),
        device_attempts(old(io).target(),final(io).history(),fd_reply(r)) ==
            old(io).history().push((device_call(old(io).target(),path@,flags),fd_reply(r))),
        repeated_cloexec_recorded(old(io).target(),final(io).history(),fd_reply(r)),
        r == Err(4) ==> final(io).interruptions_left(device_call(old(io).target(),path@,flags)) <
            old(io).interruptions_left(device_call(old(io).target(),path@,flags)),
{
    let target = io.open_target();
    let request=libc_request(target,path,flags,mode);
    let flags_u32=flags as u32;
    proof { open_cloexec(target,path@,flags,0); io.descriptor_cut(); }
    let raw=io.raw_open_device(request.opcode,request.start,request.path,request.flags,request.mode,Ghost(flags));
    proof { io.descriptor_cut(); }
    if repeat_open_cloexec(target,raw,flags_u32) {
        let ghost allocated=*io;
        repeat_cloexec(io,raw as i32,2,1);
        proof { native_commit::retain(old(io),&allocated,io); }
    }
    open_result(target,raw)
}

}

#[verus_spec(r =>
    requires device_request(path@,flags), mode == 0o666,
    ensures device_opened(old(io),final(io),path@,flags,r),
)]
pub(super) fn retry_device<K: DeviceKernel>(
    io: &mut K,
    path: &[u8],
    flags: i32,
    mode: i32,
) -> Result<i32, i32> {
    proof_decl! { let ghost start = io.history(); let ghost call = device_call(io.target(),path@,flags); }
    #[verus_spec(invariant
        open_interrupted(call,start,io.history()), start == old(io).history(),
        native_commit::retains(old(io),io),
        call == device_call(io.target(),path@,flags), io.target() == old(io).target(),
        device_request(path@,flags), mode == 0o666,
        native_commit::unchanged_slots(old(io),io),
        io.pipe_history() == old(io).pipe_history(), io.null_device() == old(io).null_device(),
        io.checks_ub() == old(io).checks_ub(),
        decreases io.interruptions_left(call),
    )]
    loop {
        proof_decl! { let ghost prior = *io; }
        let answer = open_once(io, path, flags, mode);
        proof! {
            carry_device(old(io),&prior,io,path@,flags,fd_reply(answer));
            append_reply(call,start,prior.history(),fd_reply(answer));
        }
        include!(concat!(env!("NATIVE_PIPES"), "/open-decision.rs"))
    }
}

#[verus_spec(r =>
    requires path@ == b"/dev/null"@, flags == 0x80000 || flags == 0x80001, mode == 0o666,
    ensures device_terminal(old(io).target(),path@,flags,old(io).history(),final(io).history(),open_reply::<K>(r)),
        null_state(old(io),final(io),flags,r), native_commit::retains(old(io),final(io)),
)]
fn retry_null<K: Linux>(
    io: &mut K,
    path: &[u8],
    flags: i32,
    mode: i32,
) -> Result<FileDesc, K::Error> {
    proof_decl! { let ghost before = *io; }
    proof! { io.descriptor_cut(); }
    let result = retry_device(io, path, flags, mode);
    proof! { io.descriptor_cut(); }
    match result {
        Ok(slot) => {
            proof! {
                open_cloexec(before.target(),path@,flags,0);
                let slots = current_slots(io);
                assert(slots[slot as u32].descriptor.close_on_exec);
                assert(io.table() =~= before.table().insert(slot as u32,slots[slot as u32].descriptor));
            }
            Ok(verus_exec_expr!(FileDesc {
                slot,
                object: Ghost(io.null_device()),
                description: Ghost(current_slots(io)[slot as u32].descriptor.description),
                writer: flags == 0x80001,
            }))
        }
        Err(errno) => Err(K::Error::from_errno(errno)),
    }
}

#[verus_spec(r =>
    requires path@ == b"/dev/null"@, opts.unchanged_defaults(), opts.read != opts.write,
    ensures device_terminal(old(io).target(),path@,if opts.read { 0x80000 } else { 0x80001 },
        old(io).history(),final(io).history(),open_reply::<K>(r)), native_commit::retains(old(io),final(io)),
        null_state(old(io),final(io),if opts.read { 0x80000 } else { 0x80001 },r),
)]
fn open_null<K: Linux>(io: &mut K, path: &[u8], opts: &OpenOptions) -> Result<FileDesc, K::Error> {
    let (flags, mode) = open_args(io.open_target(), opts);
    include!(concat!(env!("NATIVE_PIPES"), "/null-open.rs"))
}

#[verus_spec(r =>
    ensures transfer(old(io),final(io),*stdio,readable,r),
        final(io).pipe_history().allocated == match r {
            Ok((_,parent)) => old(io).pipe_history().allocated + allocated_pipe(parent),
            Err(_) => old(io).pipe_history().allocated,
        },
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input, final(io).pipe_history().launches == old(io).pipe_history().launches,
)]
#[verifier::spinoff_prover]
fn to_child_stdio<K: Linux>(
    io: &mut K,
    stdio: &Stdio,
    readable: bool,
) -> Result<(ChildStdio, Option<FileDesc>), K::Error> {
    proof_decl! { let ghost before = io.table(); }
    proof! {
        reveal(route);
        if let Stdio::StaticFd(fd) = stdio { use_type_invariant(fd); }
    }
    let result = include!(concat!(env!("NATIVE_PIPES"), "/stdio.rs"));
    proof! {
        if let Ok((ref child,ref parent)) = result {
            assert(match (child.owned(),*parent) { (Some(c),Some(p)) => c.slot != p.slot, _ => true }) by {
                if let Some(p) = parent {
                    if let Some(c) = child.owned() {
                        assert(new_pair(if readable { c } else { *p },if readable { *p } else { c }));
                    }
                }
            }
            assert(release(release(io.table(),*parent),child.owned()) =~= before);
            prepared_pair(before,io.table(),*child,*parent);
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

spec fn high_slots(owners:Seq<Option<FileDesc>>) -> bool {
    forall|slot:u32| #[trigger] slots(owners).contains(slot) ==> slot >= 3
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

proof fn keep_owners(before:DescriptorTable, after:DescriptorTable, owners:Seq<Option<FileDesc>>)
    requires exclusive(before,owners), retains(before,after),
    ensures exclusive(after,owners),
{
    assert forall|i:int| 0 <= i < owners.len() implies bound_owner(after,#[trigger] owners[i]) by {
        assert(bound_owner(before,owners[i]));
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

proof fn extended_owners(before: DescriptorTable, after: DescriptorTable, fork: DescriptorTable,
    owners: Seq<Option<FileDesc>>)
    requires exclusive(after,owners), without(after,slots(owners)) == before,
        occupied(before,3), retains(after,fork),
    ensures extended(before,bindings(fork,owners),after), exclusive(fork,owners),
{
    keep_owners(after,fork,owners);
    binding_slots(fork,owners);
    let peers = bindings(fork,owners);
    assert forall|fd:u32| #[trigger] peers.contains_key(fd) implies
        fd >= 3 && !before.contains_key(fd) && after.contains_key(fd) && peers[fd] == after[fd] by {
        let i = choose|i:int| 0 <= i < owners.len() && #[trigger] leaf_set(owners[i]).contains(fd);
        assert(bound_owner(after,owners[i]));
        assert(owners[i] matches Some(owner) && owner.slot as u32 == fd);
        assert(slots(owners).contains(fd) && !without(after,slots(owners)).contains_key(fd));
        if fd < 3 {
            assert(before.contains_key(fd));
        }
    }
    assert(after =~= before.union_prefer_right(peers));
}

proof fn restore_owners(before: DescriptorTable, after: DescriptorTable, fork: DescriptorTable,
    owners: Seq<Option<FileDesc>>)
    requires extended(before,bindings(fork,owners),after), exclusive(fork,owners),
    ensures exclusive(after,owners), without(after,slots(owners)) =~= before, high_slots(owners),
{
    binding_slots(fork,owners);
    assert forall|i:int| 0 <= i < owners.len() implies bound_owner(after,#[trigger] owners[i]) by {
        if let Some(owner) = owners[i] {
            assert(leaf_set(owners[i]).contains(owner.slot as u32));
            assert(bindings(fork,owners).contains_key(owner.slot as u32));
        }
    }
    assert(without(after,slots(owners)) =~= before);
}

spec fn setup_inventory(before: DescriptorTable, after: DescriptorTable, ours: StdioPipes, theirs: ChildPipes) -> bool {
    let owners = theirs.owners() + ours.owners();
    &&& exclusive(after,owners)
    &&& slots(owners).disjoint(before.dom().to_iset())
    &&& without(after,slots(owners)) == before
    &&& occupied(before,3) ==> occupied(after,3)
}

// Only the native kernel supplies this sealed preparation scope.
pub(super) trait Prepare: Linux {}
impl<K:Linux> Prepare for K {}

pub(super) fn prepare<K:Prepare>(io:&mut K,command:&Command,default:Stdio,needs_stdin:bool)
    -> (r:Result<(StdioPipes,ChildPipes),K::Error>)
    requires default is Inherit, needs_stdin,
    ensures in_place_prepared(command,old(io),final(io),r),
        r is Err ==> final(io).table() == old(io).table(),
{
    setup_io(io,command,default,needs_stdin)
}

pub(super) closed spec fn in_place_prepared<K:Prepare>(command:&Command,before:&K,after:&K,
    result:Result<(StdioPipes,ChildPipes),K::Error>) -> bool {
    &&& native_commit::retains(before,after)
    &&& after.pipe_history().closed_input == before.pipe_history().closed_input
    &&& low::same_launches(before,after)
    &&& ordered(settings(command,Stdio::Inherit,true),before,after,result)
    &&& match result {
        Ok((ours,theirs)) => prepared(command,Stdio::Inherit,true,ours,theirs)
            && setup_inventory(before.table(),after.table(),ours,theirs)
            && after.pipe_history().allocated == before.pipe_history().allocated + allocated_pipes(ours),
        Err(error) => after.table() == before.table() && low::descriptor_failure(before.history().len(),after,error),
    }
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
    requires bound_owner(old(io).table(),Some(end)),
    ensures final(io).table() == release(old(io).table(),Some(end)),
        low::retired(old(io),final(io),end.slot),
        final(io).pipe_history().closed_input == if input {
            old(io).pipe_history().closed_input.push(end)
        } else { old(io).pipe_history().closed_input },
        final(io).pipe_history().launches == old(io).pipe_history().launches,
        final(io).pipe_history().allocated == old(io).pipe_history().allocated,
)]
fn close_endpoint<K: Linux>(io: &mut K, end: FileDesc, input: bool) {
    proof_decl! { let ghost before = *io; }
    let fd = end.as_raw_fd();
    low::close_owned(io, fd);
    if input {
        proof_decl! { let ghost closed = *io; }
        io.record_closed_input(verus_exec_expr!(Ghost(end)));
        proof! { native_commit::retain(&before,&closed,io); }
    }
}

#[verus_spec(
    requires bound_owner(old(io).table(),owner),
    ensures final(io).table() == release(old(io).table(),owner),
        native_commit::retains(old(io),final(io)),
        final(io).checks_ub() == old(io).checks_ub(),
        current_slots(final(io)) == release(current_slots(old(io)),owner),
        if let Some(end) = owner {
            low::retired(old(io),final(io),end.slot)
        } else { *old(io) == *final(io) },
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input, final(io).pipe_history().launches == old(io).pipe_history().launches,
        final(io).pipe_history().allocated == old(io).pipe_history().allocated,
)]
fn close_scoped<K: Linux>(io: &mut K, owner: Option<FileDesc>) {
    if let Some(owner) = owner {
        include!(concat!(env!("NATIVE_PIPES"), "/scope-drop.rs"));
    }
}

#[verus_spec(
    requires peers(before@,old(io).table(),child,parent),
    ensures final(io).table() == before@,
        retired_pair(old(io),final(io),(child,parent)),
        native_commit::retains(old(io),final(io)),
        low::decision(old(io).history(),old(io).checks_ub()) == low::decision(final(io).history(),final(io).checks_ub()),
        current_slots(final(io)) == release(release(current_slots(old(io)),parent),child.owned()),
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input, final(io).pipe_history().launches == old(io).pipe_history().launches,
        final(io).pipe_history().allocated == old(io).pipe_history().allocated,
)]
fn close_pair<K: Linux>(
    io: &mut K,
    before: Ghost<DescriptorTable>,
    child: ChildStdio,
    parent: Option<FileDesc>,
) {
    proof_decl! { let ghost start = *io; }
    let owned = match child {
        ChildStdio::Owned(fd) => Some(fd),
        _ => None,
    };
    close_scoped(io, parent);
    proof_decl! { let ghost first = *io; }
    close_scoped(io, owned);
    proof! {
        native_commit::retain(&start,&first,io);
        assert(pair_cut(&start,&first,io,(child,parent)));
    }
}

#[verus_spec(r =>
    ensures native_commit::retains(old(io),final(io)), match r {
        Ok((ours,theirs)) => prepared(command,default,needs_stdin,ours,theirs)
            && final(io).pipe_history().allocated == old(io).pipe_history().allocated + allocated_pipes(ours)
            && setup_inventory(old(io).table(),final(io).table(),ours,theirs)
            && (occupied(old(io).table(),3) ==> peers_above_stdio(theirs)),
        Err(error) => final(io).table() == old(io).table() && low::descriptor_failure(old(io).history().len(),final(io),error),
    },
    ordered(settings(command,default,needs_stdin),old(io),final(io),r),
    final(io).pipe_history().closed_input == old(io).pipe_history().closed_input, final(io).pipe_history().launches == old(io).pipe_history().launches,
)]
fn setup_io<K: Linux>(
    io: &mut K,
    command: &Command,
    default: Stdio,
    needs_stdin: bool,
) -> Result<(StdioPipes, ChildPipes), K::Error> {
    proof_decl! { let ghost initial = *io; }
    proof_decl! { let ghost mut cuts = Seq::empty(); }
    proof_decl! { let ghost mut drops = Seq::empty(); }
    proof_decl! { let ghost selected = settings(command,default,needs_stdin); }
    macro_rules! step {
        ($stdio:expr, $readable:literal $(; $prior:ident, $child:ident, $parent:ident)*) => {{
            proof_decl! { let ghost before = *io; }
            let result = to_child_stdio(io,$stdio,$readable);
            proof! { native_commit::retain(&initial,&before,io); cuts = cuts.push((*io,result)); }
            match result {
                Ok(pair) => pair,
                Err(error) => {
                    proof! { assert(low::descriptor_failure(initial.history().len(),io,error)); }
                    $(
                        proof_decl! { let ghost before_close = *io; }
                        close_pair(io,verus_exec_expr!(Ghost($prior)),$child,$parent);
                        proof! { native_commit::retain(&initial,&before_close,io); drops = drops.push(*io); }
                    )*
                    proof! { assert(partition(selected,&initial,io,Err(error),cuts,drops)); }
                    return Err(error);
                },
            }
        }};
    }
    proof_decl! { let ghost s0 = io.table(); }
    let streams = include!(concat!(env!("NATIVE_PIPES"), "/setup.rs"));
    proof! {
        assert(partition(selected,&initial,io,streams,cuts,drops));
        if occupied(s0,3) {
            if let Ok((ref ours,ref theirs)) = streams {
                let owners = theirs.owners() + ours.owners();
                assert forall|i:int| 0 <= i < 3 implies
                    ((#[trigger] theirs.sources()[i]) matches Some(fd) ==> fd >= 3) by {
                    let stream = if i == 0 { theirs.stdin } else if i == 1 { theirs.stdout } else { theirs.stderr };
                    assert(stream.source() == theirs.sources()[i] && owners[i] == stream.owned());
                    if let Some(fd) = stream.source() {
                        if fd < 3 {
                            assert(stream is Owned);
                            assert(bound_owner(io.table(),owners[i]));
                            assert(leaf_set(owners[i]).contains(fd as u32));
                            assert(slots(owners).contains(fd as u32));
                            assert(s0.contains_key(fd as u32));
                        }
                    }
                }
            }
        }
    }
    streams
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
        exclusive(release(table,input),seq![None,out,err]),
        without(release(table,input),slots(seq![None,out,err])) == before,
        high_slots(seq![input,out,err]) ==> high_slots(seq![None,out,err]),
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
    let retained = seq![None::<FileDesc>,out,err];
    assert(forall|i:int| 0 < i < retained.len() ==> #[trigger] retained[i] == rest[i-1]);
    assert(forall|i:int| 0 <= i < rest.len() ==> #[trigger] rest[i] == retained[i+1]);
    assert(slots(retained) =~= slots(rest));
    if high_slots(first + rest) {
        assert forall|slot:u32| #[trigger] slots(rest).contains(slot) implies slot >= 3 by {
            let i = choose|i:int| 0 <= i < rest.len() && #[trigger] leaf_set(rest[i]).contains(slot);
            assert((first+rest)[i+1] == rest[i]);
            assert(slots(first+rest).contains(slot));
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
    requires exclusive(old(io).table(),seq![stdin,stdout,stderr]),
    ensures final(io).table() == without(old(io).table(),slots(seq![stdin,stdout,stderr])),
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == without(current_slots(old(io)),slots(seq![stdin,stdout,stderr])),
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input, final(io).pipe_history().launches == old(io).pipe_history().launches,
        final(io).pipe_history().allocated == old(io).pipe_history().allocated,
)]
fn close_streams<K: Linux>(
    io: &mut K,
    stdin: Option<FileDesc>,
    stdout: Option<FileDesc>,
    stderr: Option<FileDesc>,
) {
    proof_decl! { let ghost origin = *io; }
    proof_decl! { let ghost before = io.table(); }
    proof! {
        let owners = seq![stdin,stdout,stderr];
        assert(owners[0] == stdin && owners[1] == stdout && owners[2] == stderr);
        close_frame(before,stdin,stdout);
        close_frame(before,stdin,stderr);
        close_frame(release(before,stdin),stdout,stderr);
    }
    close_scoped(io, stdin);
    proof_decl! { let ghost first = *io; }
    close_scoped(io, stdout);
    proof_decl! { let ghost second = *io; }
    close_scoped(io, stderr);
    proof! {
        native_commit::retain(&origin,&first,&second);
        native_commit::retain(&origin,&second,io);
        let owners = seq![stdin,stdout,stderr];
        stream_slots(owners,stdin,stdout,stderr);
        assert(io.table() =~= without(before,slots(owners)));
        assert(current_slots(io) =~= without(current_slots(&origin),slots(owners)));
    }
}

#[verus_spec(result =>
    requires old(attempt).issued@ is None, occupied(old(io).table(),3),
        supervised_command::environment(&command.env,launch_channel::borrowed(env)),
    ensures low::last_origin(final(io)) matches Some(origin) ==> retains(old(io).table(),origin.2),
        final(attempt).covers::<K>(command,old(attempt).entry@,old(io).pipe_history(),final(io).pipe_history(),result),
        final(io).table() == old(io).table(),
        native_commit::retains(old(io),final(io)),
        final(io).pipe_history().launches == old(io).pipe_history().launches.push((*stdio,
            match result { Ok(p) => Ok(p), Err(e) => Err((e,Channel {begin:old(io).trace(),end:final(io).trace()})) })),
        final(io).pipe_history().allocated == old(io).pipe_history().allocated,
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input,
        result matches Ok(process) ==> process.pid > 0 && process.fork_fields() == command.fork_fields()
            && process.streams() == *stdio && process.environment() == launch_channel::borrowed(env)
            && retains(old(io).table(),process.fork_table())
            && launch_channel::channel_birth(old(io).trace(),final(io).trace()) == Some(process.key()),
)]
fn launch_parent<K: Linux>(
    io: &mut K,
    attempt: &mut Attempt,
    command: &Command,
    stdio: &ChildPipes,
    env: Option<&Env>,
) -> Result<Process, K::Error> {
    proof_decl! { let ghost initial = io.trace(); }
    let observed = launch_channel::ordinary_fork(
        io,
        verus_exec_expr!(Ghost(launch_channel::Perspective::Parent(attempt.entry@))),
        &mut attempt.issued,
        verus_exec_expr!(Ghost((command.fork_fields(), *stdio))),
        verus_exec_expr!(Ghost(launch_channel::borrowed(env))),
    );
    let launch_channel::LaunchSide::Parent(reply) = observed else {
        unreachable!()
    };
    let result = match reply {
        launch_channel::Outcome::Admit(pid) => {
            let origin = verus_exec_expr!(Ghost(Channel {
                begin: initial,
                end: io.trace()
            }));
            Ok(include!(concat!(
                env!("RUST_PRE_EXEC"),
                "/channel-process.rs"
            )))
        }
        launch_channel::Outcome::Error(errno) => Err(K::Error::from_errno(errno)),
        launch_channel::Outcome::Panic(fault) => {
            io.spawn_panic(verus_exec_expr!(Ghost(initial)), fault);
            unreachable!()
        }
    };
    proof_decl! { let ghost after_channel = *io; }
    io.record_launch(
        verus_exec_expr!(Ghost(initial)),
        verus_exec_expr!(Ghost((*stdio, result))),
    );
    proof! { native_commit::retain(old(io),&after_channel,io); }
    result
}

#[verus_spec(r =>
    requires old(attempt).issued@ is None, occupied(old(io).table(),3), setup_inventory(origin@,old(io).table(),ours,theirs),
        supervised_command::environment(&command.env,launch_channel::borrowed(env)),
    ensures low::last_origin(final(io)) matches Some(origin) ==> retains(old(io).table(),origin.2),
        final(attempt).covers::<K>(command,old(attempt).entry@,old(io).pipe_history(),final(io).pipe_history(),
            match r { Ok((p,_)) => Ok(p), Err(e) => Err(e) }),
        native_commit::retains(old(io),final(io)), match r {
        Ok((process,kept)) => kept == ours && process.pid > 0 && process.fork_fields() == command.fork_fields() &&
            process.streams() == theirs && process.environment() == launch_channel::borrowed(env) &&
            retains(origin@,process.fork_table()) && retains(final(io).table(),process.fork_table()) &&
            exclusive(process.fork_table(),theirs.owners()+ours.owners()) &&
            exclusive(final(io).table(),ours.owners()) && without(final(io).table(),slots(ours.owners())) == origin@,
        Err(_) => final(io).table() == origin@,
    }, final(io).pipe_history().launches == old(io).pipe_history().launches.push((theirs,
        match r { Ok((p,_)) => Ok(p), Err(e) => Err((e,final(io).pipe_history().launches.last().1->Err_0.1)) })),
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input, final(io).pipe_history().allocated == old(io).pipe_history().allocated,
)]
fn finish_spawn<K: Linux>(
    io: &mut K,
    command: &Command,
    attempt: &mut Attempt,
    origin: Ghost<DescriptorTable>,
    ours: StdioPipes,
    theirs: ChildPipes,
    env: Option<&Env>,
) -> Result<(Process, StdioPipes), K::Error> {
    let launch = launch_parent(io, attempt, command, &theirs, env);
    proof! {
        if let Ok(ref process) = launch {
            let start = old(io).table();
            assert(retains(origin@,start)) by {
                assert forall|fd:u32| origin@.contains_key(fd) implies start.contains_key(fd)
                    && #[trigger] start[fd] == origin@[fd] by {
                    assert(without(start,slots(theirs.owners()+ours.owners())).contains_key(fd));
                }
            }
            transitive_retention(origin@,start,process.fork_table());
            keep_owners(start,process.fork_table(),theirs.owners()+ours.owners());
        }
        let child = theirs.owners();
        let both = child + ours.owners();
        assert forall|i:int| 0 <= i < child.len() implies bound_owner(io.table(),#[trigger] child[i]) by {
            assert(both[i] == child[i]);
        }
        assert forall|i:int,j:int| 0 <= i < j < child.len() implies
            (#[trigger] leaf_set(child[i])).disjoint(#[trigger] leaf_set(child[j])) by {
            assert(both[i] == child[i] && both[j] == child[j]);
        }
        survivors(io.table(),child,ours.owners());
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
    proof_decl! { let ghost forked = *io; }
    close_streams(io, child_stdin, child_stdout, child_stderr);
    proof! { native_commit::retain(old(io),&forked,io); }
    let p = match launch {
        Ok(p) => p,
        Err(error) => {
            proof_decl! { let ghost after_child = *io; }
            close_streams(io, ours.stdin, ours.stdout, ours.stderr);
            proof! { native_commit::retain(old(io),&after_child,io); }
            return Err(error);
        }
    };
    proof! {
        assert(retains(io.table(),forked.table()));
        transitive_retention(io.table(),forked.table(),p.fork_table());
    }
    include!(concat!(env!("NATIVE_PIPES"), "/spawn-success.rs"))
}

#[verus_spec(r =>
    requires command.hooks@.len() > 0,
    ensures r == Ok(None),
)]
fn fast_guard<K: Linux>(io: &K, command: &Command) -> Result<Option<()>, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/fast-guard.rs"))
}

#[verus_spec(r =>
    requires old(attempt).issued@ is None, occupied(old(io).table(),3), old(command).hooks@.len() > 0,
    ensures spawn_order(settings(old(command),default,needs_stdin),old(command).rejects_input(),old(io),final(io),r),
        final(attempt).covers::<K>(old(command),old(attempt).entry@,old(io).pipe_history(),final(io).pipe_history(),
            match r { Ok((p,_)) => Ok(p), Err(e) => Err(e) }),
        old(command).unchanged_except_validation(final(command)),
        native_commit::retains(old(io),final(io)),
        final(command).saw_nul == supervised_command::rejects_environment(old(command).saw_nul,&old(command).env),
        final(command).saw_nul ==> *final(io) == *old(io) && r == Err(K::Error::embedded_nul())
            && K::Error::embedded_nul().os_errno() is None,
        r matches Err(e) ==> !final(command).saw_nul && low::same_launches(old(io),final(io))
            ==> low::descriptor_failure(old(io).history().len(),final(io),e),
        r is Err ==> final(io).table() == old(io).table(),
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input,
        r matches Ok((process,ours)) ==> process.pid > 0 && process.fork_fields() == old(command).fork_fields() &&
            supervised_command::environment(&old(command).env,process.environment()) &&
            retains(old(io).table(),process.fork_table()) && retains(final(io).table(),process.fork_table()) &&
            exclusive(final(io).table(),ours.owners()) && without(final(io).table(),slots(ours.owners())) == old(io).table() &&
            final(io).pipe_history().launches == old(io).pipe_history().launches.push((process.streams(),Ok(process))) &&
            exclusive(process.fork_table(),process.streams().owners()+ours.owners()) &&
            prepared(old(command),default,needs_stdin,ours,process.streams()) && peers_above_stdio(process.streams()) &&
            final(io).pipe_history().allocated == old(io).pipe_history().allocated + allocated_pipes(ours),
)]
fn start<K: Linux>(
    io: &mut K,
    command: &mut Command,
    attempt: &mut Attempt,
    default: Stdio,
    needs_stdin: bool,
) -> Result<(Process, StdioPipes), K::Error> {
    proof_decl! { let ghost origin = io.table(); }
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

verus! {

impl Child {
    spec fn parent_pipes(self) -> StdioPipes {
        StdioPipes { stdin:endpoint(self.stdin),stdout:endpoint(self.stdout),stderr:endpoint(self.stderr) }
    }
}

// Rust rejects invalid command words before preparing any descriptors.
// A channel attempt, including a rejection without a child, consumes exactly
// the endpoints of the successful ordered setup on this descriptor table.
spec fn spawn_order<K:Linux>(choices:Streams,invalid:bool,a:&K,b:&K,
    reply:Result<(Process,StdioPipes),K::Error>) -> bool {
    let log = b.pipe_history().launches;
    if invalid {
        *a == *b && reply == Err(K::Error::embedded_nul())
    } else if low::same_launches(a,b) {
        reply matches Err(e) && ordered(choices,a,b,Err(e))
    } else {
        let child = log.last().0;
        &&& log == a.pipe_history().launches.push(log.last())
        &&& match reply {
            Ok((p,_)) => log.last().1 == Ok(p),
            Err(e) => log.last().1 matches Err((error,_)) && e == error,
        }
        &&& exists|ready:K,ours:StdioPipes|
            #[trigger] ordered(choices,a,&ready,Ok((ours,child)))
            && setup_inventory(a.table(),ready.table(),ours,child)
            && native_commit::retains(&ready,b)
            && ready.pipe_history().launches == a.pipe_history().launches
            && ready.pipe_history().allocated == b.pipe_history().allocated
            && (low::last_origin(b) matches Some(origin) ==> retains(ready.table(),origin.2) && origin.5 == child)
            && (reply matches Ok((p,kept)) ==> kept == ours && p.streams() == child)
    }
}

spec fn spawn_receipt<E>(command: Command, table: DescriptorTable, before: PipeHistory<E>, after: PipeHistory<E>, reply: Result<Child,E>) -> bool {
    &&& after.closed_input == before.closed_input
    &&& reply matches Ok(child) ==> {
        let ours = child.parent_pipes();
        &&& child.pid() > 0 && child.handle.fork_fields() == command.fork_fields()
        &&& supervised_command::environment(&command.env,child.handle.environment())
        &&& retains(table,child.handle.fork_table())
        &&& exclusive(child.handle.fork_table(),child.handle.streams().owners()+ours.owners())
        &&& after.launches == before.launches.push((child.handle.streams(),Ok(child.handle)))
        &&& after.allocated == before.allocated + allocated_pipes(ours)
        &&& prepared_fork(&command,ours,child.handle.streams())
    }
}

struct Attempt {
    entry: Ghost<Mask>,
    issued: Tracked<Option<launch_channel::ParentFork>>,
}

impl Attempt {
    spec fn mask(self) -> Option<crate::fork_mask::Receipt> {
        match self.issued@ { Some(token) => Some(token.mask()), None => None }
    }

    spec fn covers<K:Linux>(self, command:&Command, entry:Mask, before:PipeHistory<K::Error>, after:PipeHistory<K::Error>,
        result:Result<Process,K::Error>) -> bool {
        &&& self.entry@ == entry
        &&& self.issued@ matches Some(token) ==> token.belongs::<K::Task>(entry)
        &&& match result {
            Ok(process) => self.issued@ matches Some(token) && token.newborn() == Some(process.key())
                && token.mask() == process.fork_mask() && process.fork_origin().0 == process.key()
                && process.channel().admits(process.key()) && process.channel().mask() == Some(token.mask()),
            Err(error) => if after.launches == before.launches { self.issued@ is None } else {
                let channel = after.launches.last().1->Err_0.1;
                &&& after.launches == before.launches.push((after.launches.last().0,Err((error,channel))))
                &&& channel.reports(error) && channel.mask() == self.mask()
                &&& channel.origin() matches Some(origin) ==> origin.1 == command.fork_fields() && origin.5 == after.launches.last().0
                    && supervised_command::environment(&command.env,origin.4)
                    && (self.issued@ matches Some(token) && token.newborn() == Some(origin.0))
            },
        }
    }
}

struct Guarded<K:Linux> {
    start: Ghost<nat>,
    attempt: Attempt,
    kernel: K,
    phase: Ghost<Phase<Child,K::Error>>,
    // The reserve/release guard surrounds exactly these two observations of spawn.
    span: Ghost<Option<(K,K)>>,
}

impl<K:Linux> Slots for Guarded<K> {
    type Owner = Holder;
    type Child = Child;
    type Command = Command;
    type Error = K::Error;
    type History = (PipeHistory<K::Error>,Attempt,Option<(K,K)>);

    closed spec fn table(&self) -> DescriptorTable { self.kernel.table() }
    closed spec fn reserved(&self, count:u32) -> bool {
        self.start@ <= self.kernel.history().len()
            && (count > 0 ==> low::reserved(self.start@,&self.kernel,(count-1) as u32))
    }
    closed spec fn phase(&self) -> Phase<Child,K::Error> { self.phase@ }
    closed spec fn descriptor(owner: Holder) -> (u32,Descriptor) { owner.identity() }
    closed spec fn peers(child: Child) -> DescriptorTable { bindings(child.handle.fork_table(),child.parent_pipes().owners()) }
    closed spec fn admitted(command: &Command) -> bool { command.hooks@.len() > 0 }
    closed spec fn same_command(before: &Command, after: &Command) -> bool {
        before.unchanged_except_validation(after)
            && after.saw_nul == supervised_command::rejects_environment(before.saw_nul,&before.env)
    }
    closed spec fn history(&self) -> Self::History { (self.kernel.pipe_history(),self.attempt,self.span@) }
    closed spec fn preserves(before:&Self,after:&Self) -> bool {
        &&& before.start == after.start
        &&& native_commit::retains(&before.kernel,&after.kernel)
        &&& before.phase@ is Preparing && after.phase@ is Started ==> (after.span@ matches Some((a,b))
            && native_commit::retains(&before.kernel,&a) && native_commit::retains(&b,&after.kernel)
            && low::reserved(before.start@,&a,2))
        &&& if before.phase@ is Preparing {
            let from = before.kernel.history().len();
            match after.phase@ {
                Phase::Preparing => low::same_launches(&before.kernel,&after.kernel),
                Phase::Failed(slot,error) => low::descriptor_failure(from,&after.kernel,error)
                    && low::reservation_failed(&after.kernel,slot),
                Phase::Started(_,Err(error)) => low::same_launches(&before.kernel,&after.kernel)
                    ==> low::early(before.start@,&after.kernel,error,true),
                _ => true,
            }
        } else {
            &&& after.span == before.span
            &&& after.phase@ == before.phase@
            &&& low::same_launches(&before.kernel,&after.kernel)
            &&& low::decision(after.kernel.history(),after.kernel.checks_ub())
                == low::decision(before.kernel.history(),before.kernel.checks_ub())
        }
    }
    proof fn compose(before:&Self,during:&Self,after:&Self) {
        native_commit::retain(&before.kernel,&during.kernel,&after.kernel);
        if before.phase@ is Preparing && after.phase@ is Started {
            let (a,b) = after.span@->Some_0;
            if during.phase@ is Preparing {
                native_commit::retain(&before.kernel,&during.kernel,&a);
            } else {
                native_commit::retain(&b,&during.kernel,&after.kernel);
            }
        }
    }
    closed spec fn launched(command: Command, table: DescriptorTable, before: Self::History, after: Self::History,
        reply: Result<Child,K::Error>) -> bool {
        &&& after.1.covers::<K>(&command,before.1.entry@,before.0,after.0,match reply { Ok(child) => Ok(child.handle), Err(e) => Err(e) })
        &&& spawn_receipt(command,table,before.0,after.0,reply)
        &&& after.2 matches Some((a,b)) && a.table() == table && a.pipe_history() == before.0
            && b.pipe_history() == after.0 && spawn_order(settings(&command,Stdio::Inherit,true),
                command.rejects_input(),&a,&b,match reply { Ok(c) => Ok((c.handle,c.parent_pipes())), Err(e) => Err(e) })
        &&& reply matches Err(e) ==> before.0.launches == after.0.launches && e.os_errno() is None
            ==> supervised_command::rejects_environment(command.saw_nul,&command.env)
        &&& supervised_command::rejects_environment(command.saw_nul,&command.env) ==>
            reply == Err(K::Error::embedded_nul()) && after.0 == before.0
    }

    fn reserve(&mut self, slot: u32) -> (r: Result<Option<Holder>,K::Error>) {
        let result = low::reserve(&mut self.kernel,slot);
        if let Err(ref error) = result {
            proof { self.phase = Ghost(Phase::Failed(slot,*error)); }
        }
        result
    }

    fn release(&mut self, owner: Holder) -> (r: ()) {
        low::release(&mut self.kernel,owner)
    }

    fn launch(&mut self, command: &mut Command) -> (r: Result<Child,K::Error>) {
        let ghost before = self.kernel.table();
        let ghost history = self.kernel.pipe_history();
        let ghost reserved = self.kernel;
        self.attempt.issued = Tracked(None);
        let result = spawn(&mut self.kernel,command,&mut self.attempt);
        proof {
            if let Ok(ref child) = result {
                let owners = child.parent_pipes().owners();
                extended_owners(before,self.kernel.table(),child.handle.fork_table(),owners);
            } else {
                no_peers(before);
            }
            assert(self.kernel.pipe_history().closed_input == history.closed_input);
            assert(spawn_receipt(*command,before,history,self.kernel.pipe_history(),result));
            self.span = Ghost(Some((reserved,self.kernel)));
            self.phase = Ghost(Phase::Started(before,result));
        }
        result
    }
}

spec fn protected<K:Linux>(before:&K,after:&K,choices:Streams,invalid:bool,
    phase:Phase<Child,K::Error>,span:Option<(K,K)>) -> bool {
    match phase {
        Phase::Preparing => false,
        Phase::Failed(slot,e) => slot < 3 && low::same_launches(before,after)
            && low::descriptor_failure(before.history().len(),after,e) && low::reservation_failed(after,slot),
        Phase::Started(table,result) => span matches Some((a,b))
            && native_commit::retains(before,&a) && native_commit::retains(&b,after)
            && low::reserved(before.history().len(),&a,2)
            && guarded(before.table(),table) && a.table() == table
            && a.pipe_history() == before.pipe_history() && b.pipe_history() == after.pipe_history()
            && spawn_order(choices,invalid,&a,&b,
                match result { Ok(c) => Ok((c.handle,c.parent_pipes())), Err(e) => Err(e) }),
    }
}

pub(super) type Admitted = ((int,i32),(Peer,Peer));

// A successful handoff consumes only the stdin writer. The remaining
// endpoints must belong to the process and peers recorded at admission.
pub(super) closed spec fn stream_setup<K:Prepare>(before:&K,after:&K,choices:Streams,invalid:bool,
    result:Result<Admitted,K::Error>) -> bool {
    exists|at:K,phase,span| #[trigger] protected(before,&at,choices,invalid,phase,span)
        && native_commit::retains(&at,after) && low::same_launches(&at,after)
        && at.pipe_history().closed_input == before.pipe_history().closed_input
        && match phase {
            Phase::Started(_,Ok(c)) =>
                result == Ok((c.handle.key(),(peer(c.stdout),peer(c.stderr))))
                && match endpoint(c.stdin) {
                    Some(fd) => low::retired(&at,after,fd.slot)
                        && after.pipe_history().closed_input == at.pipe_history().closed_input.push(fd),
                    None => native_commit::unchanged_history(&at,after)
                        && after.pipe_history().closed_input == at.pipe_history().closed_input,
                },
            Phase::Started(_,Err(e)) | Phase::Failed(_,e) => at == *after && result == Err(e),
            _ => false,
        }
}

fn guarded_spawn<K:Linux>(io: &mut Guarded<K>, command: &mut Command) -> (r: Result<Child,K::Error>)
    requires old(command).hooks@.len() > 0, old(io).attempt.issued@ is None,
    ensures protected(&old(io).kernel,&final(io).kernel,old(command).stdio(),old(command).rejects_input(),
            final(io).phase@,final(io).span@),
        match final(io).phase@ {
            Phase::Started(_,reply) => r == reply,
            Phase::Failed(_,e) => r == Err(e),
            _ => false,
        },
        final(io).attempt.covers::<K>(old(command),old(io).attempt.entry@,old(io).kernel.pipe_history(),final(io).kernel.pipe_history(),
            match r { Ok(child) => Ok(child.handle), Err(e) => Err(e) }),
         old(command).unchanged_except_validation(final(command)),
        native_commit::retains(&old(io).kernel,&final(io).kernel),
        final(io).phase() is Started ==> guarded(old(io).table(),final(io).phase()->Started_0),
        r is Ok ==> !old(command).rejects_input(),
        spawn_receipt(*old(command),old(io).kernel.table(),old(io).kernel.pipe_history(),final(io).kernel.pipe_history(),r),
        r matches Err(e) ==> low::setup_error(&old(io).kernel,&final(io).kernel,e,
            old(command).rejects_input() && final(command).saw_nul),
        final(io).phase() is Started && supervised_command::rejects_environment(old(command).saw_nul,&old(command).env) ==>
            r == Err(K::Error::embedded_nul()) && final(io).kernel.pipe_history() == old(io).kernel.pipe_history(),
        final(io).kernel.pipe_history().closed_input == old(io).kernel.pipe_history().closed_input,
        match r {
            Ok(child) => {
                let owners = child.parent_pipes().owners();
                exclusive(final(io).table(),owners) && high_slots(owners)
                    && without(final(io).table(),slots(owners)) == old(io).table()
            },
            Err(_) => final(io).table() == old(io).table(),
        },
{
    proof {
        io.start = Ghost(io.kernel.history().len());
        io.phase = Ghost(Phase::Preparing);
    }
    let result = protect(io, command, 0);
    proof {
        if let Ok(ref child) = result {
            let owners = child.parent_pipes().owners();
            each_suffix_owner(child.handle.fork_table(),child.handle.streams().owners(),owners);
            restore_owners(old(io).table(),io.table(),child.handle.fork_table(),owners);
            let at = io.phase()->Started_0;
            transitive_retention(old(io).table(),at,child.handle.fork_table());
        }
    }
    result
}

}

#[verus_spec(r =>
    requires old(attempt).issued@ is None, occupied(old(io).table(),3), old(command).hooks@.len() > 0,
    ensures spawn_order(settings(old(command),Stdio::Inherit,true),old(command).rejects_input(),old(io),final(io),
            match r { Ok(child) => Ok((child.handle,child.parent_pipes())), Err(e) => Err(e) }),
        final(attempt).covers::<K>(old(command),old(attempt).entry@,old(io).pipe_history(),final(io).pipe_history(),
            match r { Ok(child) => Ok(child.handle), Err(e) => Err(e) }),
        old(command).unchanged_except_validation(final(command)),
        native_commit::retains(old(io),final(io)),
        final(command).saw_nul == supervised_command::rejects_environment(old(command).saw_nul,&old(command).env),
        final(command).saw_nul ==> *final(io) == *old(io) && r == Err(K::Error::embedded_nul())
            && K::Error::embedded_nul().os_errno() is None,
        r matches Err(e) ==> !final(command).saw_nul && low::same_launches(old(io),final(io))
            ==> low::descriptor_failure(old(io).history().len(),final(io),e),
        r is Err ==> final(io).table() == old(io).table(),
        final(io).pipe_history().closed_input == old(io).pipe_history().closed_input,
        r matches Ok(child) ==> child.handle.pid > 0 && child.handle.fork_fields() == old(command).fork_fields() &&
            supervised_command::environment(&old(command).env,child.handle.environment()) &&
            retains(old(io).table(),child.handle.fork_table()) && retains(final(io).table(),child.handle.fork_table()) &&
            exclusive(final(io).table(),seq![endpoint(child.stdin),endpoint(child.stdout),endpoint(child.stderr)]) &&
            without(final(io).table(),slots(seq![endpoint(child.stdin),endpoint(child.stdout),endpoint(child.stderr)])) == old(io).table() &&
            final(io).pipe_history().launches == old(io).pipe_history().launches.push((child.handle.streams(),Ok(child.handle))) &&
            exclusive(child.handle.fork_table(),child.handle.streams().owners()+child.parent_pipes().owners()) &&
            final(io).pipe_history().allocated == old(io).pipe_history().allocated + allocated_pipes(child.parent_pipes()) &&
            prepared_fork(old(command),child.parent_pipes(),child.handle.streams()),
)]
fn spawn<K: Linux>(
    io: &mut K,
    command: &mut Command,
    attempt: &mut Attempt,
) -> Result<Child, K::Error> {
    include!(concat!(env!("NATIVE_PIPES"), "/spawn.rs"))
}

#[verus_spec(
    requires bound_owner(old(io).table(),endpoint(input)),
    ensures final(io).table() == release(old(io).table(),endpoint(input)),
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == release(current_slots(old(io)),endpoint(input)),
        if let Some(end) = endpoint(input) {
            low::retired(old(io),final(io),end.slot)
        } else { native_commit::unchanged_history(old(io),final(io)) },
        final(io).pipe_history().closed_input == match endpoint(input) {
        Some(end) => old(io).pipe_history().closed_input.push(end), None => old(io).pipe_history().closed_input,
    }, final(io).pipe_history().launches == old(io).pipe_history().launches, final(io).pipe_history().allocated == old(io).pipe_history().allocated,
)]
fn close_input<K: Linux>(io: &mut K, input: Option<Endpoint>) {
    if let Some(end) = input {
        include!(concat!(env!("NATIVE_PIPES"), "/close.rs"));
    }
}

#[verus_spec(
    requires exclusive(old(io).table(),child.parent_pipes().owners()),
    ensures final(io).table() == without(old(io).table(),slots(child.parent_pipes().owners())),
        native_commit::retains(old(io),final(io)),
        current_slots(final(io)) == without(current_slots(old(io)),slots(child.parent_pipes().owners())),
        final(io).pipe_history() == old(io).pipe_history(),
)]
fn close_child<K: Linux>(io: &mut K, child: Child) {
    close_streams(
        io,
        endpoint_owned(child.stdin),
        endpoint_owned(child.stdout),
        endpoint_owned(child.stderr),
    );
}

#[verus_spec(r => ensures r == endpoint(value),)]
fn endpoint_owned(value: Option<Endpoint>) -> Option<FileDesc> {
    match value {
        Some(end) => Some(end.inner),
        None => None,
    }
}

#[verus_spec(r =>
    requires child.has_peers(old(io).table()),
    ensures final(io).table() == child.without_peers(old(io).table()),
        native_commit::retains(old(io),final(io)),
        final(io).pipe_history() == old(io).pipe_history(), r == child.unrestored_stop,
)]
fn release_child<K: Linux, M>(io: &mut K, child: LinuxChild<M>) -> Option<UnrestoredStop<i32>> {
    include!(concat!(env!("NATIVE_PIPES"), "/release-child.rs"))
}

#[verus_spec(r =>
    requires old(command).hooks@.len() > 0,
    ensures stream_setup(&old(io).kernel,&final(io).kernel,old(command).stdio(),old(command).rejects_input(),
            match r { Ok(c) => Ok((c.process().key(),c.peers())), Err(e) => Err(e) }),
        final(io).attempt.covers::<K>(old(command),entry@,old(io).kernel.pipe_history(),final(io).kernel.pipe_history(),
            match r { Ok(child) => Ok(child.process()), Err(e) => Err(e) }),
        old(command).unchanged_except_validation(final(command)), r is Err ==> final(io).kernel.table() == old(io).kernel.table(),
        native_commit::retains(&old(io).kernel,&final(io).kernel),
        r matches Err(e) ==> low::setup_error(&old(io).kernel,&final(io).kernel,e,
            old(command).rejects_input() && final(command).saw_nul),
        final(io).phase() is Started && supervised_command::rejects_environment(old(command).saw_nul,&old(command).env) ==>
            r == Err(K::Error::embedded_nul()) && final(io).kernel.pipe_history() == old(io).kernel.pipe_history(),
        r is Ok ==> !old(command).rejects_input(),
        r matches Ok(child) ==> child.watched == *watched && child.unrestored_stop is None &&
        child.pid() > 0 && child.process().fork_fields() == old(command).fork_fields() && child.handle.stdin is None &&
        supervised_command::environment(&old(command).env,child.process().environment()) &&
        retains(old(io).kernel.table(),child.process().fork_table()) &&
        child.has_peers(final(io).kernel.table()) &&
        child.without_peers(final(io).kernel.table()) == old(io).kernel.table() &&
        exclusive(final(io).kernel.table(),seq![endpoint(child.handle.stdout),endpoint(child.handle.stderr)]) &&
        without(final(io).kernel.table(),slots(seq![endpoint(child.handle.stdout),endpoint(child.handle.stderr)])) == old(io).kernel.table() &&
        child.output_pipes() == (requested(old(command)).1 || requested(old(command)).2) &&
        {
            let before = old(io).kernel.pipe_history();
            let after = final(io).kernel.pipe_history();
            let streams = child.process().streams();
            let ours = StdioPipes {
                stdin: if requested(old(command)).0 { Some(after.closed_input.last()) } else { None },
                stdout: endpoint(child.handle.stdout), stderr: endpoint(child.handle.stderr),
            };
            &&& after.launches == before.launches.push((streams,Ok(child.process())))
            &&& prepared_fork(old(command),ours,streams)
            &&& exclusive(child.process().fork_table(),streams.owners()+ours.owners())
            &&& after.closed_input == if let Some(input) = ours.stdin {
                before.closed_input.push(input)
            } else { before.closed_input }
            &&& after.allocated == before.allocated + allocated_pipes(ours)
        },
        r is Err ==> final(io).kernel.pipe_history().closed_input == old(io).kernel.pipe_history().closed_input,
)]
fn launch_adapter<K: Linux, M: Copy>(
    io: &mut Guarded<K>,
    command: &mut Command,
    watched: &M,
    entry: Ghost<Mask>,
) -> Result<LinuxChild<M>, K::Error> {
    io.attempt = Attempt {
        entry,
        issued: verus_exec_expr!(Tracked(None)),
    };
    proof_decl! { let ghost initial = io.kernel.table(); }
    include!(concat!(env!("NATIVE_PIPES"), "/adapter.rs"))
}

verus! {

spec fn peer(end: Option<Endpoint>) -> Peer {
    match endpoint(end) {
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
        (peer(self.handle.stdout),peer(self.handle.stderr))
    }

    pub(super) closed spec fn closed_input(&self) -> bool { self.handle.stdin is None }

    pub(super) closed spec fn has_peers(&self, table: DescriptorTable) -> bool {
        let owners = self.handle.parent_pipes().owners();
        exclusive(table,owners) && high_slots(owners)
    }

    pub(super) proof fn output_peers(&self, table: DescriptorTable)
        requires self.closed_input(),
        ensures self.has_peers(table) == has_output_peers(table,self.peers()),
            self.without_peers(table) == crate::launch::parent_without_peers(table,self.peers()),
    {
        let out = endpoint(self.handle.stdout);
        let err = endpoint(self.handle.stderr);
        let owners = self.handle.parent_pipes().owners();
        assert(owners =~= seq![None::<FileDesc>,out,err]);
        stream_slots(owners,None,out,err);
        assert(self.without_peers(table) =~= crate::launch::parent_without_peers(table,self.peers()));
        let separate = match self.peers() {
            (Some((out,_)),Some((err,_))) => out != err,
            _ => true,
        };
        assert(leaf_set(out).disjoint(leaf_set(err)) <==> separate) by {
            match (out,err) {
                (Some(out),Some(err)) => {
                    let (left,right) = (out.slot,err.slot);
                    assert((left as u32) == (right as u32) <==> left == right) by (bit_vector);
                    if left == right {
                        assert(leaf_set(Some(out)).contains(left as u32) && leaf_set(Some(err)).contains(left as u32));
                    } else {
                        assert forall|fd:u32| #[trigger] leaf_set(Some(out)).contains(fd) implies
                            !leaf_set(Some(err)).contains(fd) by {}
                    }
                },
                _ => {},
            }
        }
        if self.has_peers(table) {
            assert(bound_owner(table,owners[1]) && bound_owner(table,owners[2]));
            if let Some(file) = out {
                assert(leaf_set(owners[1]).contains(file.slot as u32));
                assert(slots(owners).contains(file.slot as u32));
            }
            if let Some(file) = err {
                assert(leaf_set(owners[2]).contains(file.slot as u32));
                assert(slots(owners).contains(file.slot as u32));
            }
            assert(leaf_set(owners[1]).disjoint(leaf_set(owners[2])));
            assert(has_output_peers(table,self.peers()));
        } else if has_output_peers(table,self.peers()) {
            assert forall|i:int| 0 <= i < owners.len() implies bound_owner(table,#[trigger] owners[i]) by {
                assert(i == 0 || i == 1 || i == 2);
            }
            assert forall|i:int,j:int| 0 <= i < j < owners.len() implies
                (#[trigger] leaf_set(owners[i])).disjoint(#[trigger] leaf_set(owners[j])) by {
                assert(i == 0 || (i == 1 && j == 2));
            }
            assert(exclusive(table,owners));
            assert forall|slot:u32| #[trigger] slots(owners).contains(slot) implies slot >= 3 by {
                let i = choose|i:int| 0 <= i < owners.len() && #[trigger] leaf_set(owners[i]).contains(slot);
                assert(i == 0 || i == 1 || i == 2);
            }
        }
    }

    pub(super) closed spec fn without_peers(&self, table: DescriptorTable) -> DescriptorTable {
        without(table,slots(self.handle.parent_pipes().owners()))
    }

    pub(super) fn has_output_pipes(&self) -> (r: bool)
        ensures r == self.output_pipes(),
    {
        include!(concat!(env!("NATIVE_PIPES"), "/admit.rs"))
    }

    pub(super) open spec fn output_pipes(&self) -> bool {
        self.pipes() != (false,false)
    }

    pub(super) open spec fn pipes(&self) -> (bool,bool) {
        (self.peers().0 is Some,self.peers().1 is Some)
    }

    pub(super) closed spec fn process(&self) -> Process { self.handle.handle }

    fn receipt(&self) -> (r: &Process)
        ensures *r == self.process(),
    { &self.handle.handle }

    pub(super) closed spec fn identity(&self) -> int { self.handle.handle.key().0 }

    pub(super) closed spec fn pid(&self) -> i32 { self.handle.pid() }

    pub(super) proof fn same_handle(&self, prior: &Self)
        requires self.handle == prior.handle,
        ensures self.pid() == prior.pid(), self.identity() == prior.identity(),
            self.process() == prior.process(), self.peers() == prior.peers(), self.closed_input() == prior.closed_input(),
    {}


}

impl Child {
    spec fn pid(&self) -> i32 {
        self.handle.pid
    }
}

impl<M> LinuxChild<M> {
    pub(super) fn child_id(&self) -> (r: i32)
        ensures r == self.pid(),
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

pub(super) closed spec fn raw_outcome(raw: i32, errno: i32) -> Result<(),i32> {
    if raw == -1 { Err(errno) } else { Ok(()) }
}

pub(super) closed spec fn dup_interrupted(errno: i32) -> bool { errno == EINTR }

pub(super) open spec fn preserves_launch_context<C: ChildState + ?Sized>(before: &C, after: &C) -> bool {
    &&& after.pid() == before.pid()
    &&& after.directory() == before.directory()
    &&& after.environ() == before.environ()
    &&& after.trace() == before.trace()
}

pub(super) trait ForkChild: ChildState {
    spec fn interruptions(&self) -> nat;

    fn raw_dup2(&mut self, source: i32, target: i32) -> (returned: (i32,i32))
        ensures
            preserves_launch_context(old(self),final(self)),
            returned.0 == -1 || returned.0 == target,
            returned.0 != -1 ==> old(self).table().contains_key(source as u32),
            final(self).moves() == old(self).moves().push(Move {
                source, target, result: raw_outcome(returned.0,returned.1),
            }),
            final(self).table() == if returned.0 == -1 { old(self).table() }
                else { moved(old(self).table(),source,target) },
            returned.0 == -1 && dup_interrupted(returned.1)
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
    pub(super) closed spec fn sources(&self) -> Seq<Option<i32>> {
        seq![self.stdin.source(),self.stdout.source(),self.stderr.source()]
    }
}

pub(super) closed spec fn recorded<K: ForkChild>(io: &K) -> Snapshot {
    Snapshot {table:io.table(),moves:io.moves()}
}

pub(super) proof fn preserves_remap<K: ForkChild>(before: &K, after: &K)
    requires before.table() == after.table(), before.moves() == after.moves(),
    ensures recorded(before) == recorded(after),
{}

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
pub(super) proof fn in_place_self_dup<C:ForkChild>(child:&ChildPipes,before:&C,after:&C,slot:u32)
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

// The child inherits the guarded slots before remapping. Its prepared peer
// handles remain live above slot 2 and cannot be overwritten by those moves.
proof fn exec_projection(
    sources: Seq<Option<i32>>, original: DescriptorTable, before: Snapshot, after: Snapshot, slot: u32,
)
    requires sources.len() == 3, slot < 3, guarded(original,before.table),
        routes(sources,before,after,Ok(())),
        sources[slot as int] matches Some(fd) ==> fd >= 3,
    ensures assigned(sources,slot,original,before.table,after_exec(slot,after.table)),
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

#[verus_spec(r => ensures preserves_launch_context(old(io),final(io)),
    final(io).moves() == old(io).moves().push(Move {source,target,result:r}),
    evolved(old(io).table(),final(io).table(),source,target,r),
    r == Err(EINTR) ==> final(io).interruptions() < old(io).interruptions(),
)]
fn dup2<K: ForkChild>(io: &mut K, source: i32, target: i32) -> Result<(), i32> {
    let (raw, errno) = io.raw_dup2(source, target);
    include!(concat!(env!("NATIVE_PIPES"), "/dup-cvt.rs"))
}

#[verus_spec(r => ensures preserves_launch_context(old(io),final(io)),
    finished(old(io).moves(),final(io).moves(),source,target,r),
    evolved(old(io).table(),final(io).table(),source,target,r),
)]
fn dup_until<K: ForkChild>(io: &mut K, source: i32, target: i32) -> Result<(), i32> {
    proof_decl! { let ghost start = io.moves(); }
    include!(concat!(env!("NATIVE_PIPES"), "/dup-retry.rs"))
}

#[verus_spec(r => ensures preserves_launch_context(old(io),final(io)),
    bound(source,target,recorded(old(io)),recorded(final(io)),r),
)]
fn bind<K: ForkChild>(io: &mut K, source: Option<i32>, target: i32) -> Result<(), i32> {
    match source {
        Some(fd) => dup_until(io, fd, target),
        None => Ok(()),
    }
}

#[verus_spec(r => ensures preserves_launch_context(old(io),final(io)),
    routes(stdio.sources(),recorded(old(io)),recorded(final(io)),r),
)]
pub(super) fn remap<K: ForkChild>(io: &mut K, stdio: &ChildPipes) -> Result<(), i32> {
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

verus! {
pub(super) closed spec fn prepared_fork(command: &Command, ours: StdioPipes, child: ChildPipes) -> bool {
    prepared(command,Stdio::Inherit,true,ours,child) && peers_above_stdio(child)
}

pub(super) open spec fn same_high(before: DescriptorTable, after: DescriptorTable) -> bool {
    forall|fd:u32| 3 <= fd ==> (#[trigger] after.contains_key(fd)) == before.contains_key(fd)
        && (before.contains_key(fd) ==> after[fd] == before[fd])
}
}

#[verus_spec(r =>
    requires prepared_fork(command,ours@,*child),
        guarded(original@,old(io).table()),
    ensures preserves_launch_context(old(io),final(io)),
        routes(child.sources(),recorded(old(io)),recorded(final(io)),r),
        same_high(old(io).table(),final(io).table()),
        forall|slot:u32| slot >= 3 ==> #[trigger] after_exec(slot,final(io).table()) == after_exec(slot,old(io).table()),
        r == Ok(()) ==> forall|slot:u32| slot < 3 ==>
            assigned(child.sources(),slot,original@,old(io).table(),#[trigger] after_exec(slot,final(io).table())),
)]
pub(super) fn guarded_remap<K: ForkChild>(
    io: &mut K,
    command: &Command,
    ours: Ghost<StdioPipes>,
    child: &ChildPipes,
    original: Ghost<DescriptorTable>,
) -> Result<(), i32> {
    proof_decl! { let ghost before = recorded(io); }
    let result = remap(io, child);
    proof! {
        reveal(prepared_fork);
        let after = recorded(io);
        let (states,results) = choose|states: Seq<Snapshot>, results: Seq<Result<(),i32>>|
            route_prefix(child.sources(),before,after,result,states,results);
        assert forall|fd:u32| 3 <= fd implies (#[trigger] after.table.contains_key(fd)) == before.table.contains_key(fd)
            && (before.table.contains_key(fd) ==> after.table[fd] == before.table[fd])
        by { preserved(child.sources(),states,results,0,results.len() as int,fd); }
        assert(same_high(before.table,after.table));
        assert(same_high(old(io).table(),io.table()));
        assert forall|slot:u32| slot >= 3 implies #[trigger] after_exec(slot,io.table()) == after_exec(slot,before.table) by {
            assert(io.table().contains_key(slot) == before.table.contains_key(slot));
        }

        if result == Ok(()) {
            assert forall|slot:u32| slot < 3 implies
                assigned(child.sources(),slot,original@,before.table,#[trigger] after_exec(slot,io.table()))
            by {
                exec_projection(child.sources(),original@,before,recorded(io),slot);
            }
        }
    }
    result
}
