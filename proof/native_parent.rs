//! Carry the supplied command through the actual Linux parent launch adapter.

use super::*;
use crate::diagnostic::Line;
use crate::group::Group;
use crate::inheritance::{self as files, DescriptorFlags};
use crate::launch::{self, Parent, Report, Stage, State};
use crate::native_child;
use crate::native_delivery::{self as delivery, ProcessId};
use crate::native_diagnostic::WriteLine;
use crate::native_invocation::{self, Linux as Invocation};
use crate::native_task::Current;
use crate::native_wait::Error;
use crate::path_coordinates::WorkingDirectory;
use crate::publication::Publication;
use crate::reap::Completed;
use crate::signals::{self, SignalIo, SignalState};
use crate::staged::Duplicate;
use crate::supervision::DirectChild;
use crate::wake::{self, Schedule, Scheduled, Timeline, pending_after_spawn};
use crate::{
    artifact_exact_write, command_drop, launch_channel, native_reservation::TempDir,
    public_publication, reservation::Reserved, response_stage, supervised_command,
};
use crate::{diagnostic_exit::WriteResult, native_diagnostic as diag, public_exec};
use crate::{fork_mask, native_group, native_signals};
use supervised_command::{Child, Effect, hook_prefix, hook_run};

verus! {
proof fn pending_cut_cases(terminal: crate::child::WaitStatus)
    ensures ({
        let before = Schedule { now:1, waitable_at:2, terminal, notify_delay:0, pending:true };
        let rejected = Schedule { now:3, ..before };
        let admitted = Schedule { now:3, waitable_at:3, notify_delay:0, ..before };
        &&& pending_after_spawn(before,admitted,true)
        &&& !pending_after_spawn(before,Schedule { pending:false, ..admitted },true)
        &&& !pending_after_spawn(Schedule { pending:false, ..before },Schedule { pending:false, ..admitted },true)
        &&& pending_after_spawn(Schedule { pending:false, ..before },rejected,false)
        &&& pending_after_spawn(Schedule { pending:false, ..before },Schedule { pending:false, ..rejected },false)
        &&& !pending_after_spawn(before,Schedule { pending:false, ..rejected },false)
    }),
{}

// The private launch receipt supplies the actual native mask calls in the
// same calling thread. Atfork handlers and other participants preserve its
// signal configuration and do not consume blocked SIGCHLD. A guarded
// parent wait can reap a status without dequeuing this signal. Linux
// supplies elapsed time and the new child's identity and notification time.
pub(crate) trait ForkTimeline: LaunchKernel<Error=Error> + native_group::Observed
    + response_stage::Fcntl<Lease, DuplicateFrame=(PipeHistory<Error>,Seq<launch_channel::Event>)> {
    proof fn observe_duplicate_frame(&self)
        ensures self.duplicate_frame() == (self.pipe_history(),self.trace());
    type Child: native_child::Kernel<Task=Self::Task>;

    // Consume the observation of this caller. Without a fork, only
    // elapsed time and asynchronous notification can change.
    fn returned(prior:Self::Child, observed:Tracked<Option<launch_channel::ParentFork>>,
        child:Ghost<Option<launch_channel::Birth>>) -> (native:Self::Child)
        requires observed@ matches Some(token) ==> token.belongs::<Self::Task>(prior.blocked()),
            child@ is Some ==> (observed@ matches Some(token) && token.newborn() == child@),
        ensures same_thread(&prior,&native),
            native.owner() == match child@ { Some(key) => key, None => prior.owner() },
            native.blocked() == match observed@ { Some(token) => token.mask().returned, None => prior.blocked() },
            wake::guarded(&prior) && (observed@ matches Some(token) ==> fork_mask::protects_notification(token.mask()))
                ==> pending_after_spawn(prior.schedule(),native.schedule(),child@ is Some);
}
pub(crate) open spec fn same_thread<N:native_child::Kernel>(prior:&N, after:&N) -> bool {
    &&& forall|sig:i32| #[trigger] after.disposition(sig) == prior.disposition(sig)
    &&& prior.first_unmask() == after.first_unmask()
    &&& prior.chronology() == after.chronology()
}
spec fn last_fork<K: ForkTimeline>(kernel:&K) -> Option<Process> {
    let launches = kernel.pipe_history().launches;
    if launches.len() > 0 && launches.last() is Ok {
        Some(launches.last()->Ok_0)
    } else { None }
}
pub(crate) closed spec fn forked_mask<K: ForkTimeline>(kernel:&K) -> Option<ISet<i32>> {
    match last_fork(kernel) {
        Some(child) => Some(child.fork_mask().entry.members()),
        _ => None,
    }
}
spec fn inherited_from<K: ForkTimeline>(kernel:&K) -> Option<((int,i32),DescriptorTable)> {
    match last_fork(kernel) {
        Some(child) => Some((child.fork_origin().0,child.fork_table())),
        None => None,
    }
}
pub(crate) open spec fn before_supervisor(fields:ForkFields) -> LaunchImage {
    (fields.1.drop_last(),fields.2,fields.3)
}
spec fn forked_image<K:ForkTimeline>(actor:&K) -> Option<(LaunchImage,ChildSetup<Mask,Action>)> {
    match low::last_origin(actor) {
        Some(origin) => {
            let fields = origin.1;
            if fields.1.len() > 0 && fields.1.last() is Supervisor && launch_channel::distinct::<K::Task>(origin.0)
                && supervised_command::environment(&fields.3.env,origin.4) {
                Some((before_supervisor(fields),fields.1.last()->Supervisor_0))
            } else { None }
        },
        None => None,
    }
}
pub(crate) closed spec fn original_image<K:ForkTimeline>(actor:&K,expected:LaunchImage) -> bool {
    forked_image(actor) matches Some((image,_)) && image == expected
}
pub(crate) open spec fn admitted<K:ForkTimeline,S>(
    release:&ParentRelease<S,K>, command:&Command, admission:crate::supervision::Admission,
) -> bool {
    &&& !command.rejects_input()
    &&& admission.target == release.supervised.target()
    &&& low::last_origin(&release.retiring) matches Some(origin)
        && origin.0 == (admission.handle,admission.pid)
        && origin.1.0 == (command.identity@,Some(admission.group.configured()))
        && files::captured_bindings(release.command.captures(),origin.2)
}
pub(crate) open spec fn borrowed(lease:Option<&Lease>) -> Option<Lease> {
    match lease { Some(file) => Some(*file), None => None }
}
pub(crate) open spec fn launched<K:ForkTimeline,S>(
    before:&K, command:&Command, lease:Option<Lease>, release:&ParentRelease<S,K>,
    admission:crate::supervision::Admission,
) -> bool {
    let actual = &release.command;
    let origin = low::last_origin(&release.retiring)->Some_0;
    let image = files::supplied_image(command,actual,lease is Some);
    &&& release.stage matches Stage::Spawned(a,_,_) && a == admission
    &&& admitted(release,command,admission)
    &&& files::captured_bindings(command.captures(),before.table())
    &&& release.inherited() == Some((origin.0,origin.2))
    &&& original_image(&release.retiring,image)
    &&& origin.1.1.len() > 0 && origin.1.1.last() is Supervisor
    &&& origin.1.1.drop_last() == image.0 && origin.1.2 == image.1 && origin.1.3 == image.2
    &&& supervised_command::environment(&command.env,origin.4)
    &&& launch::placement(before.table(),release.retiring.table(),command,actual,lease,release.stage)
    &&& lease is Some ==> files::marked(actual.captures().last()[0],origin.2,true)
}
struct LinuxLaunch<K: ForkTimeline, const MUSL:bool> {
    pipes: Guarded<K>,
    saved: Option<ChildSetup<Mask,Action>>,
    stage: Ghost<Stage<Mask,Error>>,
}
impl<K: ForkTimeline,const MUSL:bool> Parent for LinuxLaunch<K,MUSL> {
    type Mask = Mask;
    type Action = Action;
    type Child = native_child::LinuxChild<K::Child>;
    type Command = Command;
    type Error = Error;
    type Actor = K;
    type Signals = Restored<K::Child,MUSL>;

    closed spec fn actor(&self) -> K { self.pipes.kernel }

    closed spec fn streams(command:&Command) -> Streams { command.stdio() }
    closed spec fn has_nul(command:&Command) -> bool {
        command.saw_nul
    }
    closed spec fn before_supervisor(command:&Command) -> LaunchImage { before_supervisor(command.fork_fields()) }
    closed spec fn forked_image(&self) -> Option<(LaunchImage,ChildSetup<Mask,Action>)> { forked_image(&self.pipes.kernel) }

    closed spec fn state(&self) -> State<Mask,Action,Error> { State { saved: self.saved, stage: self.stage@ } }

    closed spec fn pipe_diagnostic() -> Error { Error::ImplicitPipes }

    closed spec fn watches(mask: Mask) -> bool { mask.members() == delivery::watched() }

    closed spec fn supervisor(command:&Command) -> Option<ChildSetup<Mask,Action>> {
        let hooks = command.hooks@;
        if hooks.len() > 0 && hooks.last() is Supervisor { Some(hooks.last()->Supervisor_0) } else { None }
    }

    closed spec fn holds(&self, admission: crate::supervision::Admission) -> bool {
        has_output_peers(self.pipes.kernel.table(), admission.peers)
    }

    closed spec fn invoked(&self) -> Option<(int,Option<i32>)> {
        match last_fork(&self.pipes.kernel) {
            Some(child) => Some(child.fork_fields().0),
            None => None,
        }
    }

    closed spec fn table(&self) -> DescriptorTable { self.pipes.kernel.table() }

    closed spec fn inherited(&self) -> Option<((int,i32),DescriptorTable)> {
        inherited_from(&self.pipes.kernel)
    }

    closed spec fn forked_mask(&self) -> Option<ISet<i32>> { forked_mask(&self.pipes.kernel) }

    fn protect(&mut self, setup: ChildSetup<Mask,Action>) {
        self.saved = Some(setup);
    }

    fn select_group(&mut self) -> Group {
        let choice = crate::group::choose(&mut self.pipes.kernel);
        proof { old(self).pipes.kernel.descriptor_cut(); self.pipes.kernel.descriptor_cut(); }
        choice
    }

    fn configure(&mut self, command: &mut Command, group: Group) {
        command.pgroup = Some(group.argument());
        self.stage = Ghost(Stage::Configured(group));
    }

    closed spec fn lease_denied(before:&K,after:&K,slot:u32,error:Error) -> bool {
        lease_denied(before,after,slot,error)
    }

    fn attach_lease(&mut self, command: &mut Command, file: &Lease) -> Result<(),Error> {
        let result = files::attach_lease(&mut self.pipes, command, file);
        proof {
            if let Err(error) = result {
                self.stage = Ghost(Stage::LeaseFailed(self.stage@->Configured_0,error));
            }
        }
        result
    }

    fn install(&mut self, command: &mut Command, setup: ChildSetup<Mask,Action>) {
        command.hooks.push(CommandHook::Supervisor(setup));
        proof {
            command.preserves_captures(old(command),CommandHook::Supervisor(setup));
            assert(command.hooks@.drop_last() =~= old(command).hooks@);
            broadcast use Seq::lemma_push_map_commute;
            assert(command.fork_fields().1.drop_last() =~= old(command).fork_fields().1);
        }
        self.stage = Ghost(Stage::Armed(self.stage@->Configured_0));
    }

    fn spawn(&mut self, command: &mut Command, watched: &Mask,
        signals: &mut Self::Signals,
    ) -> Result<Self::Child,Error> {
        proof { reveal(low::routed); }
        let ghost group = self.stage@->Armed_0;
        let prior = signals.lend();
        let ghost before = old(signals).signal_schedule()->Some_0;
        let reply = launch_adapter(&mut self.pipes,command,watched,Ghost(prior.blocked()));
        let mut observed = Tracked(None);
        proof { vstd::modes::tracked_swap(self.pipes.issued.borrow_mut(),observed.borrow_mut()); }
        proof {
            if let Some(token) = observed@ {
                token.observed::<K::Task>(prior.blocked());
                fork_mask::parent_mask(token.mask());
            }
            if low::born(&old(self).pipes.kernel,&self.pipes.kernel) {
                let hooks = old(command).hooks@;
                let origin = low::last_origin(&self.pipes.kernel)->Some_0;
                assert(hooks[hooks.len()-1] == CommandHook::Supervisor(self.saved->Some_0));
                assert(origin.1.1.last() == Capture::Supervisor(self.saved->Some_0));
                assert(observed@ matches Some(token) && token.newborn() == Some(origin.0));
                assert(launch_channel::distinct::<K::Task>(origin.0));
            }
        }
        let ghost born = match reply { Ok(ref child) => Some(child.process().key()), Err(_) => None };
        let native = K::returned(prior,observed,Ghost(born));
        assert(pending_after_spawn(before,native.schedule(),reply is Ok));
        match reply {
            Err(error) => {
                signals.resume(native);
                proof { assert(pending_after_spawn(before,signals.signal_schedule()->Some_0,false)); }
                self.stage = Ghost(Stage::Failed(error));
                Err(error)
            }
            Ok(child) => {
                proof { child.process().observed_fork(); }
                let owned = native_child::admit(child,native,Ghost(group));
                proof { assert(pending_after_spawn(before,owned.schedule(),true)); }
                self.stage = Ghost(Stage::Spawned(owned.state().admission,*watched,None));
                Ok(owned)
            }
        }
    }

    fn pipe_error() -> Error { native_child::pipe_error() }

    fn release_child(
        &mut self, child: Self::Child, signals: &mut Self::Signals, Ghost(completed): Ghost<Completed<Error>>,
    ) -> Option<UnrestoredStop<Error>> {
        let ghost state = child.state();
        let ghost blocked = child.calling_mask();
        let (handle,native) = child.into_handle();
        let ghost chronology = native.chronology();
        let ghost schedule = native.schedule();
        let stop = native_child::stop_error(release_child(&mut self.pipes.kernel,handle));
        signals.resume(native);
        self.stage = Ghost(Stage::Spawned(state.admission,self.stage@->Spawned_1,
            Some(launch::Finished { completed,
                stop, chronology, schedule, blocked })));
        stop
    }

    fn release(&mut self, _signals: &Self::Signals) {
        self.saved = None;
    }
}
pub(super) fn enable_lease<K: response_stage::SetFd<Lease>>(
    entry: &mut CommandHook, flags: &mut response_stage::LinuxFlags<K,Lease>,
) -> (r: Result<(),Error>)
    requires (*old(entry)) is Lease, old(flags).calls().len() == 0,
    ensures (*final(entry)) is Lease, (*final(entry))->Lease_0.owners() == (*old(entry))->Lease_0.owners(),
        final(flags).frame() == old(flags).frame(),
        native_commit::retains(&old(flags).0,&final(flags).0),
        (*final(entry))->Lease_0.armed(), r is Ok || r matches Err(Error::Os(_)),
        files::flag_pass((*old(entry))->Lease_0.owners(),old(flags).table(),final(flags).table(),final(flags).calls(),false,r),
        files::hook_effect((*old(entry))->Lease_0.owners(),old(flags).table(),final(flags).table(),false,r is Ok),
{
    let CommandHook::Lease(hook) = entry else { unreachable!() };
    let r = hook.enable(flags);
    proof { flags.errors_are_os(); }
    r
}
pub(crate) type LeaseFrame = (Seq<Effect>,usize,usize,Seq<Move>,usize,bool);
pub(crate) trait CallerHooks: Child + Invocation<Auxiliary=supervised_command::SignalFrame> + response_stage::SetFd<Lease, FlagFrame=LeaseFrame> {
    // None for the in-place caller. A forked actor retains its birth across effects.
    spec fn child_birth(&self) -> Option<launch_channel::Birth>;

    type Error: LaunchError;
    // Preserve the whole stop before projecting its optional OS number.
    spec fn hook_end(&self) -> supervised_command::End<Self::Error>;

    // Two views of the same live task at a callback boundary.
    fn observe_restore_frame(&self)
        ensures Self::fcntl_target() == self.target(), self.image() == (self.table(),self.exec_context().ready.1),
            self.frame().0.0 == self.pid(), self.frame().0.1 == self.directory(), self.frame().1.1 == self.environ(),
            self.installed() is None, self.image().1 != native_invocation::libc::SIG_ERR;

    fn observe_lease_frame(&self)
        ensures self.flag_frame() == (self.trace(),self.directory(),self.environ(),self.moves(),
            self.image().1,self.errno_state() is Pending);

    fn caller_hook(&mut self, index:usize, key:Ghost<int>, private:Ghost<Option<u32>>) -> (r: Result<(),Option<i32>>)
        ensures (private@ matches Some(slot) ==> (old(self).table().contains_key(slot)
            ==> final(self).table().contains_key(slot) && final(self).table()[slot] == old(self).table()[slot])),
            final(self).pid() == old(self).pid(),
            !(old(self).errno_state() is Pending) ==> !(final(self).errno_state() is Pending),
            final(self).trace() == old(self).trace().push(Effect::Hook(index,Observation::Caller(key@),
                (old(self).directory(),old(self).environ()),(old(self).image(),final(self).image()),
                match r { Ok(()) => Ok(()), Err(raw) => Err(crate::pre_exec::os_errno(raw)) })),
            r matches Err(raw) ==> match final(self).hook_end() {
                supervised_command::End::Failure(supervised_command::Failure::Native(error)) => error.os_errno() == raw,
                supervised_command::End::Failure(_) => false,
                _ => private@ is None,
            },
        no_unwind;
}
spec fn prefix_captures(command: &Command, count:int, admissible: spec_fn(Lease) -> bool) -> bool {
    forall|i:int| 0 <= i < count ==>
        match #[trigger] command.hooks@[i].capture() {
            Capture::Caller(_) | Capture::Restore(_) => true,
            Capture::Lease(owners) => forall|j:int| 0 <= j < owners.len() ==> admissible(#[trigger] owners[j]),
            Capture::Supervisor(_) => false,
        }
}
pub(crate) closed spec fn ignores_channel(command: &Command, private: u32) -> bool {
    prefix_captures(command, command.hooks@.len() - 1, |owner:Lease| owner.slot() != private)
}
pub(crate) closed spec fn owns_prefix(command: &Command, table: DescriptorTable) -> bool {
    prefix_captures(command, command.hooks@.len() - 1, |owner:Lease| table.contains_key(owner.slot())
        && table[owner.slot()].description == owner.description())
}
pub(crate) closed spec fn direct_captures(command: &Command) -> bool {
    prefix_captures(command,command.hooks@.len() as int, |owner:Lease| true)
}
pub(crate) proof fn direct_tool(command:&Command,restore:Option<crate::caller::CallerState>)
    requires command.tool_caller(restore),
    ensures direct_captures(command),
{
    let first = if restore is Some { 1int } else { 0int };
    let hooks = command.fork_fields().1;
    assert forall|i:int| 0 <= i < command.hooks@.len() implies !(#[trigger] command.hooks@[i].capture() is Supervisor) by {
        assert(command.hooks@[i].capture() == hooks[i]);
        if i >= first { assert(hooks[i] == Capture::Lease(command.captures()[i-first])); }
    }
}
pub(crate) proof fn outside_prefix(command: &Command, table: DescriptorTable, private: u32)
    requires owns_prefix(command,table), !table.contains_key(private),
    ensures ignores_channel(command,private),
{
    assert forall|i:int| 0 <= i < command.hooks@.len() - 1 implies
        match #[trigger] command.hooks@[i].capture() {
            Capture::Caller(_) | Capture::Restore(_) => true,
            Capture::Lease(owners) => forall|j:int| 0 <= j < owners.len() ==> (#[trigger] owners[j].slot()) != private,
            Capture::Supervisor(_) => false,
        }
    by {
        if let Capture::Lease(owners) = command.hooks@[i].capture() {
            assert forall|j:int| 0 <= j < owners.len() implies (#[trigger] owners[j].slot()) != private by {
                assert(table.contains_key(owners[j].slot()));
            }
        }
    }
}
spec fn hook_events(log:Seq<Effect>) -> Seq<Effect> {
    log.filter(|event:Effect| event is Hook)
}
pub(crate) enum Observation {
    Caller(int),
    Restore(native_invocation::Errno, crate::native_fcntl::Target,
        native_invocation::Controls, native_invocation::Controls),
    Lease(files::Calls<Error>),
}

// On either launch path a failed lease retains the actual call prefix.
// The first rejected owner fixes the errno even when no bit changed.
#[verifier::opaque]
pub(crate) open spec fn matching_capture(captures:Seq<Capture>, event:Effect) -> bool {
    event matches Effect::Hook(index,source,_,images,reply) ==>
        index < captures.len() && match (captures[index as int],source) {
            (Capture::Caller(key), Observation::Caller(actual)) => key == actual,
            (Capture::Restore(state), Observation::Restore(errno,target,before,after)) =>
                native_invocation::restore_calls(target,before,after,images.0,images.1,state,reply)
                && (reply matches Err(e) ==> errno == native_invocation::Errno::Read(e)),
            (Capture::Lease(owners), Observation::Lease(calls)) =>
                files::flag_pass(owners,images.0.0,images.1.0,calls,false,
                    match reply { Ok(_) => Ok(()), Err(e) => Err(Error::Os(e)) }),
            _ => false,
        }
}
pub(crate) closed spec fn armed_after(before:&Command, after:&Command, log:Seq<Effect>) -> bool {
    let hooks = hook_events(log);
    &&& forall|i:int| 0 <= i < hooks.len() ==> {
        let event = #[trigger] hooks[i];
        event is Hook && event->Hook_0 == i && matching_capture(before.fork_fields().1,event)
    }
    &&& forall|i:int| 0 <= i < before.hooks@.len() ==> {
        let entry = #[trigger] after.hooks@[i];
        if i < hooks.len() {
            before.hooks@[i] is Lease ==> entry is Lease && entry->Lease_0.armed()
        } else { entry == before.hooks@[i] }
    }
}
pub(crate) proof fn no_hooks(before:&Command, after:&Command)
    requires before.hooks@ == after.hooks@,
    ensures armed_after(before,after,Seq::empty()),
{}
pub(crate) proof fn same_hooks(before:&Command, source:&Command, after:&Command, log:Seq<Effect>)
    requires before.hooks@ == source.hooks@, armed_after(source,after,log),
    ensures armed_after(before,after,log),
{}
pub(crate) open spec fn no_hook_events(log:Seq<Effect>) -> bool {
    forall|i:int| 0 <= i < log.len() ==> !(#[trigger] log[i] is Hook)
}
pub(crate) proof fn retain_hooks(before:&Command, after:&Command, log:Seq<Effect>,
    prefix:Seq<Effect>, suffix:Seq<Effect>)
    requires armed_after(before,after,log), no_hook_events(prefix), no_hook_events(suffix),
    ensures armed_after(before,after,prefix + log + suffix),
{
    let hook = |event:Effect| event is Hook;
    prefix.lemma_all_neg_filter_empty(hook);
    suffix.lemma_all_neg_filter_empty(hook);
    Seq::filter_distributes_over_add(prefix,log,hook);
    Seq::filter_distributes_over_add(prefix+log,suffix,hook);
    assert(hook_events(prefix+log+suffix) =~= hook_events(log));
}
proof fn arm_next(original:&Command,before:&Command,after:&Command,log:Seq<Effect>,event:Effect,index:usize)
    requires
        armed_after(original,before,log), hook_events(log) == log,
        event is Hook, event->Hook_0 == index, index == log.len(),
        matching_capture(original.fork_fields().1,event), index < original.hooks@.len(),
        original.hooks@[index as int] is Lease ==> (after.hooks@[index as int] matches CommandHook::Lease(hook) && hook.armed()),
        forall|i:int| 0 <= i < original.hooks@.len() && i != index ==> #[trigger] after.hooks@[i] == before.hooks@[i],
    ensures hook_events(log.push(event)) == log.push(event), armed_after(original,after,log.push(event)),
{
    log.lemma_filter_push(event,|e:Effect| e is Hook);
    let hooks = log.push(event);
    assert forall|i:int| 0 <= i < hooks.len() implies {
        let h = #[trigger] hooks[i];
        h is Hook && h->Hook_0 == i && matching_capture(original.fork_fields().1,h)
    } by {
        if i < log.len() { assert(hooks[i] == log[i]); }
    }
}
#[verifier::opaque]
pub(crate) open spec fn callback_effect(capture:Capture, before:native_invocation::Image,
    after:native_invocation::Image, reply:Result<(),i32>) -> bool {
    match capture {
        Capture::Caller(_) => true,
        Capture::Restore(state) => native_invocation::restore_effect(before,after,state,reply),
        Capture::Lease(owners) => before.1 == after.1
            && files::hook_effect(owners,before.0,after.0,false,reply is Ok),
        Capture::Supervisor(_) => false,
    }
}
#[verifier::opaque]
pub(crate) open spec fn restore_history(captures: Seq<Capture>, log:Seq<Effect>, end:native_invocation::Image) -> bool {
    forall|i:int| 0 <= i < log.len() ==>
        ((#[trigger] log[i]) matches Effect::Hook(index,_,_,images,reply) &&
            images.1 == (if i + 1 == log.len() { end } else { log[i+1]->Hook_3.0 }) &&
            matching_capture(captures,log[i]) &&
            callback_effect(captures[index as int],images.0,images.1,reply))
}

// A later caller hook may change other descriptors. On this slot require
// only that its own before/after event retains the binding and flag. A
// restoration can only interfere with a selected standard descriptor.
pub(crate) open spec fn leaves_slot(
    entry:Capture,before:native_invocation::Image,after:native_invocation::Image,slot:u32,
) -> bool {
    match entry {
        Capture::Caller(_) => before.0.contains_key(slot) ==>
            after.0.contains_key(slot) && after.0[slot] == before.0[slot],
        Capture::Restore(state) => slot >= 3 || !state.closed_stdio@[slot as int],
        _ => true,
    }
}
pub(crate) open spec fn preserved_later(
    captures:Seq<Capture>,log:Seq<Effect>,index:int,slot:u32,
) -> bool {
    forall|j:int| index < j < log.len() ==>
        leaves_slot(#[trigger] captures[j],log[j]->Hook_3.0,log[j]->Hook_3.1,slot)
}
proof fn retained_step(entry:Capture,before:native_invocation::Image,after:native_invocation::Image,owner:Lease)
    requires callback_effect(entry,before,after,Ok(())), files::marked(owner,before.0,false),
        leaves_slot(entry,before,after,owner.slot()),
    ensures files::marked(owner,after.0,false),
{
    reveal(callback_effect);
    let fd = owner.slot();
    assert(after.0[fd] == before.0[fd]);
}
proof fn successful_step(captures:Seq<Capture>,log:Seq<Effect>,end:native_invocation::Image,count:usize,k:int)
    requires count <= captures.len(), supervised_command::hook_run(log,count,Ok(())), restore_history(captures,log,end),
        0 <= k < log.len(),
    ensures callback_effect(captures[k],log[k]->Hook_3.0,log[k]->Hook_3.1,Ok(())),
        k > 0 ==> log[k-1]->Hook_3.1 == log[k]->Hook_3.0,
{
    assert(log[k] matches Effect::Hook(i,_,_,_,Ok(())) && i == k) by {
        supervised_command::successful_hooks(log,count);
    }
    let index = log[k]->Hook_0;
    let reply = log[k]->Hook_4;
    assert(index == k);
    if let Ok(unit) = reply { assert(unit == ()); }
    assert(reply == Ok(()));
    reveal(restore_history);
    assert(log[k] is Hook);
    assert(callback_effect(captures[index as int],log[k]->Hook_3.0,log[k]->Hook_3.1,reply));
    assert(k > 0 ==> log[k-1] is Hook);
}
proof fn retained_prefix(
    captures:Seq<Capture>,log:Seq<Effect>,end:native_invocation::Image,count:usize,index:int,j:int,k:int,
)
    requires count <= captures.len(), supervised_command::hook_run(log,count,Ok(())),
        restore_history(captures,log,end),
        0 <= index <= k < log.len(), captures[index] matches Capture::Lease(files) && 0 <= j < files.len(),
        preserved_later(captures,log,index,captures[index]->Lease_0[j].slot()),
    ensures files::marked(captures[index]->Lease_0[j],log[k]->Hook_3.1.0,false),
    decreases k-index,
{
    successful_step(captures,log,end,count,k);
    let owner = captures[index]->Lease_0[j];
    let (before,after) = log[k]->Hook_3;
    if k == index {
        reveal(callback_effect);
        assert(files::marked(captures[k]->Lease_0[j],after.0,false));
    } else {
        retained_prefix(captures,log,end,count,index,j,k-1);
        retained_step(captures[k],before,after,owner);
    }
}
pub(crate) proof fn retained_owner(
    captures:Seq<Capture>,log:Seq<Effect>,end:native_invocation::Image,count:usize,index:int,j:int,
)
    requires count <= captures.len(), supervised_command::hook_run(log,count,Ok(())),
        restore_history(captures,log,end),
        0 <= index < log.len(), captures[index] matches Capture::Lease(owners) && 0 <= j < owners.len(),
        preserved_later(captures,log,index,captures[index]->Lease_0[j].slot()),
    ensures files::marked(captures[index]->Lease_0[j],end.0,false),
{
    reveal(restore_history);
    retained_prefix(captures,log,end,count,index,j,log.len()-1);
    assert(log[log.len()-1]->Hook_3.1 == end);
}
proof fn empty_history(captures:Seq<Capture>, end:native_invocation::Image)
    ensures restore_history(captures,Seq::empty(),end),
{ reveal(restore_history); }
pub(crate) open spec fn no_callers(captures:Seq<Capture>) -> bool {
    forall|i:int| 0 <= i < captures.len() ==> !(#[trigger] captures[i] is Caller)
}
struct NativeHooks<K: CallerHooks> {
    command: Command,
    kernel: K,
    visited: Ghost<Seq<Effect>>,
}

impl<K: CallerHooks> NativeHooks<K> {
    spec fn valid(&self, origin: (Command,K,Option<u32>)) -> bool {
        let (command,first,channel) = origin;
        &&& !(self.kernel.errno_state() is Pending)
        &&& (if self.visited@.len() == 0 { self.kernel.image() } else { self.visited@[0]->Hook_3.0 }) == first.image()
        &&& hook_events(self.visited@) == self.visited@
        &&& restore_history(command.fork_fields().1,self.visited@,self.kernel.image())
        &&& supervised_command::caller_receipt(&command,self.visited@,self.kernel.hook_end())
        &&& supervised_command::same_configuration(command,self.command)
        &&& self.command.saw_nul == command.saw_nul
        &&& self.command.fork_fields() == command.fork_fields() && self.command.line.live() == command.line.live()
        &&& armed_after(&command,&self.command,self.visited@)
        &&& self.kernel.pid() == first.pid()
        &&& no_callers(command.fork_fields().1) ==> self.kernel.directory() == first.directory()
            && self.kernel.environ() == first.environ()
        &&& match channel {
            Some(slot) => self.command.hooks@.len() > 0 && slot >= 3 && ignores_channel(&self.command,slot)
                && self.command.hooks@.last() == command.hooks@.last()
                && self.kernel.table().contains_key(slot) && self.kernel.table()[slot] == first.table()[slot],
            None => direct_captures(&self.command),
        }
    }

    #[verifier::spinoff_prover]
    fn visit(self,index:usize,origin:Ghost<(Command,K,Option<u32>)>) -> (r:(Self,Result<(),i32>))
        requires self.valid(origin@), index == self.visited@.len(),
            index < origin@.0.hooks@.len() - if origin@.2 is Some { 1nat } else { 0nat },
        ensures r.0.valid(origin@), r.0.visited@ == self.visited@.push(r.0.visited@.last()),
            r.0.visited@.last() matches Effect::Hook(observed,_,_,_,reply) && observed == index && reply == r.1,
    {
        let Self { mut command, mut kernel, visited } = self;
        let ghost calls = kernel.trace();
        let ghost cut = kernel.history().len();
        let ghost directory = kernel.directory();
        let ghost environ = kernel.environ();
        kernel.observe_restore_frame();
        let ghost initial = kernel.image();
        let ghost prior_command = command;
        let ghost before = command.hooks@;
        let ghost captures = command.fork_fields().1;
        let ghost observed = visited@;
        let ghost selected = before[index as int].capture();
        let ghost prior = kernel.table();
        let ghost private = origin@.2;
        proof {
            assert(index < command.hooks.len());
            assert(!(selected is Supervisor));
            assert(captures[index as int] == selected);
            if let (Some(private),Capture::Lease(owners)) = (private,selected) {
                assert(!files::captured(owners,private)) by {
                    if files::captured(owners,private) {
                        let i = choose|i:int| 0 <= i < owners.len() && owners[i].slot() == private;
                        assert(owners[i].slot() != private);
                    }
                }
            }
        }
        let ghost prior_controls = native_invocation::controls(&kernel);
        let result = match &mut command.hooks[index] {
            CommandHook::Caller(key) => match kernel.caller_hook(index,*key,Ghost(private)) {
                Ok(()) => Ok(()),
                Err(raw) => Err(raw.unwrap_or(crate::pre_exec::EINVAL)),
            },
            CommandHook::Restore(state) => {
                let (restored,r) = native_invocation::call_restore(kernel,*state);
                kernel = restored;
                kernel.observe_restore_frame();
                proof {
                    if let Some(slot) = private {
                        if r is Err {
                            let stop = choose|stop:u32| (if stop < 3 { state.closed_stdio@[stop as int] }
                                else { stop == 3 && state.sigpipe_ignored })
                                && kernel.image().0 == #[trigger] native_invocation::prefix_closed(prior,*state,stop);
                            assert(stop <= 3);
                        }
                        assert(kernel.table().contains_key(slot) && kernel.table()[slot] == prior[slot]);
                    }
                }
                r
            },
            entry @ CommandHook::Lease(_) => {
                proof { assert((*entry).capture() == selected); }
                kernel.observe_lease_frame();
                let mut flags = response_stage::LinuxFlags::new(kernel);
                let r = enable_lease(entry,&mut flags);
                kernel = flags.0;
                kernel.observe_lease_frame();
                proof {
                    assert(kernel.directory() == directory && kernel.environ() == environ);
                    assert(kernel.trace() == calls);
                    if let Some(slot) = private {
                        assert(kernel.table().contains_key(slot) == prior.contains_key(slot));
                        assert(prior.contains_key(slot) ==> kernel.table()[slot] == prior[slot]);
                    }
                }
                match r {
                    Ok(()) => Ok(()),
                    Err(Error::Os(errno)) => Err(errno),
                    _ => unreachable!(),
                }
            }
            CommandHook::Supervisor(_) => unreachable!(),
        };
        kernel.observe_restore_frame();
        let ghost end = kernel.image();
        assert(callback_effect(selected,initial,end,result)) by { reveal(callback_effect); }
        let ghost source = match selected {
            Capture::Lease(_) => Observation::Lease(response_stage::flags(kernel.history().skip(cut as int))),
            Capture::Restore(_) => Observation::Restore(kernel.errno_state(),K::fcntl_target(),
                prior_controls,native_invocation::controls(&kernel)),
            Capture::Caller(key) => Observation::Caller(key),
            _ => arbitrary(),
        };
        let ghost event = Effect::Hook(index,source,(directory,environ),(initial,end),result);
        assert(matching_capture(captures,event)) by { reveal(matching_capture); }
        // A caller may leave the image unchanged. Only its actual invocation
        // can justify the visited event, including on the failing last slot.
        assert(selected is Caller ==> kernel.trace() == calls.push(event));
        let ghost next = visited@.push(event);
        proof {
            let after = command.hooks@.map_values(|entry:CommandHook| entry.capture());
            assert(captures =~= after);
            arm_next(&origin@.0,&prior_command,&command,observed,event,index);
            reveal(restore_history);
            assert(restore_history(origin@.0.fork_fields().1,next,kernel.image()));
            if let Some(slot) = private {
                assert(command.hooks@.last() == before.last());
                assert(kernel.table().contains_key(slot) && kernel.table()[slot] == prior[slot]);
            }
        }
        (Self { command, kernel, visited: Ghost(next) },result)
    }
}
pub(crate) open spec fn direct_enabled(command:&Command,table:DescriptorTable) -> bool {
    command.lease_hook(0) matches Some(owners) ==> forall|i:int| 0 <= i < owners.len() ==>
        files::marked(#[trigger] owners[i],table,false)
}

// Tool::forward's lease, if present, is the last hook. No intervening user
// callback or supervisor can subsequently rebind or close its descriptors.
proof fn direct_retained(command:&Command,log:Seq<Effect>,end:native_invocation::Image,count:usize)
    requires count == command.hooks@.len(), supervised_command::hook_run(log,count,Ok(())),
        restore_history(command.fork_fields().1,log,end),
    ensures direct_enabled(command,end.0),
{
    supervised_command::successful_hooks(log,count);
    let captures = command.fork_fields().1;
    if let Some(owners) = command.lease_hook(0) {
        assert(captures[count-1] == Capture::Lease(owners));
        assert forall|i:int| 0 <= i < owners.len() implies files::marked(#[trigger] owners[i],end.0,false) by {
            retained_owner(captures,log,end,count,count-1,i);
        }
    }
}
// Both paths invoke the same ordered callback prefix. The supervised
// launch reserves the final callback for the child setup and owns a writer.
#[verifier::spinoff_prover]
pub(crate) fn run_native_hooks<K: CallerHooks, const SUPERVISED:bool>(
    command: Command, kernel: K, private: Ghost<Option<u32>>,
) -> (r: (Result<(),i32>,Command,K,Ghost<Seq<Effect>>))
    requires !(kernel.errno_state() is Pending), (private@ is Some) == SUPERVISED,
        match private@ {
            Some(slot) => command.hooks@.len() > 0 && slot >= 3
                && ignores_channel(&command,slot) && kernel.table().contains_key(slot),
            None => direct_captures(&command),
        },
    ensures supervised_command::same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        r.1.fork_fields() == command.fork_fields(), r.1.line.live() == command.line.live(),
        r.1.hooks@.len() == command.hooks@.len() <= usize::MAX,
        r.2.pid() == kernel.pid(), r.2.image() == (r.2.table(),r.2.exec_context().ready.1),
        no_callers(command.fork_fields().1) ==> r.2.directory() == kernel.directory() && r.2.environ() == kernel.environ(),
        restore_history(command.fork_fields().1,r.3@,r.2.image()),
        r.3@.len() > 0 ==> r.3@.last()->Hook_3.1 == r.2.image(),
        (if r.3@.len() == 0 { r.2.image() } else { r.3@[0]->Hook_3.0 }) == kernel.image(),
        supervised_command::hook_run(r.3@,(command.hooks@.len()-if SUPERVISED { 1nat } else { 0nat }) as usize,r.0),
        armed_after(&command,&r.1,r.3@),
        supervised_command::caller_receipt(&command,r.3@,r.2.hook_end()),
        match private@ {
            Some(slot) => r.1.hooks@.last() == command.hooks@.last()
                && r.2.table().contains_key(slot) && r.2.table()[slot] == kernel.table()[slot],
            None => r.0 is Ok ==> direct_enabled(&command,r.2.table()),
        },
{
    let count = if SUPERVISED { command.hooks.len()-1 } else { command.hooks.len() };
    let origin = Ghost((command,kernel,private@));
    proof {
        empty_history(origin@.0.fork_fields().1,kernel.image());
        reveal(Seq::filter);
    }
    let mut batch = NativeHooks { command, kernel, visited:Ghost(Seq::empty()) };
    let mut index = 0;
    let mut result: Result<(),i32> = Ok(());
    while index < count && result.is_ok()
        invariant batch.valid(origin@), index <= count,
            count == origin@.0.hooks@.len() - if SUPERVISED { 1nat } else { 0nat },
            (origin@.2 is Some) == SUPERVISED,
            batch.visited@.len() == index,
            if result is Ok { hook_prefix(batch.visited@,count) } else { hook_run(batch.visited@,count,result) },
        decreases count-index,
    {
        let ghost before = batch.visited@;
        let (next,reply) = batch.visit(index,origin);
        batch = next;
        proof {
            let after = batch.visited@;
            assert(after.drop_last() =~= before);
            if reply is Ok {
                assert forall|i:int| 0 <= i < after.len() implies
                    (#[trigger] after[i]) matches Effect::Hook(k,_,_,_,Ok(())) && k == i by {
                    if i < index { assert(after[i] == before[i]); }
                    else { assert(after[i] == after.last()); }
                }
            } else {
                assert(hook_run(after,count,reply));
            }
        }
        index += 1;
        result = reply;
    }
    let NativeHooks { command, kernel, visited } = batch;
    kernel.observe_restore_frame();
    proof {
        if visited@.len() > 0 {
            reveal(restore_history);
            assert(visited@[visited@.len()-1]->Hook_3.1 == kernel.image());
        }
        if let Ok(unit) = result {
            assert(unit == ());
            if !SUPERVISED { direct_retained(&origin@.0,visited@,kernel.image(),count); }
        }
    }
    (result,command,kernel,visited)
}
pub(crate) open spec fn lease_denied<K:ForkTimeline>(before:&K,after:&K,slot:u32,error:Error) -> bool {
    error matches Error::Os(errno) && 1 <= errno <= 4095 && after.history() == before.history().push((
        response_stage::copy_call(slot),Reply::Error(errno)))
}
impl<K: ForkTimeline> Duplicate for Guarded<K> {
    type Native = K;
    closed spec fn descriptor_actor(&self) -> Self::Native { self.kernel }
    type File = Lease;
    type Error = Error;

    closed spec fn table(&self) -> DescriptorTable { self.kernel.table() }
    closed spec fn duplicate_scope(&self, after: &Self, file:&Lease, result:Result<Lease,Error>) -> bool {
        &&& result matches Err(error) ==> lease_denied(&self.kernel,&after.kernel,file.slot(),error)
        &&& self.entry == after.entry && self.issued == after.issued && self.start == after.start
        &&& self.kernel.pipe_history() == after.kernel.pipe_history()
        &&& self.kernel.trace() == after.kernel.trace()
        &&& crate::native_commit::retains(&self.kernel,&after.kernel)
    }

    closed spec fn duplicates(&self, lease: Lease, result: Result<Lease,Error>) -> bool {
        match result {
            Ok(file) => response_stage::copied(&self.kernel,lease,Ok(file)),
            Err(Error::Os(errno)) => response_stage::copied(&self.kernel,lease,Err(artifact_exact_write::Error::Os(errno))),
            _ => false,
        }
    }

    fn above_stdio(&mut self, lease: &Lease) -> Result<Lease,Error> {
        proof { self.kernel.observe_duplicate_frame(); self.kernel.descriptor_cut(); }
        let result = response_stage::above_stdio(&mut self.kernel,lease);
        proof { self.kernel.observe_duplicate_frame(); self.kernel.descriptor_cut(); }
        match result {
            Ok(file) => Ok(file),
            Err(artifact_exact_write::Error::Os(errno)) => Err(Error::Os(errno)),
            Err(_) => unreachable!(),
        }
    }
}
pub(crate) type ProgramDiagnostic = (Seq<u8>,Seq<u8>,Error);
pub(crate) open spec fn launch_message(
    name:Option<&[u8]>, program:Seq<u8>, report:Report<Error>,
) -> Option<ProgramDiagnostic> {
    match (name,report.outcome) {
        (Some(name),launch::CommandResult::LaunchFailed(error)) => Some((name@,program,error)),
        _ => None,
    }
}
pub(crate) trait StderrActor: ForkTimeline + command_drop::Runtime
    + diag::Actor<Context=(DescriptorTable,PipeHistory<Error>,Seq<launch_channel::Event>)> {
    proof fn stderr_parent_context(&self)
        ensures self.stderr_context() == (self.table(),self.pipe_history(),self.trace()),
            self.table() == descriptors(current_slots(self));
}
pub(crate) open spec fn stderr_frame<K:ForkTimeline>(before:&K, after:&K) -> bool {
    &&& after.table() == before.table()
    &&& after.pipe_history() == before.pipe_history()
    &&& after.trace() == before.trace()
    &&& crate::native_commit::unchanged_history(before,after)
}
pub(crate) trait LaunchWriter<K:ForkTimeline> {
    spec fn enabled(&self) -> bool;
    spec fn observed(before:&K, after:&K, operands:ProgramDiagnostic, reply:WriteResult) -> bool;

    fn write(&mut self, actor:&mut K, name:&[u8], program:&[u8], error:&Error) -> (reply:WriteResult)
        requires old(self).enabled(),
        ensures stderr_frame(old(actor),final(actor)),
            Self::observed(old(actor),final(actor),(name@,program@,*error),reply);
}
struct Silent;
impl<K:ForkTimeline> LaunchWriter<K> for Silent {
    closed spec fn enabled(&self) -> bool { false }
    closed spec fn observed(before:&K, after:&K, operands:ProgramDiagnostic, reply:WriteResult) -> bool { false }

    fn write(&mut self, actor:&mut K, name:&[u8], program:&[u8], error:&Error) -> WriteResult {
        unreachable!()
    }
}
pub(crate) struct StderrWriter;
impl<K:StderrActor> LaunchWriter<K> for StderrWriter {
    open spec fn enabled(&self) -> bool { true }
    open spec fn observed(before:&K, after:&K, operands:ProgramDiagnostic, reply:WriteResult) -> bool {
        diag::actor_message(before,after,public_exec::text::<K::Stderr,_>(operands.0,operands.1,operands.2),reply)
    }

    fn write(&mut self, actor:&mut K, name:&[u8], program:&[u8], error:&Error) -> WriteResult {
        proof { actor.stderr_parent_context(); }
        let stderr = actor.stderr_mut();
        let result = stderr.write_line(Line::Exec(name,program,error));
        proof { actor.stderr_parent_context(); }
        result
    }
}
pub(crate) struct ParentRelease<S,K> {
    pub(crate) command: Command,
    pub(crate) stage: Stage<Mask,Error>,
    pub(crate) restored: S,
    pub(crate) supervised: K,
    pub(crate) retiring: K,
    pub(crate) diagnostic: Option<(ProgramDiagnostic,WriteResult)>,
    pub(crate) callbacks: (Seq<command_drop::Receipt>,DescriptorTable),
}
impl<S,K: ForkTimeline> ParentRelease<S,K> {
    pub(crate) open spec fn channel_report(&self, before:&K, report:Report<Error>) -> bool {
        &&& launch::channel_result(before,&self.supervised,self.stage)
        &&& !low::same_launches(before,&self.supervised) ==> {
            let last = self.supervised.pipe_history().launches.last();
            match last {
                Ok(child) => self.stage matches Stage::Spawned(admission,_,_)
                    && (admission.handle,admission.pid) == child.key(),
                Err((error,_)) => error is Os && self.stage == Stage::Failed(error)
                    && report.outcome == launch::CommandResult::LaunchFailed(error)
                    && report.result() == Ok(crate::child::Outcome::LaunchFailed(error)),
            }
        }
    }

    pub(crate) open spec fn lease_failure(&self,before:&K,command:&Command,lease:Option<Lease>,report:Report<Error>) -> bool {
        self.stage matches Stage::LeaseFailed(group,error) ==> {
            &&& lease matches Some(file) && exists|cut:K| #[trigger] native_group::selected(before,&cut,group)
                && lease_denied(&cut,&self.supervised,file.slot(),error)
            &&& self.command.image() == command.image() && self.command.captures() == command.captures()
            &&& self.supervised.table() == before.table()
            &&& report.result() == Ok(crate::child::Outcome::LaunchFailed(error))
        }
    }

    pub(crate) closed spec fn inherited(&self) -> Option<((int,i32),DescriptorTable)> {
        inherited_from(&self.retiring)
    }

    pub(crate) open spec fn diagnosed<D:LaunchWriter<K>>(&self, want:Option<ProgramDiagnostic>) -> bool {
        match (want,self.diagnostic) {
            (Some(operands),Some((observed,reply))) => operands == observed
                && stderr_frame(&self.supervised,&self.retiring)
                && D::observed(&self.supervised,&self.retiring,operands,reply),
            (None,None) => self.supervised == self.retiring,
            _ => false,
        }
    }
}
impl<S:SignalIo<Mask=Mask,Child=Action,Error=Error>,K:ForkTimeline> ParentRelease<S,K> {
    // One return law for a public command and its producer adapters.
    pub(crate) open spec fn returned(&self,before:&K,original:&Command,lease:Option<Lease>,
        prior:&S,report:Report<Error>,after:&K) -> bool
        where K:command_drop::Runtime,
    {
        &&& self.session(before,original,lease is Some,prior,report)
        &&& self.lease_failure(before,original,lease,report)
        &&& self.command.identity@ == original.identity@
        &&& self.command.stdio() == original.stdio()
        &&& launch::placement(before.table(),self.retiring.table(),original,&self.command,lease,self.stage)
        &&& self.stage matches Stage::Spawned(admission,_,_) ==> launched(before,original,lease,self,admission)
        &&& command_drop::respected::<K>(self.callbacks.0)
        &&& command_drop::complete(self.command.hooks@,self.callbacks.0,self.retiring.table(),self.callbacks.1)
        &&& after.table() == retire_configured_stdio(self.callbacks.1,&self.command)
        &&& native_commit::retains(before,&self.retiring) && native_commit::retains(&self.retiring,after)
        &&& lease matches Some(file) ==> {
            &&& K::borrowed(file.slot()) && command_drop::apart(original,file.slot()) ==>
                command_drop::binding(before.table(),file.slot()) == command_drop::binding(after.table(),file.slot())
            &&& !(self.stage is Initial || self.stage is LeaseFailed) ==> {
                let slot=self.command.captures().last()[0].slot();
                let i=original.hooks@.len() as int;
                &&& slot <= i32::MAX && !current_slots(after).contains_key(slot)
                &&& command_drop::before_copy(self.callbacks.0,i,slot,Some(file.description()))
                &&& command_drop::closed_copy(after,self.retiring.history().len(),
                    retired_stdio(original).len(),slot,self.callbacks.0[i])
            }
        }
    }

    // Direct, staged and scratch producers all use this same launch law.
    pub(crate) open spec fn session(&self, before:&K, original:&Command, leased:bool, prior:&S, report:Report<Error>) -> bool {
        let steps = launch::signal_steps(report.restoration);
        let watched = delivery::watched_mask();
        &&& launch::reported(self.stage,watched,Error::ImplicitPipes,report)
        &&& launch::registrations(original,&self.command,leased,self.stage)
        &&& self.stage is Failed || self.stage is Spawned ==> {
            &&& self.command.hooks@.last() matches CommandHook::Supervisor(setup)
                && launch::captured(setup,self.supervised.caller(),&self.restored)
            &&& before_supervisor(self.command.fork_fields()) == files::supplied_image(original,&self.command,leased)
        }
        &&& launch::stream_report(before,&self.supervised,original.stdio(),original.rejects_input(),self.stage)
        &&& self.stage matches Stage::Failed(error) ==> low::same_launches(before,&self.supervised) ==> {
            &&& low::early(before.history().len(),&self.supervised,error,original.rejects_input() && self.command.saw_nul)
            &&& error == match low::decision(self.supervised.history(),self.supervised.checks_ub()).2 {
                Reply::Error(errno) => Error::Os(errno),
                _ => Error::EmbeddedNul,
            }
            &&& report.result() == Ok(crate::child::Outcome::LaunchFailed(error))
        }
        &&& self.channel_report(before,report)
        &&& launch_channel::child_report(before,self,report)
        &&& self.stage is Spawned ==> low::born(before,&self.supervised)
        &&& self.stage matches Stage::Spawned(admission,_,_) ==> admitted(self,original,admission)
        &&& low::born(before,&self.supervised) ==> {
            let hooks = self.command.hooks@;
            let captures = low::last_origin(&self.supervised)->Some_0.1.1;
            &&& launch_channel::distinct::<K::Task>(low::last_origin(&self.supervised)->Some_0.0)
            &&& original_image(&self.supervised,files::supplied_image(original,&self.command,leased))
            &&& supervised_command::environment(&original.env,low::last_origin(&self.supervised)->Some_0.4)
            &&& hooks.len() > 0 && captures.len() > 0
            &&& hooks.last() matches CommandHook::Supervisor(setup)
                && captures.last() == Capture::Supervisor(setup)
                && launch::captured(setup,self.supervised.caller(),&self.restored)
        }
        &&& launch::rejection_mask(before,&self.supervised,self.stage,&self.restored)
        &&& signals::extended(prior,&self.restored,steps)
        &&& signals::entry_mask(&self.restored,steps) == prior.child_observation().0
        &&& launch::signal_reported(self.stage,&self.restored,report,watched)
        &&& launch::signal_history(prior,&self.restored,self.stage)
        &&& signals::returned_child(prior,&self.restored,report.restoration)
        &&& self.stage is Spawned ==> forked_mask(&self.retiring)
            == signals::ready_mask(&self.restored,(self.restored.observations().len()-2) as int)
        &&& launch::group_report(before,&self.retiring,self.stage,self.command.invocation().1)
    }
}
pub(crate) fn run_command<K,S,P,D,const MUSL:bool>(
    pipes: K, command: Command, lease: Option<&Lease>,
    signals: &mut native_signals::LinuxSignalIo<S,MUSL>, process: &mut P, target:crate::native_fcntl::Target,
    diagnostic: D, diagnostic_name: Option<&[u8]>,
) -> (r: (Report<Error>,Ghost<ParentRelease<Restored<S,MUSL>,K>>,K))
    where K: ForkTimeline<Child=S> + command_drop::Runtime,
        S: native_child::Kernel,
        P: ProcessId<Task=K::Task>, D:LaunchWriter<K>,
    requires diagnostic_name is Some ==> diagnostic.enabled(),
        crate::native_task::matches_target::<K>(target,MUSL),
        old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        files::captured_bindings(command.captures(),pipes.table()),
    ensures r.1@.returned(&pipes,&command,borrowed(lease),old(signals),r.0,&r.2),
        *final(signals) == r.1@.restored, !(final(signals).phase() is Supervising),
        final(process).queries() == old(process).queries().push(delivery::getpid_opcode(target.abi())),
        r.1@.diagnosed::<D>(launch_message(diagnostic_name,r.1@.command.line.program(),r.0)),
{
    proof { delivery::watched_mask_members(); native_signals::watches_child::<S,MUSL>(); }
    let mut parent = LinuxLaunch::<K,MUSL> {
        pipes: Guarded { kernel: pipes, start: Ghost(0), entry:Ghost(signals.child_observation().0), issued:Tracked(None) },
        saved: None,
        stage: Ghost(Stage::Initial),
    };
    let ghost supplied = command;
    let (report,command) = delivery::run_command(&mut parent,command,lease,signals,process,target);
    assert(low::born(&pipes,&parent.pipes.kernel) ==> original_image(&parent.pipes.kernel,files::supplied_image(&supplied,&command,lease is Some)));
    let ghost restored = *signals;
    let ghost stage = parent.stage@;
    let ghost owned = command;
    let actor = parent.pipes.kernel;
    let ghost supervised = actor;
    proof {
        assert(launch::reported(stage,delivery::watched_mask(),Error::ImplicitPipes,report));
        assert(launch::signal_reported(stage,&restored,report,delivery::watched_mask()));
        assert(!(restored.phase() is Supervising)) by { reveal(launch::signal_reported); }
    }
    let write = move |actor:K, command:&Command, name:&[u8], error:&Error| -> (r:(K,WriteResult))
        requires diagnostic.enabled(),
        ensures stderr_frame(&actor,&r.0),
            D::observed(&actor,&r.0,(name@,command.line.program(),*error),r.1),
    {
        let mut actor = actor;
        let mut diagnostic = diagnostic;
        let result = diagnostic.write(&mut actor,name,command.program_word(),error);
        (actor,result)
    };
    let retire = command_drop::release::<K>;
    let mut retiring = Ghost(actor);
    let (written,(after,callbacks)) = crate::producer::retire_command(
        actor,command,diagnostic_name,&report,write,retire,&mut retiring,
    );
    proof {
        reveal(low::routed);
        crate::native_commit::retain(&pipes,&supervised,&retiring@);
    }
    let receipt = Ghost(ParentRelease { command:owned, stage, restored, supervised, retiring:retiring@,
        diagnostic:match written {
            Some(reply) => Some((launch_message(diagnostic_name,owned.line.program(),report).unwrap(),reply)),
            None => None,
        }, callbacks:callbacks@ });
    proof {
        launch_channel::reported_child(&pipes,&receipt@,report);
        after.descriptor_cut();
        same_stream_owners(&supplied,&owned);
        if let Some(file) = lease {
            if !(stage is Initial || stage is LeaseFailed) {
                let copy=owned.captures().last()[0];
                command_drop::prior_drops(&supplied,pipes.table(),owned.hooks@,callbacks@.0,
                    retiring@.table(),callbacks@.1,copy.slot(),supplied.hooks@.len() as int);
            }
            if K::borrowed(file.slot()) && command_drop::apart(&supplied,file.slot()) {
                command_drop::original_survives(pipes.table(),&supplied,&owned,*file,stage,
                    retiring@.table(),callbacks@.0,callbacks@.1,after.table());
            }
        }
    }
    (report,receipt,after)
}
type Restored<S,const MUSL:bool> = native_signals::LinuxSignalIo<S,MUSL>;
pub(crate) fn run_public<K,S,P,const MUSL:bool>(
    pipes:K,command:Command,lease:Option<&Lease>,
    signals:&mut Restored<S,MUSL>,process:&mut P,target:crate::native_fcntl::Target,
) -> (r:(Report<Error>,Ghost<ParentRelease<Restored<S,MUSL>,K>>,K))
    where K:ForkTimeline<Child=S>+command_drop::Runtime, S:native_child::Kernel, P:ProcessId<Task=K::Task>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        files::captured_bindings(command.captures(),pipes.table()), crate::native_task::matches_target::<K>(target,MUSL),
    ensures r.1@.returned(&pipes,&command,borrowed(lease),old(signals),r.0,&r.2),
        *final(signals) == r.1@.restored,
        r.0.outcome matches launch::CommandResult::Exited(status) ==> crate::owned_wait_status(r.1@.stage,status),
        r.1@.diagnostic is None, r.1@.supervised == r.1@.retiring,
        crate::native_commit::retains(&pipes,&r.2),
{
    let ghost before = pipes;
    let result = run_command(pipes,command,lease,signals,process,target,Silent,None);
    proof { crate::native_commit::retain(&before,&result.1@.retiring,&result.2); }
    result
}
type StagedRun<K,V,C,S> = (Report<Error>,ParentRelease<S,K>,
    public_publication::EnteredStage<K,V,C>,public_publication::CompletedStage<K,V,C>);
spec fn publication_entry<K,V,C,S>(
    before:&K, prior:&S, built:(Reserved<V,TempDir>,Command), editor:C, target:crate::native_fcntl::Target,
    stage:&public_publication::EnteredStage<K,V,C>, report:Report<Error>, release:ParentRelease<S,K>,
) -> bool
    where K:ForkTimeline+command_drop::Runtime+crate::native_publication_io::NativeIo, V:crate::publication::PublicationPath,
        C:crate::native_publication_io::Editor<Io=K>, S:SignalIo<Mask=Mask,Child=Action,Error=Error>,
{
    use crate::native_publication_io::Native;
    let (reserved,edit,native) = *stage;
    &&& reserved == built.0 && edit == editor
    &&& native.events().len() == 0 && native.active() && native.libc_target() == target
    &&& native.scope() == Native::<K,V,C>::start_scope(&native.actor(),target)
    &&& native.actor().table() == crate::native_directory::descriptors(crate::native_commit::current_slots(&native.actor()))
    &&& release.returned(before,&built.1,None,prior,report,&native.actor())
    &&& release.diagnosed::<Silent>(None)
    &&& !(release.stage is LeaseFailed)
}
spec fn completed_release<K,V,C,S>(before:&K,prior:&S,signals:&S,built:(Reserved<V,TempDir>,Command), editor:C,
    target:crate::native_fcntl::Target, result:public_publication::RunResult<crate::native_artifact::Error,Error>,
    after:&K, receipt:StagedRun<K,V,C,S>,) -> bool
    where K:ForkTimeline+command_drop::Runtime+crate::native_publication_io::NativeIo+crate::native_named_entry::CurrentRoot,
        V:crate::publication::PublicationPath, C:public_publication::DiscardEditor<Io=K>,
        S:SignalIo<Mask=Mask,Child=Action,Error=Error>,
{
    let (report,release,entry,finished) = receipt;
    &&& publication_entry(before,prior,built,editor,target,&entry,report,release) && *signals == release.restored
    &&& public_publication::staged_completion(report,&entry,result,after,finished)
    &&& public_publication::edited(after,finished.0.events(),editor,public_publication::reported_edit(result))
    &&& crate::native_commit::retains(&release.retiring,after)
}
fn release_to_publication<K,S,P,V,C,const MUSL:bool>(
    actor:K, built:(Reserved<V,TempDir>,Command), editor:C,
    signals:&mut Restored<S,MUSL>, process:&mut P,
    target:crate::native_fcntl::Target,
) -> (r:(Report<Error>,public_publication::EnteredStage<K,V,C>,Ghost<ParentRelease<Restored<S,MUSL>,K>>))
    where K:ForkTimeline<Child=S>+command_drop::Runtime+crate::native_publication_io::NativeIo,
        S:native_child::Kernel, P:ProcessId<Task=K::Task>,
        V:crate::publication::PublicationPath, C:crate::native_publication_io::Editor<Io=K>,
    requires target.abi() == crate::installed_open::abi(), old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        files::captured_bindings(built.1.captures(),actor.table()),
        crate::native_task::matches_target::<K>(target,MUSL),
    ensures publication_entry(&actor,old(signals),built,editor,target,&r.1,r.0,r.2@), *final(signals) == r.2@.restored,
        crate::native_commit::retains(&actor,&r.1.2.actor()),
{
    use crate::native_publication_io::Native;
    let (reserved,command) = built;
    let ghost before = actor;
    let (report,receipt,actor) = run_command(actor,command,None,signals,process,target,Silent,None);
    proof {
        actor.descriptor_cut();
        crate::native_commit::retain(&before,&receipt@.retiring,&actor);
    }
    (report,(reserved,editor,Native::new(actor,target)),receipt)
}
fn run_built_stage<K,S,P,V,C,const MUSL:bool>(
    actor:K, built:(Reserved<V,TempDir>,Command), editor:C,
    signals:&mut Restored<S,MUSL>, process:&mut P, target:crate::native_fcntl::Target,
) -> (r:(public_publication::RunResult<crate::native_artifact::Error,Error>,K,
    Ghost<StagedRun<K,V,C,Restored<S,MUSL>>>))
    where K:ForkTimeline<Child=S>+command_drop::Runtime+crate::native_publication_io::NativeIo
        +public_publication::CleanupView,
        S:native_child::Kernel, P:ProcessId<Task=K::Task>,
        V:crate::publication::PublicationPath, C:public_publication::DiscardEditor<Io=K>,
    requires target.abi() == crate::installed_open::abi(), old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        files::captured_bindings(built.1.captures(),actor.table()), crate::native_task::matches_target::<K>(target,MUSL),
        !built.0._directory.disable_cleanup, !built.0._directory.path@.contains(0u8),
    ensures completed_release(&actor,old(signals),final(signals),built,editor,target,r.0,&r.1,r.2@),
        crate::native_commit::retains(&actor,&r.1),
{
    let ghost before = actor;
    let (report,stage,receipt) = release_to_publication(actor,built,editor,signals,process,target);
    let ghost entry = stage;
    let (result,after,finished) = public_publication::finish_observed_stage(report,stage);
    proof {
        crate::native_commit::retain(&before,&entry.2.actor(),&after);
        crate::native_commit::retain(&receipt@.retiring,&entry.2.actor(),&after);
    }
    (result,after,Ghost((report,receipt@,entry,finished@)))
}
spec fn discarded_both<K:crate::native_publication_io::NativeIo,C:public_publication::DiscardEditor<Io=K>>(
    editor:C, before:&K, after:&K,
) -> bool {
    exists|mid:K| editor.discarded(before,&mid) && crate::native_commit::retains(before,&mid)
        && #[trigger] public_publication::unused_builder_dropped(&mid,after)
}
fn publish_output<K,D,F,S,P,B,C,const MUSL:bool>(
    actor:K, cwd:crate::public_files::Cwd<D>, stat:F,
    input:&[u8], build:B, editor:C, signals:&mut Restored<S,MUSL>, process:&mut P,
    target:crate::native_fcntl::Target,
) -> (r:(public_publication::RunResult<crate::native_artifact::Error,Error>,K,
    Ghost<(K,public_publication::Built<K,B,Error>,Option<StagedRun<K,Vec<u8>,C,Restored<S,MUSL>>>)>,crate::public_files::Cwd<D>,F))
    where K:ForkTimeline<Child=S>+command_drop::Runtime+crate::native_publication_io::NativeIo
        +public_publication::CleanupView+public_publication::BuilderWorld<MkdirScope=crate::scratch_lease::CoordinateScope>,
        D:crate::public_files::CwdKernel, F:crate::native_direct_output::PathIo,
        S:native_child::Kernel, P:ProcessId<Task=K::Task>, C:public_publication::DiscardEditor<Io=K>,
        B:FnOnce(&Vec<u8>)->Result<Command,crate::native_artifact::Error>,
    requires target.abi() == crate::installed_open::abi(), cwd.unused(), cwd.observations().len() == 0, stat.history().len() == 0,
        actor.mkdirs().len() == 0, target == D::libc(), target == actor.native_target(),
        old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()), crate::native_task::matches_target::<K>(target,MUSL),
        public_publication::builder_domain::<D,F,K,B>(input@,target,build),
    ensures ({
        let (prepared_at,prepared,ran) = r.2@;
        &&& public_publication::edited(&r.1,match ran {
            Some(receipt) => receipt.3.0.events(), None => Seq::empty(),
        },editor,public_publication::reported_edit(r.0))
        &&& public_publication::preparation_returned(input@,target,&r.3,&r.4,build,&actor,&prepared_at,prepared)
        &&& crate::native_commit::retains(&actor,&prepared_at)
        &&& crate::native_commit::retains(&actor,&r.1)
        &&& crate::native_commit::retains(&prepared_at,&r.1)
        &&& match prepared {
            Ok(built) => ran matches Some(receipt) && completed_release(&prepared_at,old(signals),final(signals),built,editor,target,r.0,&r.1,receipt),
            Err((report,rejected)) => ran is None && r.0 == report && *final(signals) == *old(signals)
                && match rejected {
                    public_publication::Rejected::Reservation(_) => discarded_both(editor,&prepared_at,&r.1),
                    public_publication::Rejected::Builder(_) => editor.discarded(&prepared_at,&r.1),
                },
        }
    }),
{
    let ghost prior = actor;
    let (actor,prepared,cwd,stat) = public_publication::reserve_and_build(cwd,stat,actor,target,input,build);
    let ghost before_run = actor;
    let ghost result = prepared;
    let answer = match prepared {
        Ok(built) => {
            proof { actor.descriptor_cut(); }
            let (report,after,receipt) = run_built_stage(actor,built,editor,signals,process,target);
            assert(crate::native_commit::retains(&before_run,&after));
            assert(completed_release(&before_run,old(signals),signals,built,editor,target,report,&after,receipt@));
            (report,after,Ghost((before_run,result,Some(receipt@))))
        },
        Err((report,rejected)) => {
            let mut after = editor.drop_unused(actor);
            if let public_publication::Rejected::Reservation(unused) = rejected {
                let ghost after_editor = after;
                after.drop_unused_builder(unused);
                proof { crate::native_commit::retain(&before_run,&after_editor,&after); }
                assert(discarded_both(editor,&before_run,&after));
            }
            assert(crate::native_commit::retains(&before_run,&after));
            (report,after,Ghost((before_run,result,None)))
        },
    };
    proof { crate::native_commit::retain(&prior,&before_run,&answer.1); }
    (answer.0,answer.1,answer.2,cwd,stat)
}

}
