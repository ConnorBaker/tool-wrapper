//! Carry the supplied command through the actual Linux parent launch adapter.

use super::*;
use crate::group::Group;
use crate::inheritance::{self as files, DescriptorFlags};
use crate::launch::{self, Parent, Report, Stage, State};
use crate::native_child;
use crate::native_delivery::{self as delivery, ProcessId};
#[cfg(pinned_response)]
use crate::native_invocation::{self, Linux as Invocation};
use crate::native_task::Current;
use crate::native_wait::Error;
#[cfg(pinned_response)]
use crate::path_coordinates::WorkingDirectory;
#[cfg(pinned_response)]
use crate::publication::Publication;
use crate::reap;
use crate::signals::{self, SignalIo, SignalState};
use crate::staged::Duplicate;
use crate::supervision::DirectChild;
use crate::wake::{self, Schedule, Scheduled, Timeline};
#[cfg(pinned_response)]
use crate::{
    artifact_exact_write, command_drop, launch_channel, native_reservation::TempDir,
    public_publication, reservation::Reserved, response_stage, supervised_command,
};
#[cfg(pinned_response)]
use crate::{diagnostic_exit::WriteResult, native_diagnostic as diag, public_exec};
use crate::{fork_mask, native_group, native_signals};
#[cfg(pinned_response)]
use supervised_command::{Child, Effect, HookBatch};

verus! {

// The parent observes a common elapsed clock but admits a fresh child epoch
// only when spawn returns a handle. A failed launch can add a notification.
#[cfg(pinned_response)]
pub(crate) open spec fn pending_after_spawn(before:Schedule,after:Schedule,admitted:bool) -> bool {
    &&& before.now <= after.now
    &&& before.pending ==> after.pending
    &&& if admitted { after.notify_at() <= after.now ==> after.pending }
        else { wake::advances(before,after) }
}

#[cfg(pinned_response)]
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
#[cfg(pinned_response)]
pub(crate) trait ForkTimeline: Linux<Error=Error> + native_group::Observed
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

#[cfg(pinned_response)]
pub(crate) open spec fn same_thread<N:native_child::Kernel>(prior:&N, after:&N) -> bool {
    &&& forall|sig:i32| #[trigger] after.disposition(sig) == prior.disposition(sig)
    &&& prior.first_unmask() == after.first_unmask()
    &&& prior.chronology() == after.chronology()
}

#[cfg(pinned_response)]
spec fn last_fork<K: ForkTimeline>(kernel:&K) -> Option<Process> {
    let launches = kernel.pipe_history().launches;
    if launches.len() > 0 && launches.last().1 is Ok {
        Some(launches.last().1->Ok_0)
    } else { None }
}

#[cfg(pinned_response)]
pub(crate) closed spec fn forked_mask<K: ForkTimeline>(kernel:&K) -> Option<ISet<i32>> {
    match last_fork(kernel) {
        Some(child) => Some(child.fork_mask().entry.members()),
        _ => None,
    }
}

#[cfg(pinned_response)]
spec fn inherited_from<K: ForkTimeline>(kernel:&K) -> Option<((int,i32),DescriptorTable)> {
    match last_fork(kernel) {
        Some(child) => Some((child.fork_origin().0,child.fork_table())),
        None => None,
    }
}

#[cfg(pinned_response)]
pub(crate) open spec fn before_supervisor(fields:ForkFields) -> LaunchImage {
    (fields.1.drop_last(),fields.2,fields.3)
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
pub(crate) closed spec fn original_image<K:ForkTimeline>(actor:&K,expected:LaunchImage) -> bool {
    forked_image(actor) matches Some((image,_)) && image == expected
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
pub(crate) open spec fn borrowed(lease:Option<&Lease>) -> Option<Lease> {
    match lease { Some(file) => Some(*file), None => None }
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
struct LinuxLaunch<K: ForkTimeline, const MUSL:bool> {
    pipes: Guarded<K>,
    saved: Option<ChildSetup<Mask,Action>>,
    stage: Ghost<Stage<Mask,Error>>,
}

#[cfg(pinned_response)]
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
        let saved = &mut self.saved;
        include!(concat!(env!("NATIVE_DELIVERY"), "/protect-guard.rs"));
    }

    fn select_group(&mut self) -> Group {
        let choice = native_group::choose_observed(&mut self.pipes.kernel);
        proof { old(self).pipes.kernel.descriptor_cut(); self.pipes.kernel.descriptor_cut(); }
        choice
    }

    fn configure(&mut self, command: &mut Command, group: Group) {
        native_group::configure(command,group);
        self.stage = Ghost(Stage::Configured(group));
    }

    closed spec fn lease_denied(before:&K,after:&K,slot:u32,error:Error) -> bool {
        lease_denied(before,after,slot,error)
    }

    fn attach_lease(&mut self, command: &mut Command, file: &Lease) -> Result<(),Error> {
        let result = include!(concat!(env!("NATIVE_PARENT"), "/attach.rs"));
        proof {
            if let Err(error) = result {
                self.stage = Ghost(Stage::LeaseFailed(self.stage@->Configured_0,error));
            }
        }
        result
    }

    fn install(&mut self, command: &mut Command, setup: ChildSetup<Mask,Action>) {
        include!(concat!(env!("NATIVE_PARENT"), "/install.rs"));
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
        let ghost group = self.stage@->Armed_0;
        let prior = signals.lend();
        let ghost before = old(signals).signal_schedule()->Some_0;
        let reply = launch_adapter(&mut self.pipes,command,watched,Ghost(prior.blocked()));
        let mut observed = Tracked(None);
        proof { vstd::modes::tracked_swap(self.pipes.attempt.issued.borrow_mut(),observed.borrow_mut()); }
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
                let process = child.receipt();
                process.observed_fork();
                proof { child.output_peers(self.pipes.kernel.table()); }
                let owned = native_child::admit(child,native,Ghost(group));
                proof { assert(pending_after_spawn(before,owned.schedule(),true)); }
                self.stage = Ghost(Stage::Spawned(owned.state().admission,*watched,None));
                Ok(owned)
            }
        }
    }

    fn pipe_error() -> Error { native_child::pipe_error_for::<K::Child>() }

    fn release_child(
        &mut self, child: Self::Child, signals: &mut Self::Signals,
    ) -> Option<UnrestoredStop<Error>> {
        let ghost state = child.state();
        let ghost blocked = child.calling_mask();
        let (handle,native) = child.into_handle();
        let ghost chronology = native.chronology();
        let ghost schedule = native.schedule();
        proof { handle.output_peers(self.pipes.kernel.table()); }
        let stop = native_child::stop_error(release_child(&mut self.pipes.kernel,handle));
        signals.resume(native);
        self.stage = Ghost(Stage::Spawned(state.admission,self.stage@->Spawned_1,
            Some(launch::Finished { completed: reap::completed::<Self::Child>(state.phase)->Some_0,
                stop, chronology, schedule, blocked })));
        stop
    }

    fn release(&mut self, _signals: &Self::Signals) {
        let saved = &mut self.saved;
        include!(concat!(env!("NATIVE_DELIVERY"), "/release-guard.rs"));
    }
}

#[cfg(pinned_response)]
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
    let r = include!(concat!(env!("NATIVE_PARENT"), "/enable.rs"));
    proof { flags.errors_are_os(); }
    r
}

#[cfg(pinned_response)]
pub(crate) type LeaseFrame = (Seq<Effect>,usize,usize,Seq<Move>,usize,bool);

#[cfg(pinned_response)]
pub(crate) trait CallerHooks: Child + Invocation<Auxiliary=supervised_command::SignalFrame> + response_stage::SetFd<Lease, FlagFrame=LeaseFrame> {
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

#[cfg(pinned_response)]
spec fn prefix_captures(command: &Command, count:int, admissible: spec_fn(Arc<Lease>) -> bool) -> bool {
    forall|i:int| 0 <= i < count ==>
        match #[trigger] command.hooks@[i].capture() {
            Capture::Caller(_) | Capture::Restore(_) => true,
            Capture::Lease(owners) => forall|j:int| 0 <= j < owners.len() ==> admissible(#[trigger] owners[j]),
            Capture::Supervisor(_) => false,
        }
}

#[cfg(pinned_response)]
pub(crate) closed spec fn ignores_channel(command: &Command, private: u32) -> bool {
    prefix_captures(command, command.hooks@.len() - 1, |owner:Arc<Lease>| owner.slot() != private)
}

#[cfg(pinned_response)]
pub(crate) closed spec fn owns_prefix(command: &Command, table: DescriptorTable) -> bool {
    prefix_captures(command, command.hooks@.len() - 1, |owner:Arc<Lease>| table.contains_key(owner.slot())
        && table[owner.slot()].description == owner.description())
}

#[cfg(pinned_response)]
pub(crate) closed spec fn direct_captures(command: &Command) -> bool {
    prefix_captures(command,command.hooks@.len() as int, |owner:Arc<Lease>| true)
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
spec fn visited(log:Seq<Effect>, index:int) -> bool {
    exists|i:int| 0 <= i < log.len()
        && ((#[trigger] log[i]) matches Effect::Hook(selected,_,_,_,_) && selected == index)
}

#[cfg(pinned_response)]
pub(crate) enum Observation {
    Caller(int),
    Restore(native_invocation::Errno),
    Lease(files::Calls<Error>),
}

// On either launch path a failed lease retains the actual call prefix.
// The first rejected owner fixes the errno even when no bit changed.
#[cfg(pinned_response)]
#[verifier::opaque]
pub(crate) open spec fn matching_capture(captures:Seq<Capture>, event:Effect) -> bool {
    event matches Effect::Hook(index,source,_,images,reply) ==>
        index < captures.len() && match (captures[index as int],source) {
            (Capture::Caller(key), Observation::Caller(actual)) => key == actual,
            (Capture::Restore(_), Observation::Restore(errno)) =>
                reply matches Err(e) ==> errno == native_invocation::Errno::Read(e),
            (Capture::Lease(owners), Observation::Lease(calls)) =>
                files::flag_pass(owners,images.0.0,images.1.0,calls,false,
                    match reply { Ok(_) => Ok(()), Err(e) => Err(Error::Os(e)) }),
            _ => false,
        }
}

#[cfg(pinned_response)]
pub(crate) closed spec fn armed_after(before: &Command, after: &Command, log:Seq<Effect>) -> bool {
    &&& forall|i:int| 0 <= i < log.len() ==> matching_capture(before.fork_fields().1,#[trigger] log[i])
    &&& forall|i:int| 0 <= i < before.hooks@.len() ==> {
        let entry = #[trigger] after.hooks@[i];
        if visited(log,i) {
            before.hooks@[i] is Lease ==> (entry is Lease && entry->Lease_0.armed())
        } else { entry == before.hooks@[i] }
    }
}

#[cfg(pinned_response)]
pub(crate) proof fn no_hooks(before:&Command, after:&Command)
    requires before.hooks@ == after.hooks@,
    ensures armed_after(before,after,Seq::empty()),
{}

#[cfg(pinned_response)]
pub(crate) proof fn same_hooks(before:&Command, source:&Command, after:&Command, log:Seq<Effect>)
    requires before.hooks@ == source.hooks@, armed_after(source,after,log),
    ensures armed_after(before,after,log),
{}

#[cfg(pinned_response)]
pub(crate) open spec fn no_hook_events(log:Seq<Effect>) -> bool {
    forall|i:int| 0 <= i < log.len() ==> !(#[trigger] log[i] is Hook)
}

#[cfg(pinned_response)]
pub(crate) proof fn retain_hooks(before:&Command, after:&Command, log:Seq<Effect>,
    prefix:Seq<Effect>, suffix:Seq<Effect>)
    requires armed_after(before,after,log), no_hook_events(prefix), no_hook_events(suffix),
    ensures armed_after(before,after,prefix + log + suffix),
{
    let all = prefix + log + suffix;
    reveal(matching_capture);
    assert forall|i:int| 0 <= i < all.len() implies matching_capture(before.fork_fields().1,#[trigger] all[i]) by {
        if i < prefix.len() { assert(all[i] == prefix[i]); }
        else if i < prefix.len() + log.len() { assert(all[i] == log[i-prefix.len()]); }
        else { assert(all[i] == suffix[i-prefix.len()-log.len()]); }
    }
    assert forall|i:int| #[trigger] visited(all,i) <==> visited(log,i) by {
        if visited(all,i) {
            let j = choose|j:int| 0 <= j < all.len()
                && ((#[trigger] all[j]) matches Effect::Hook(selected,_,_,_,_) && selected == i);
            if j < prefix.len() { assert(all[j] == prefix[j]); }
            else if j < prefix.len() + log.len() { assert(all[j] == log[j-prefix.len()]); }
            else { assert(all[j] == suffix[j-prefix.len()-log.len()]); }
        }
        if visited(log,i) {
            let j = choose|j:int| 0 <= j < log.len()
                && ((#[trigger] log[j]) matches Effect::Hook(selected,_,_,_,_) && selected == i);
            assert(all[j+prefix.len()] == log[j]);
        }
    }
}

#[cfg(pinned_response)]
proof fn visited_next(log:Seq<Effect>, event:Effect, index:usize)
    requires event matches Effect::Hook(selected,_,_,_,_) && selected == index,
    ensures forall|i:int| #[trigger] visited(log.push(event),i) <==> (i == index || visited(log,i)),
{
    assert forall|i:int| #[trigger] visited(log.push(event),i) <==> (i == index || visited(log,i)) by {
        if visited(log.push(event),i) {
            let j = choose|j:int| 0 <= j < log.len()+1
                && ((#[trigger] log.push(event)[j]) matches Effect::Hook(selected,_,_,_,_) && selected == i);
            if j == log.len() { assert(log.push(event)[j] == event); }
            else { assert(log.push(event)[j] == log[j]); }
        }
        if i == index { assert(log.push(event).last() == event); }
        if visited(log,i) {
            let j = choose|j:int| 0 <= j < log.len()
                && ((#[trigger] log[j]) matches Effect::Hook(selected,_,_,_,_) && selected == i);
            assert(log.push(event)[j] == log[j]);
        }
    }
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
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
#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
pub(crate) open spec fn preserved_later(
    captures:Seq<Capture>,log:Seq<Effect>,index:int,slot:u32,
) -> bool {
    forall|j:int| index < j < log.len() ==>
        leaves_slot(#[trigger] captures[j],log[j]->Hook_3.0,log[j]->Hook_3.1,slot)
}

#[cfg(pinned_response)]
proof fn retained_step(entry:Capture,before:native_invocation::Image,after:native_invocation::Image,owner:Arc<Lease>)
    requires callback_effect(entry,before,after,Ok(())), files::marked(owner,before.0,false),
        leaves_slot(entry,before,after,owner.slot()),
    ensures files::marked(owner,after.0,false),
{
    reveal(callback_effect);
    let fd = owner.slot();
    assert(after.0[fd] == before.0[fd]);
}

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
proof fn empty_history(captures:Seq<Capture>, end:native_invocation::Image)
    ensures restore_history(captures,Seq::empty(),end),
{ reveal(restore_history); }

#[cfg(pinned_response)]
pub(crate) open spec fn no_callers(captures:Seq<Capture>) -> bool {
    forall|i:int| 0 <= i < captures.len() ==> !(#[trigger] captures[i] is Caller)
}

#[cfg(pinned_response)]
struct NativeHooks<K: CallerHooks> {
    command: Command,
    kernel: Option<K>,
    channel: Ghost<Option<u32>>,
    count: usize,
    original: Ghost<Command>,
    initial: Ghost<native_invocation::Image>,
    visited: Ghost<Seq<Effect>>,
}

#[cfg(pinned_response)]
impl<K: CallerHooks> HookBatch for NativeHooks<K> {
    type Basis = (ForkFields,Option<u32>,Option<Descriptor>,Option<CommandHook>,i32,bool,Command,native_invocation::Image,Option<(usize,usize)>);

    closed spec fn hook_log(&self) -> Seq<Effect> { self.visited@ }
    closed spec fn limit(&self) -> nat { self.count as nat }

    closed spec fn valid(&self) -> bool {
        &&& self.kernel matches Some(kernel) && !(kernel.errno_state() is Pending)
        &&& (if self.visited@.len() == 0 { self.kernel.unwrap().image() } else { self.visited@[0]->Hook_3.0 }) == self.initial@
        &&& restore_history(self.original@.fork_fields().1,self.visited@,self.kernel.unwrap().image())
        &&& supervised_command::caller_receipt(&self.original@,self.visited@,self.kernel.unwrap().hook_end())
        &&& supervised_command::same_configuration(self.original@,self.command)
        &&& self.command.saw_nul == self.original@.saw_nul
        &&& armed_after(&self.original@,&self.command,self.visited@)
        &&& match self.channel@ {
            Some(slot) => self.count + 1 == self.command.hooks@.len()
                && slot >= 3 && ignores_channel(&self.command,slot) && self.kernel.unwrap().table().contains_key(slot),
            None => self.count == self.command.hooks@.len() && direct_captures(&self.command),
        }
    }

    closed spec fn basis(&self) -> Self::Basis {
        let table = self.kernel.unwrap().table();
        (self.command.fork_fields(),self.channel@,
            if let Some(slot) = self.channel@ { Some(table[slot]) } else { None },
            if self.channel@ is Some { Some(self.command.hooks@.last()) } else { None },
            self.kernel.unwrap().pid(),self.command.line.live(),self.original@,self.initial@,
            if no_callers(self.command.fork_fields().1) {
                Some((self.kernel.unwrap().directory(),self.kernel.unwrap().environ()))
            } else { None })
    }

    #[verifier::spinoff_prover]
    fn visit(&mut self,index:usize) -> Result<(),i32> {
        let mut kernel = self.kernel.take().unwrap();
        let ghost calls = kernel.trace();
        let ghost cut = kernel.history().len();
        let ghost directory = kernel.directory();
        let ghost environ = kernel.environ();
        kernel.observe_restore_frame();
        let ghost initial = kernel.image();
        let ghost before = self.command.hooks@;
        let ghost captures = self.command.fork_fields().1;
        let ghost observed = self.visited@;
        let ghost selected = before[index as int].capture();
        let ghost prior = kernel.table();
        let ghost private = self.channel@;
        proof {
            assert(index < self.command.hooks.len());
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
        let result = match &mut self.command.hooks[index] {
            CommandHook::Caller(key) => match kernel.caller_hook(index,*key,self.channel) {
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
            Capture::Restore(_) => Observation::Restore(kernel.errno_state()),
            Capture::Caller(key) => Observation::Caller(key),
            _ => arbitrary(),
        };
        let ghost event = Effect::Hook(index,source,(directory,environ),(initial,end),result);
        assert(matching_capture(captures,event)) by { reveal(matching_capture); }
        // A caller may leave the image unchanged. Only its actual invocation
        // can justify the visited event, including on the failing last slot.
        assert(selected is Caller ==> kernel.trace() == calls.push(event));
        self.kernel = Some(kernel);
        self.visited = Ghost(self.visited@.push(event));
        proof {
            let after = self.command.hooks@.map_values(|entry:CommandHook| entry.capture());
            assert(captures =~= after);
            visited_next(observed,event,index);
            reveal(restore_history);
            assert(restore_history(self.original@.fork_fields().1,self.visited@,self.kernel.unwrap().image()));
            assert forall|i:int| 0 <= i < self.original@.hooks@.len() implies {
                let entry = #[trigger] self.command.hooks@[i];
                if visited(self.visited@,i) {
                    self.original@.hooks@[i] is Lease ==> (entry is Lease && entry->Lease_0.armed())
                } else { entry == self.original@.hooks@[i] }
            } by {
                if i != index { assert(self.command.hooks@[i] == before[i]); }
            }
            if let Some(slot) = private {
                assert(self.command.hooks@.last() == before.last());
                assert(self.kernel.unwrap().table().contains_key(slot) && self.kernel.unwrap().table()[slot] == prior[slot]);
            }
        }
        result
    }
}

#[cfg(pinned_response)]
#[verifier::spinoff_prover]
pub(crate) fn run_ordered_hooks<K: CallerHooks>(
    command: Command, kernel: K, reset:Ghost<Option<K>>, private:Ghost<u32>,
) -> (r: (Result<(),i32>,Command,K,Ghost<Seq<Effect>>))
    requires reset@ == Some(kernel), command.hooks@.len() > 0, private@ >= 3, ignores_channel(&command,private@),
        kernel.table().contains_key(private@), !(kernel.errno_state() is Pending),
    ensures r.2.image() == (r.2.table(),r.2.exec_context().ready.1),
        r.1.fork_fields() == command.fork_fields(), r.1.hooks@.last() == command.hooks@.last(),
        r.1.line.live() == command.line.live(),
        r.2.pid() == kernel.pid(),
        no_callers(command.fork_fields().1) ==> r.2.directory() == kernel.directory() && r.2.environ() == kernel.environ(),
        r.1.hooks@.len() == command.hooks@.len() <= usize::MAX,
        r.2.table().contains_key(private@), r.2.table()[private@] == kernel.table()[private@],
        restore_history(command.fork_fields().1,r.3@,r.2.image()),
        (if r.3@.len() == 0 { r.2.image() } else { r.3@[0]->Hook_3.0 }) == kernel.image(),
        supervised_command::hook_run(r.3@,(command.hooks@.len()-1) as usize,r.0),
{
    let count = command.hooks.len() - 1;
    let ghost original = command;
    proof { empty_history(original.fork_fields().1,kernel.image()); }
    let mut batch = NativeHooks { command, initial:Ghost(kernel.image()), kernel:Some(kernel),
        channel:Ghost(Some(private@)), count, original:Ghost(original), visited:Ghost(Seq::empty()) };
    let ghost basis = batch.basis();
    let ghost start = batch.hook_log();
    proof { assert(basis.1 == Some(private@) && basis.2 == Some(kernel.table()[private@])); }
    let result = supervised_command::run_hooks(&mut batch,count);
    proof {
        assert(batch.channel@ == Some(private@) && batch.basis().2 == basis.2);
        assert(batch.original@ == original && batch.initial@ == kernel.image());
        assert(batch.command.fork_fields() == original.fork_fields());
        assert(batch.kernel is Some);
        assert(restore_history(original.fork_fields().1,batch.visited@,batch.kernel.unwrap().image()));
        assert(batch.hook_log().skip(start.len() as int) =~= batch.visited@);
        assert(batch.kernel.unwrap().table().contains_key(private@) && batch.kernel.unwrap().table()[private@] == kernel.table()[private@]);
    }
    let kernel = batch.kernel.unwrap();
    kernel.observe_restore_frame();
    (result,batch.command,kernel,batch.visited)
}

#[cfg(pinned_response)]
pub(crate) open spec fn direct_enabled(command:&Command,table:DescriptorTable) -> bool {
    command.lease_hook(0) matches Some(owners) ==> forall|i:int| 0 <= i < owners.len() ==>
        files::marked(#[trigger] owners[i],table,false)
}

// Tool::forward's lease, if present, is the last hook. No intervening user
// callback or supervisor can subsequently rebind or close its descriptors.
#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
pub(crate) fn run_direct_hooks<K: CallerHooks>(
    command: Command, kernel: K,
) -> (r: (Result<(),i32>,Command,K,Ghost<Seq<Effect>>))
    requires direct_captures(&command), !(kernel.errno_state() is Pending),
    ensures supervised_command::same_configuration(command,r.1), r.1.saw_nul == command.saw_nul,
        r.2.pid() == kernel.pid(), r.2.image() == (r.2.table(),r.2.exec_context().ready.1),
        no_callers(command.fork_fields().1) ==> r.2.directory() == kernel.directory() && r.2.environ() == kernel.environ(),
        restore_history(command.fork_fields().1,r.3@,r.2.image()),
        r.3@.len() > 0 ==> r.3@.last()->Hook_3.1 == r.2.image(),
        r.0 is Ok ==> direct_enabled(&command,r.2.table()),
        (if r.3@.len() == 0 { r.2.image() } else { r.3@[0]->Hook_3.0 }) == kernel.image(),
        supervised_command::hook_run(r.3@,command.hooks@.len() as usize,r.0),
        armed_after(&command,&r.1,r.3@),
        supervised_command::caller_receipt(&command,r.3@,r.2.hook_end()),
{
    let count = command.hooks.len();
    let ghost original = command;
    proof { empty_history(original.fork_fields().1,kernel.image()); }
    let mut batch = NativeHooks { command, initial:Ghost(kernel.image()), kernel:Some(kernel),
        channel:Ghost(None), count, original:Ghost(original), visited:Ghost(Seq::empty()) };
    let result = supervised_command::run_hooks(&mut batch,count);
    proof { assert(batch.hook_log().skip(0) =~= batch.hook_log()); }
    let kernel = batch.kernel.unwrap();
    kernel.observe_restore_frame();
    proof {
        if batch.visited@.len() > 0 {
            reveal(restore_history);
            assert(batch.visited@[batch.visited@.len()-1]->Hook_3.1 == kernel.image());
        }
        if let Ok(unit) = result {
            assert(unit == ());
            direct_retained(&original,batch.visited@,kernel.image(),count);
        }
    }
    (result,batch.command,kernel,batch.visited)
}

#[cfg(pinned_response)]
pub(crate) open spec fn lease_denied<K:ForkTimeline>(before:&K,after:&K,slot:u32,error:Error) -> bool {
    error matches Error::Os(errno) && 1 <= errno <= 4095 && after.history() == before.history().push((
        response_stage::copy_call(slot),Reply::Error(errno)))
}

#[cfg(pinned_response)]
impl<K: ForkTimeline> Duplicate for Guarded<K> {
    type Native = K;
    closed spec fn descriptor_actor(&self) -> Self::Native { self.kernel }
    type File = Lease;
    type Error = Error;

    closed spec fn table(&self) -> DescriptorTable { self.kernel.table() }
    closed spec fn duplicate_scope(&self, after: &Self, file:&Lease, result:Result<Lease,Error>) -> bool {
        &&& result matches Err(error) ==> lease_denied(&self.kernel,&after.kernel,file.slot(),error)
        &&& self.phase@ == after.phase@
        &&& self.kernel.pipe_history() == after.kernel.pipe_history()
        &&& self.kernel.trace() == after.kernel.trace()
        &&& crate::native_commit::retains(&self.kernel,&after.kernel)
    }
    closed spec fn releases(&self) -> Seq<(u32,int)> { Seq::empty() }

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

#[cfg(pinned_response)]
pub(crate) type ProgramDiagnostic = (Seq<u8>,Seq<u8>,Error);

#[cfg(pinned_response)]
pub(crate) open spec fn launch_message(
    name:Option<&[u8]>, program:Seq<u8>, report:Report<Error>,
) -> Option<ProgramDiagnostic> {
    match (name,report.outcome) {
        (Some(name),launch::CommandResult::LaunchFailed(error)) => Some((name@,program,error)),
        _ => None,
    }
}

#[cfg(pinned_response)]
pub(crate) trait StderrActor: ForkTimeline + command_drop::Runtime
    + diag::Actor<Context=(DescriptorTable,PipeHistory<Error>,Seq<launch_channel::Event>)> {
    proof fn stderr_parent_context(&self)
        ensures self.stderr_context() == (self.table(),self.pipe_history(),self.trace()),
            self.table() == descriptors(current_slots(self));
}

#[cfg(pinned_response)]
pub(crate) open spec fn stderr_frame<K:ForkTimeline>(before:&K, after:&K) -> bool {
    &&& after.table() == before.table()
    &&& after.pipe_history() == before.pipe_history()
    &&& after.trace() == before.trace()
    &&& crate::native_commit::unchanged_history(before,after)
}

#[cfg(pinned_response)]
pub(crate) trait LaunchWriter<K:ForkTimeline> {
    spec fn enabled(&self) -> bool;
    spec fn observed(before:&K, after:&K, operands:ProgramDiagnostic, reply:WriteResult) -> bool;

    fn write(&mut self, actor:&mut K, name:&[u8], program:&[u8], error:&Error) -> (reply:WriteResult)
        requires old(self).enabled(),
        ensures stderr_frame(old(actor),final(actor)),
            Self::observed(old(actor),final(actor),(name@,program@,*error),reply);
}

#[cfg(pinned_response)]
struct Silent;

#[cfg(pinned_response)]
impl<K:ForkTimeline> LaunchWriter<K> for Silent {
    closed spec fn enabled(&self) -> bool { false }
    closed spec fn observed(before:&K, after:&K, operands:ProgramDiagnostic, reply:WriteResult) -> bool { false }

    fn write(&mut self, actor:&mut K, name:&[u8], program:&[u8], error:&Error) -> WriteResult {
        unreachable!()
    }
}

#[cfg(pinned_response)]
pub(crate) struct StderrWriter;

#[cfg(pinned_response)]
impl<K:StderrActor> LaunchWriter<K> for StderrWriter {
    open spec fn enabled(&self) -> bool { true }
    open spec fn observed(before:&K, after:&K, operands:ProgramDiagnostic, reply:WriteResult) -> bool {
        diag::actor_message(before,after,public_exec::text::<K::Stderr,_>(operands.0,operands.1,operands.2),reply)
    }

    fn write(&mut self, actor:&mut K, name:&[u8], program:&[u8], error:&Error) -> WriteResult {
        proof { actor.stderr_parent_context(); }
        let stderr = actor.stderr_mut();
        let result = public_exec::launch_failed(stderr,name,program,error);
        proof { actor.stderr_parent_context(); }
        result
    }
}

#[cfg(pinned_response)]
pub(crate) struct ParentRelease<S,K> {
    pub(crate) command: Command,
    pub(crate) stage: Stage<Mask,Error>,
    pub(crate) restored: S,
    pub(crate) supervised: K,
    pub(crate) retiring: K,
    pub(crate) diagnostic: Option<(ProgramDiagnostic,WriteResult)>,
    pub(crate) callbacks: (Seq<command_drop::Receipt>,DescriptorTable),
}

#[cfg(pinned_response)]
impl<S,K: ForkTimeline> ParentRelease<S,K> {
    pub(crate) open spec fn channel_report(&self, before:&K, report:Report<Error>) -> bool {
        &&& launch::channel_result(before,&self.supervised,self.stage)
        &&& !low::same_launches(before,&self.supervised) ==> {
            let last = self.supervised.pipe_history().launches.last().1;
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

#[cfg(pinned_response)]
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

#[cfg(pinned_response)]
pub(crate) fn run_command<K,S,P,D,const MUSL:bool>(
    pipes: K, command: Command, lease: Option<&Lease>,
    signals: &mut native_signals::LinuxSignalIo<native_signals::Bound<S,MUSL>>, process: &mut P, target:crate::native_fcntl::Target,
    diagnostic: &mut D, diagnostic_name: Option<&[u8]>,
) -> (r: (Report<Error>,Ghost<ParentRelease<Restored<S,MUSL>,K>>,K))
    where K: ForkTimeline<Child=S> + command_drop::Runtime,
        S: native_child::Kernel,
        P: ProcessId<Task=K::Task>, D:LaunchWriter<K>,
    requires diagnostic_name is Some ==> old(diagnostic).enabled(),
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
        pipes: Guarded { kernel: pipes, span: Ghost(None), start: Ghost(0), phase: Ghost(Phase::Preparing),
            attempt: Attempt { entry:Ghost(signals.child_observation().0), issued:Tracked(None) } },
        saved: None,
        stage: Ghost(Stage::Initial),
    };
    let ghost supplied = command;
    let (report,command) = delivery::run_command(&mut parent,command,lease,signals,process,target);
    assert(low::born(&pipes,&parent.pipes.kernel) ==> original_image(&parent.pipes.kernel,files::supplied_image(&supplied,&command,lease is Some)));
    let ghost restored = *signals;
    let ghost stage = parent.stage@;
    let ghost owned = command;
    let mut actor = parent.pipes.kernel;
    let ghost supervised = actor;
    proof {
        assert(launch::reported(stage,delivery::watched_mask(),Error::ImplicitPipes,report));
        assert(launch::signal_reported(stage,&restored,report,delivery::watched_mask()));
        assert(!(restored.phase() is Supervising)) by { reveal(launch::signal_reported); }
    }
    let (report,retiring,after,callbacks,written) = include!(concat!(env!("NATIVE_DELIVERY"),"/report-retire.rs"));
    proof { crate::native_commit::retain(&pipes,&supervised,&retiring@); }
    let receipt = Ghost(ParentRelease { command:owned, stage, restored, supervised, retiring:retiring@,
        diagnostic:match written {
            Some(reply) => Some((launch_message(diagnostic_name,owned.line.program(),report).unwrap(),reply)),
            None => None,
        }, callbacks:callbacks@ });
    proof {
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


#[cfg(pinned_response)]
type Restored<S,const MUSL:bool> = native_signals::LinuxSignalIo<native_signals::Bound<S,MUSL>>;

#[cfg(pinned_response)]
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
    let result = include!(concat!(env!("NATIVE_DELIVERY"),"/public-run-command.rs"));
    proof { crate::native_commit::retain(&before,&result.1@.retiring,&result.2); }
    result
}

#[cfg(pinned_response)]
type StagedRun<K,V,C,S> = (Report<Error>,ParentRelease<S,K>,
    public_publication::EnteredStage<K,V,C>,public_publication::CompletedStage<K,V,C>);

#[cfg(pinned_response)]
spec fn publication_entry<K,V,C,S>(
    before:&K, prior:&S, built:(Reserved<V,TempDir>,Command), editor:C, target:crate::native_fcntl::Target,
    stage:&public_publication::EnteredStage<K,V,C>, report:Report<Error>, release:ParentRelease<S,K>,
) -> bool
    where K:ForkTimeline+command_drop::Runtime+crate::native_publication_io::NativeIo, V:crate::native_publication_io::NativePath,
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

#[cfg(pinned_response)]
spec fn completed_release<K,V,C,S>(before:&K,prior:&S,signals:&S,built:(Reserved<V,TempDir>,Command), editor:C,
    target:crate::native_fcntl::Target, result:public_publication::RunResult<crate::native_artifact::Error,Error>,
    after:&K, receipt:StagedRun<K,V,C,S>,) -> bool
    where K:ForkTimeline+command_drop::Runtime+crate::native_publication_io::NativeIo+crate::native_named_entry::CurrentRoot,
        V:crate::native_publication_io::NativePath, C:public_publication::DiscardEditor<Io=K>,
        S:SignalIo<Mask=Mask,Child=Action,Error=Error>,
{
    let (report,release,entry,finished) = receipt;
    &&& publication_entry(before,prior,built,editor,target,&entry,report,release) && *signals == release.restored
    &&& public_publication::staged_completion(report,&entry,result,after,finished)
    &&& public_publication::edited(after,finished.0.events(),editor,public_publication::reported_edit(result))
    &&& crate::native_commit::retains(&release.retiring,after)
}

#[cfg(pinned_response)]
fn release_to_publication<K,S,P,V,C,const MUSL:bool>(
    actor:K, built:(Reserved<V,TempDir>,Command), editor:C,
    signals:&mut Restored<S,MUSL>, process:&mut P,
    target:crate::native_fcntl::Target,
) -> (r:(Report<Error>,public_publication::EnteredStage<K,V,C>,Ghost<ParentRelease<Restored<S,MUSL>,K>>))
    where K:ForkTimeline<Child=S>+command_drop::Runtime+crate::native_publication_io::NativeIo,
        S:native_child::Kernel, P:ProcessId<Task=K::Task>,
        V:crate::native_publication_io::NativePath, C:crate::native_publication_io::Editor<Io=K>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        files::captured_bindings(built.1.captures(),actor.table()),
        crate::native_task::matches_target::<K>(target,MUSL),
    ensures publication_entry(&actor,old(signals),built,editor,target,&r.1,r.0,r.2@), *final(signals) == r.2@.restored,
        crate::native_commit::retains(&actor,&r.1.2.actor()),
{
    use crate::native_publication_io::Native;
    let (reserved,command) = built;
    let scratch = include!(concat!(env!("PUBLIC_PUBLICATION"),"/producer-scratch.rs"));
    let (command,scratch,(reserved,editor),diagnose) = include!(concat!(env!("PUBLIC_PUBLICATION"),"/producer-gate.rs"));
    let (command,lease) = crate::public_producer::output_gate(command,&scratch,diagnose);
    let ghost before = actor;
    let (report,receipt,actor) = run_command(actor,command,lease,signals,process,target,&mut Silent,None);
    proof {
        actor.descriptor_cut();
        crate::native_commit::retain(&before,&receipt@.retiring,&actor);
    }
    (report,(reserved,editor,Native::new(actor,target)),receipt)
}

#[cfg(pinned_response)]
fn run_built_stage<K,S,P,V,C,const MUSL:bool>(
    actor:K, built:(Reserved<V,TempDir>,Command), editor:C,
    signals:&mut Restored<S,MUSL>, process:&mut P, target:crate::native_fcntl::Target,
) -> (r:(public_publication::RunResult<crate::native_artifact::Error,Error>,K,
    Ghost<StagedRun<K,V,C,Restored<S,MUSL>>>))
    where K:ForkTimeline<Child=S>+command_drop::Runtime+crate::native_publication_io::NativeIo
        +public_publication::CleanupView,
        S:native_child::Kernel, P:ProcessId<Task=K::Task>,
        V:crate::native_publication_io::NativePath, C:public_publication::DiscardEditor<Io=K>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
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

#[cfg(pinned_response)]
spec fn discarded_both<K:crate::native_publication_io::NativeIo,C:public_publication::DiscardEditor<Io=K>>(
    editor:C, before:&K, after:&K,
) -> bool {
    exists|mid:K| editor.discarded(before,&mid) && crate::native_commit::retains(before,&mid)
        && #[trigger] public_publication::unused_builder_dropped(&mid,after)
}

#[cfg(pinned_response)]
fn publish_output<K,D,F,S,P,B,C,const MUSL:bool>(
    actor:K, cwd:&mut crate::public_files::Cwd<D>, stat:&mut F,
    input:&[u8], build:B, editor:C, signals:&mut Restored<S,MUSL>, process:&mut P,
    target:crate::native_fcntl::Target,
) -> (r:(public_publication::RunResult<crate::native_artifact::Error,Error>,K,
    Ghost<(K,public_publication::Built<K,B,Error>,Option<StagedRun<K,crate::native_publication_io::OutputPath,C,Restored<S,MUSL>>>)>))
    where K:ForkTimeline<Child=S>+command_drop::Runtime+crate::native_publication_io::NativeIo
        +public_publication::CleanupView+public_publication::BuilderWorld<MkdirScope=crate::scratch_lease::CoordinateScope>,
        D:crate::public_files::CwdKernel, F:crate::native_direct_output::PathIo,
        S:native_child::Kernel, P:ProcessId<Task=K::Task>, C:public_publication::DiscardEditor<Io=K>,
        B:FnOnce(&Vec<u8>)->Result<Command,crate::native_artifact::Error>,
    requires old(cwd).unused(), old(cwd).observations().len() == 0, old(stat).history().len() == 0,
        actor.mkdirs().len() == 0, target == D::libc(), target == actor.native_target(),
        old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()), crate::native_task::matches_target::<K>(target,MUSL),
        public_publication::builder_domain::<D,F,K,B>(input@,target,build),
    ensures ({
        let (prepared_at,prepared,ran) = r.2@;
        &&& public_publication::edited(&r.1,match ran {
            Some(receipt) => receipt.3.0.events(), None => Seq::empty(),
        },editor,public_publication::reported_edit(r.0))
        &&& public_publication::preparation_returned(input@,target,final(cwd),final(stat),build,&actor,&prepared_at,prepared)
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
    let (actor,prepared) = public_publication::reserve_and_build(cwd,stat,actor,target,input,build);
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
    answer
}

}
