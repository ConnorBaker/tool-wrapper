//! Carry the supplied command through the actual Linux parent launch adapter.

use super::*;
use crate::group::{self, Group, Stream, Terminal};
use crate::inheritance::{self as files, DescriptorFlags};
use crate::launch::{self, Parent, Report, Stage, State};
use crate::native_child;
use crate::native_delivery::{self as delivery, Architecture, Libc, ProcessId};
use crate::native_wait::Error;
use crate::reap;
use crate::signals::{self, SignalIo};
use crate::staged::Duplicate;
use crate::supervision::DirectChild;
use crate::wake::Timeline;
#[cfg(pinned_response)]
use crate::{artifact_exact_write, response_stage};
use crate::{native_group, native_signals};

verus! {

// A successful private launch channel establishes an exclusive wait timeline
// for that Process. Taking its witness makes no descriptor or process call.
trait ForkTimeline: Linux<Error=Error> {
    type Child: native_child::Kernel;

    fn established(&mut self, process: &Process) -> (native: Self::Child)
        requires old(self).pipe_history().launches.len() > 0,
            old(self).pipe_history().launches.last().1 == Ok(*process),
        ensures native.owner() == process.key(), final(self).pipe_history() == old(self).pipe_history(),
            final(self).stdio() == old(self).stdio();
}

struct LinuxLaunch<T: native_group::Linux,K: ForkTimeline> {
    terminal: native_group::Parent<T>,
    pipes: Guarded<K>,
    saved: Option<ChildSetup<Mask,Action>>,
    stage: Ghost<Stage<Mask,Error>>,
}

impl<T: native_group::Linux,K: ForkTimeline> Terminal for LinuxLaunch<T,K> {
    type Handle = i32;
    closed spec fn tty(&self) -> Option<i32> { self.terminal.tty() }
    closed spec fn pgid(&self) -> i32 { self.terminal.pgid() }
    closed spec fn foreground(&self, tty: i32) -> Option<i32> { self.terminal.foreground(tty) }
    closed spec fn interactive(&self, stream: Stream) -> bool { self.terminal.interactive(stream) }

    fn open_tty(&self) -> Option<i32> { self.terminal.open_tty() }
    fn process_group(&self) -> i32 { self.terminal.process_group() }
    fn foreground_group(&self, tty: i32) -> Option<i32> { self.terminal.foreground_group(tty) }
    fn terminal_stream(&self, stream: Stream) -> bool { self.terminal.terminal_stream(stream) }
}

impl<T: native_group::Linux,K: ForkTimeline> Parent for LinuxLaunch<T,K> {
    type Mask = Mask;
    type Action = Action;
    type Child = native_child::LinuxChild<K::Child>;
    type Command = Command;
    type Error = Error;

    closed spec fn state(&self) -> State<Mask,Action,Error> { State { saved: self.saved, stage: self.stage@ } }

    closed spec fn pipe_diagnostic() -> Error { Error::ImplicitPipes }

    closed spec fn watches(mask: Mask) -> bool { mask.members() == delivery::watched() }

    closed spec fn registered(command: &Command, setup: ChildSetup<Mask,Action>) -> bool {
        command.hooks@.len() > 0 && command.hooks@.last() == CommandHook::Supervisor(setup)
    }

    closed spec fn holds(&self, admission: crate::supervision::Admission) -> bool {
        has_output_peers(self.pipes.kernel.stdio(), admission.peers)
    }

    closed spec fn invoked(&self) -> Option<(int,Option<i32>)> {
        let launches = self.pipes.kernel.pipe_history().launches;
        if launches.len() > 0 && launches.last().1 is Ok {
            Some(launches.last().1->Ok_0.fork_fields().0)
        } else { None }
    }

    fn protect(&mut self, setup: ChildSetup<Mask,Action>) {
        let saved = &mut self.saved;
        include!(concat!(env!("NATIVE_DELIVERY"), "/protect-guard.rs"));
    }

    fn configure(&mut self, command: &mut Command, pgid: i32) {
        native_group::configure(command,pgid);
        self.stage = Ghost(Stage::Configured(group::chosen(self)));
    }

    fn install(&mut self, command: &mut Command, setup: ChildSetup<Mask,Action>) {
        include!(concat!(env!("NATIVE_PARENT"), "/install.rs"));
        proof { command.preserves_captures(old(command),CommandHook::Supervisor(setup)); }
        self.stage = Ghost(Stage::Armed(self.stage@->Configured_0));
    }

    fn spawn(&mut self, command: &mut Command, watched: &Mask) -> Result<Self::Child,Error> {
        let ghost group = self.stage@->Armed_0;
        match launch_adapter(&mut self.pipes,command,watched) {
            Err(error) => {
                self.stage = Ghost(Stage::Failed(error));
                Err(error)
            }
            Ok(child) => {
                let native = self.pipes.kernel.established(child.receipt());
                proof { child.output_peers(self.pipes.kernel.stdio()); }
                let owned = native_child::admit(child,native,Ghost(group));
                self.stage = Ghost(Stage::Spawned(owned.state().admission,*watched,None));
                Ok(owned)
            }
        }
    }

    fn pipe_error() -> Error { native_child::pipe_error_for::<K::Child>() }

    fn release_child(
        &mut self, child: Self::Child, _signals: &impl SignalIo<Mask=Mask,Child=Action,Error=Error>,
    ) -> Option<UnrestoredStop<Error>> {
        let ghost state = child.state();
        let handle = child.into_handle();
        proof { handle.output_peers(self.pipes.kernel.stdio()); }
        let stop = native_child::stop_error(release_child(&mut self.pipes.kernel,handle));
        self.stage = Ghost(Stage::Spawned(state.admission,self.stage@->Spawned_1,
            Some((reap::completed::<Self::Child>(state.phase)->Some_0,stop))));
        stop
    }

    fn release(&mut self, _signals: &impl SignalIo<Mask=Mask,Child=Action,Error=Error>) {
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
        (*final(entry))->Lease_0.armed(),
        files::flag_pass((*old(entry))->Lease_0.owners(),old(flags).table(),final(flags).table(),final(flags).calls(),false,r),
        files::hook_effect((*old(entry))->Lease_0.owners(),old(flags).table(),final(flags).table(),false,r is Ok),
{
    let CommandHook::Lease(hook) = entry else { unreachable!() };
    include!(concat!(env!("NATIVE_PARENT"), "/enable.rs"))
}

#[cfg(pinned_response)]
struct LeaseDuplicate<'a,D>(response_stage::Dup<'a,D>);

#[cfg(pinned_response)]
impl<'a,D: response_stage::Fcntl<Lease>> Duplicate for LeaseDuplicate<'a,D> {
    type File = Lease;
    type Error = Error;

    closed spec fn duplicates(&self, lease: Lease, result: Result<Lease,Error>) -> bool {
        match result {
            Ok(file) => self.0.copied(lease,Ok(file)),
            Err(Error::Os(errno)) => self.0.copied(lease,Err(artifact_exact_write::Error::Os(errno))),
            _ => false,
        }
    }

    fn above_stdio(&self, lease: &Lease) -> Result<Lease,Error> {
        match self.0.above_stdio(lease) {
            Ok(file) => Ok(file),
            Err(artifact_exact_write::Error::Os(errno)) => Err(Error::Os(errno)),
            Err(_) => unreachable!(),
        }
    }
}

#[cfg(pinned_response)]
fn run_command<T,K,S,D,P>(
    terminal: T, pipes: K, command: Command, duplicate: &D, lease: Option<&Lease>,
    signals: &mut native_signals::LinuxSignalIo<S>, process: &mut P, arch: Architecture, libc: Libc,
) -> (r: Report<Error>)
    where T: native_group::Linux, K: ForkTimeline,
        S: native_signals::Linux,
        D: response_stage::Fcntl<Lease>, P: ProcessId,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
    ensures exists|stage: Stage<Mask,Error>| #[trigger] launch::reported::<LinuxLaunch<T,K>>(stage,delivery::watched_mask(),r)
            && launch::signal_reported(stage,final(signals),r),
        final(process).queries() == old(process).queries().push(delivery::getpid_opcode(arch)),
{
    proof { delivery::watched_mask_members(); }
    let mut parent = LinuxLaunch {
        terminal: native_group::Parent(terminal),
        pipes: Guarded { kernel: pipes, phase: Ghost(Phase::Preparing) },
        saved: None,
        stage: Ghost(Stage::Initial),
    };
    let report = delivery::run_command(&mut parent,command,&LeaseDuplicate(response_stage::Dup(duplicate)),lease,signals,process,arch,libc);
    proof { assert(launch::reported::<LinuxLaunch<T,K>>(parent.stage@,delivery::watched_mask(),report)); }
    report
}

}
