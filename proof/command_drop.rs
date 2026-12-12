//! Destruction of the pinned Rust command's initialized callback array.

use crate::inheritance::{self, Calls, DescriptorFlags, DescriptorTable};
use crate::native_commit::{self, Abi, Call, Observations, Reply, current_slots, retain, retains};
use crate::native_direct_output::close_call;
use crate::native_pipes::{self, Command, CommandHook, FileDesc, Lease, Stdio};
use crate::native_wait::Error;
use crate::public_exec::installed_drop;
use crate::response_stage::{LinuxFlags, SetFd};
use crate::staged::OpenFile;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub(super) enum Effect {
    Caller(int,Option<Stop>),
    Restore,
    Lease(Calls<Error>, DescriptorTable, Seq<usize>),
    Supervisor,
}

pub(super) enum Stop {
    Unwind,
    Exit(i32),
    Signal(i32),
    Replaced,
    Pending,
}

pub(super) type Receipt = (DescriptorTable, Effect, DescriptorTable);

pub(super) open spec fn final_occurrence(owners:Seq<Arc<Lease>>, priors:Seq<usize>, slot:u32) -> bool {
    exists|index:int| 0 <= index < owners.len()
        && (#[trigger] owners[index]).slot() == slot && priors[index] == 1
}

pub(super) open spec fn retired(owners:Seq<Arc<Lease>>, priors:Seq<usize>,
    before:DescriptorTable, after:DescriptorTable) -> bool {
    &&& priors.len() == owners.len()
    &&& forall|i:int| 0 <= i < priors.len() ==> #[trigger] priors[i] > 0
    &&& after == Map::new(
        before.dom().filter(|slot:u32| !final_occurrence(owners,priors,slot)),
        |slot:u32| before[slot])
}

pub(super) closed spec fn callback(entry:CommandHook, step:Receipt) -> bool {
    match (entry,step.1) {
        (CommandHook::Caller(key),Effect::Caller(caller,_)) => key@ == caller,
        (CommandHook::Lease(hook),Effect::Lease(calls,marked,priors)) => {
            &&& if hook.armed() {
                inheritance::flag_pass(hook.owners(),step.0,marked,calls,true,inheritance::pass_result(calls))
                    && calls.len() == hook.owners().len()
            } else { calls.len() == 0 && marked == step.0 }
            &&& retired(hook.owners(),priors,marked,step.2)
        },
        (CommandHook::Restore(_),Effect::Restore) | (CommandHook::Supervisor(_),Effect::Supervisor) => step.0 == step.2,
        _ => false,
    }
}

pub(super) closed spec fn stopped(step:Receipt) -> Option<Stop> {
    match step.1 { Effect::Caller(_,stop) => stop, _ => None }
}

pub(super) closed spec fn complete(hooks:Seq<CommandHook>, trace:Seq<Receipt>,
    initial:DescriptorTable, final_table:DescriptorTable) -> bool {
    &&& trace.len() == hooks.len()
    &&& forall|i:int| 0 <= i < trace.len() ==> {
        let step = #[trigger] trace[i];
        &&& callback(hooks[i],step)
        &&& stopped(step) is None
        &&& step.0 == if i == 0 { initial } else { trace[i-1].2 }
    }
    &&& final_table == if trace.len() == 0 { initial } else { trace.last().2 }
}

#[cfg(target_arch = "aarch64")]
const ABI: Abi = Abi::Arm;
#[cfg(target_arch = "x86_64")]
const ABI: Abi = Abi::X86;

// OwnedFd closes its original slot once and discards the reply.
pub(super) closed spec fn closed_owner<K:Observations + ?Sized>(before:&K,after:&K,fd:u32,description:int) -> bool {
    let reply = after.history().last().1;
    &&& fd <= i32::MAX as u32 && native_commit::borrowed(current_slots(before),fd as i32,description)
    &&& (reply == Reply::Done || (reply matches Reply::Error(errno) && 0 < errno <= 4095))
    &&& after.history() == before.history().push((close_call(ABI,fd as i32),reply))
    &&& native_commit::carrying_close(before,after,fd as i32,reply)
}

pub(super) trait Runtime: SetFd<Lease,FlagFrame=Seq<u32>> {
    // Destructor effects of a caller-supplied stable trait-object identity.
    // A stop observes transfer before the initialized suffix can resume.
    // The current descriptor map is observed here, after the opaque effect.
    fn drop_caller(&mut self, key:Ghost<int>) -> (stop:Option<Stop>)
        ensures final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
            final(self).flag_frame() == old(self).flag_frame(),
            native_commit::carries_slots(old(self),final(self)),
            final(self).history() == old(self).history().push((Call::CallerDropped(key@,stop is None),Reply::Done)),
        no_unwind;

    // An external destructor stopped at this index. Rust owns an unwind's
    // remaining fields, and the other outcomes have no returning cleanup.
    fn resume_stop(&self, stop:Stop, command:Ghost<Command>, visited:Ghost<Seq<Receipt>>,
        current:Ghost<Receipt>, initial:Ghost<DescriptorTable>)
        requires visited@.len() < command@.hooks@.len(),
            complete(command@.hooks@.take(visited@.len() as int),visited@,initial@,current@.0),
            command@.hooks@[visited@.len() as int] is Caller,
            callback(command@.hooks@[visited@.len() as int],current@), stopped(current@) == Some(stop),
            current@.2 == self.table(),
        ensures false;

    // The actual atomic decrement's prior in the modification order.
    fn fetch_release(&mut self, owner:&Arc<Lease>, amount:usize) -> (prior:usize)
        requires amount == 1,
        ensures prior > 0, final(self).table() == old(self).table(),
            final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
            final(self).flag_frame() == old(self).flag_frame(),
            native_commit::unchanged_history(old(self),final(self)),
        no_unwind;

    fn acquire_last(&mut self, owner:&Arc<Lease>, prior:usize)
        requires prior == 1,
        ensures final(self).table() == old(self).table(),
            final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
            final(self).flag_frame() == old(self).flag_frame(),
            native_commit::unchanged_history(old(self),final(self)),
        no_unwind;

    // Rust I/O ownership keeps the original binding live through this call.
    // The final owned File consumes its numeric slot on Linux release.
    fn drop_file(&mut self, owner:&Arc<Lease>, prior:usize)
        requires prior == 1,
        ensures closed_owner(old(self),final(self),owner.slot(),owner.description()),
            final(self).table() == old(self).table().remove(owner.slot()),
            final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
            final(self).flag_frame() == old(self).flag_frame(),
        no_unwind;

    fn drop_stdio(&mut self,file:FileDesc)
        ensures closed_owner(old(self),final(self),file.owned_slot(),file.owned_description()),
            final(self).table() == old(self).table().remove(file.owned_slot()),
            final(self).flag_frame() == old(self).flag_frame().push(file.owned_slot()),
            final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
        no_unwind;
}

fn release_one<K:Runtime>(io:&mut K,owner:&Arc<Lease>) -> (prior:usize)
    ensures prior > 0,
        if prior == 1 { closed_owner(old(io),final(io),owner.slot(),owner.description()) }
        else { native_commit::unchanged_history(old(io),final(io)) },
        retains(old(io),final(io)),
        final(io).table() == if prior == 1 { old(io).table().remove(owner.slot()) } else { old(io).table() },
        final(io).pid() == old(io).pid(), final(io).changes() == old(io).changes(),
        final(io).flag_frame() == old(io).flag_frame(),
    no_unwind
{
    include!(concat!(env!("NATIVE_ARC"), "/drop-occurrence.rs"))
}

proof fn summarize(owners:Seq<Arc<Lease>>,log:Seq<usize>,owner:Arc<Lease>,prior:usize,
    before:DescriptorTable,mid:DescriptorTable,after:DescriptorTable)
    requires retired(owners,log,before,mid), prior > 0,
        after == if prior == 1 { mid.remove(owner.slot()) } else { mid },
    ensures retired(owners.push(owner),log.push(prior),before,after),
{
    let entries = owners.push(owner);
    let priors = log.push(prior);
    assert forall|slot:u32| #[trigger] final_occurrence(entries,priors,slot)
        <==> final_occurrence(owners,log,slot) || (slot == owner.slot() && prior == 1) by {
        if final_occurrence(entries,priors,slot) {
            let i = choose|i:int| 0 <= i < entries.len()
                && (#[trigger] entries[i]).slot() == slot && priors[i] == 1;
            if i < owners.len() { assert(entries[i] == owners[i] && priors[i] == log[i]); }
            else { assert(entries[i] == owner && priors[i] == prior); }
        }
        if final_occurrence(owners,log,slot) {
            let i = choose|i:int| 0 <= i < owners.len()
                && (#[trigger] owners[i]).slot() == slot && log[i] == 1;
            assert(entries[i] == owners[i] && priors[i] == log[i]);
        }
        if slot == owner.slot() && prior == 1 {
            assert(entries.last() == owner && priors.last() == 1);
        }
    }
    assert(after =~= Map::new(
        before.dom().filter(|slot:u32| !final_occurrence(entries,priors,slot)),|slot:u32| before[slot]));
}

fn release_arcs<K:Runtime>(io:&mut K, owners:&[Arc<Lease>]) -> (r:Ghost<Seq<usize>>)
    ensures retired(owners@,r@,old(io).table(),final(io).table()),
        retains(old(io),final(io)),
        final(io).pid() == old(io).pid(), final(io).changes() == old(io).changes(),
        final(io).flag_frame() == old(io).flag_frame(),
    no_unwind
{
    let ghost initial = io.table();
    let ghost status = Seq::<usize>::empty();
    proof {
        let none = owners@.take(0);
        assert(none.len() == 0);
        assert(initial =~= Map::new(initial.dom().filter(|slot:u32|
            !final_occurrence(none,status,slot)),|slot:u32| initial[slot]));
    }
    let mut i = 0;
    while i < owners.len()
        invariant i <= owners.len(), retired(owners@.take(i as int),status,initial,io.table()),
            retains(old(io),io),
            io.pid() == old(io).pid(), io.changes() == old(io).changes(),
            io.flag_frame() == old(io).flag_frame(),
        decreases owners.len() - i,
    {
        let ghost before = io.table();
        let ghost prefix = *io;
        let prior = release_one(io,&owners[i]);
        proof {
            retain(old(io),&prefix,io);
            summarize(owners@.take(i as int),status,owners@[i as int],prior,initial,before,io.table());
            assert(owners@.take(i as int).push(owners@[i as int]) =~= owners@.take(i as int + 1));
            status = status.push(prior);
        }
        i += 1;
    }
    proof { assert(owners@.take(i as int) =~= owners@); }
    Ghost(status)
}

fn drop_box<K:Runtime>(flags:&mut LinuxFlags<K,Lease>, entry:&mut CommandHook)
    -> (r:(Ghost<Receipt>,Option<Stop>))
    ensures r.0@.0 == old(flags).table(), r.0@.2 == final(flags).table(),
        callback(*old(entry),r.0@), final(flags).0.pid() == old(flags).0.pid(),
        retains(&old(flags).0,&final(flags).0),
        r.1 is Some ==> *old(entry) is Caller, stopped(r.0@) == r.1,
        final(flags).0.flag_frame() == old(flags).0.flag_frame(),
{
    proof { use_type_invariant(&*flags); }
    let ghost before = flags.table();
    let (result,stop) = match entry {
        CommandHook::Caller(key) => {
            let stop = flags.0.drop_caller(*key);
            (Ghost(Effect::Caller(key@,stop)),stop)
        },
        CommandHook::Lease(hook) => {
            flags.begin();
            let _ = installed_drop(hook,flags);
            let ghost marked = flags.table();
            let ghost calls = flags.calls();
            let ghost before_close = flags.0;
            proof { use_type_invariant(&*flags); }
            let prior = release_arcs(&mut flags.0,hook.retained());
            proof { retain(&old(flags).0,&before_close,&flags.0); }
            (Ghost(Effect::Lease(calls,marked,prior@)),None)
        },
        CommandHook::Restore(_) => (Ghost(Effect::Restore),None),
        CommandHook::Supervisor(_) => (Ghost(Effect::Supervisor),None),
    };
    (Ghost((before,result@,flags.table())),stop)
}

proof fn append_receipt(hooks:Seq<CommandHook>, trace:Seq<Receipt>, receipt:Receipt,
    initial:DescriptorTable, index:int)
    requires complete(hooks.take(index),trace,initial,receipt.0),
        0 <= index < hooks.len(), callback(hooks[index],receipt), stopped(receipt) is None,
    ensures complete(hooks.take(index+1),trace.push(receipt),initial,receipt.2),
{
    let next = trace.push(receipt);
    assert forall|j:int| 0 <= j < next.len() implies {
        let step = #[trigger] next[j];
        &&& callback(hooks.take(index+1)[j],step)
        &&& stopped(step) is None
        &&& step.0 == if j == 0 { initial } else { next[j-1].2 }
    } by {
        if j < index {
            assert(next[j] == trace[j]);
            assert(hooks.take(index+1)[j] == hooks.take(index)[j]);
        } else { assert(next[j] == receipt); }
    }
}

// The language's [T] drop glue visits exactly the initialized slice, from
// first to last. The Vec source below determines which slice that means.
fn drop_slice<K:Runtime>(flags:&mut LinuxFlags<K,Lease>, hooks:&mut Vec<CommandHook>, count:usize,
    owner:Ghost<Command>) -> (trace:Ghost<Seq<Receipt>>)
    requires count <= old(hooks).len(), owner@.hooks@ == old(hooks)@,
    ensures complete(old(hooks)@.take(count as int),trace@,old(flags).table(),final(flags).table()),
        retains(&old(flags).0,&final(flags).0),
        final(flags).0.pid() == old(flags).0.pid(),
        final(flags).0.flag_frame() == old(flags).0.flag_frame(),
{
    let ghost initial = flags.table();
    let ghost snapshot = hooks@;
    let ghost result = Seq::<Receipt>::empty();
    let mut i = 0;
    while i < count
        invariant i <= count <= hooks.len(), hooks@.len() == snapshot.len(), owner@.hooks@ == snapshot,
            forall|j:int| i <= j < hooks@.len() ==> #[trigger] hooks@[j] == snapshot[j],
            complete(snapshot.take(i as int),result,initial,flags.table()),
            retains(&old(flags).0,&flags.0),
            flags.0.pid() == old(flags).0.pid(),
            flags.0.flag_frame() == old(flags).0.flag_frame(),
        decreases count - i,
    {
        let ghost entry = hooks@[i as int];
        let ghost previous = flags.table();
        let ghost prefix = flags.0;
        let (prior,stop) = drop_box(flags,&mut hooks[i]);
        proof {
            assert(entry == snapshot[i as int] && prior@.0 == previous);
            assert(callback(snapshot[i as int],prior@));
        }
        if let Some(stop) = stop {
            proof { assert(result.len() == i && i < owner@.hooks@.len() && snapshot[i as int] is Caller); }
            flags.0.resume_stop(stop,owner,Ghost(result),prior,Ghost(initial));
        }
        proof {
            retain(&old(flags).0,&prefix,&flags.0);
            append_receipt(snapshot,result,prior@,initial,i as int);
            result = result.push(prior@);
        }
        i += 1;
    }
    Ghost(result)
}

spec fn retired_stream(stream:Option<Stdio>) -> Seq<u32> {
    if let Some(Stdio::Fd(file)) = stream { seq![file.owned_slot()] } else { Seq::empty() }
}

pub(super) closed spec fn retired_stdio(command:&Command) -> Seq<u32> {
    retired_stream(command.stdin) + retired_stream(command.stdout) + retired_stream(command.stderr)
}

fn drop_stream<K:Runtime>(kernel:&mut K, stream:Option<Stdio>)
    ensures final(kernel).pid() == old(kernel).pid(),
        retains(old(kernel),final(kernel)),
        final(kernel).table() == native_pipes::retire_configured_stream(old(kernel).table(),stream),
        final(kernel).flag_frame() == old(kernel).flag_frame() + retired_stream(stream),
{
    if let Some(Stdio::Fd(file)) = stream {
        kernel.drop_stdio(file);
    }
}

pub(super) fn release<K:Runtime>(kernel:K, mut command:Command)
    -> (r:(K,Ghost<(Seq<Receipt>,DescriptorTable)>))
    ensures complete(command.hooks@,r.1@.0,kernel.table(),r.1@.1),
        retains(&kernel,&r.0),
        r.0.table() == native_pipes::retire_configured_stdio(r.1@.1,&command),
        r.0.pid() == kernel.pid(), r.0.flag_frame() == kernel.flag_frame() + retired_stdio(&command),
{
    let owner = Ghost(command);
    let ghost configured_before = kernel.flag_frame();
    let ghost old_kernel = kernel;
    let mut flags = LinuxFlags::new(kernel);
    let hooks = &mut command.hooks;
    let trace = include!(concat!(env!("NATIVE_ARC"), "/command-callbacks.rs"));
    let mut kernel = flags.0;
    let ghost after_callbacks = kernel.table();
    // Declaration order of the three owned stdio fields in the pinned Command.
    let ghost after_hooks = kernel;
    drop_stream(&mut kernel,command.stdin);
    let ghost after_stdin = kernel;
    drop_stream(&mut kernel,command.stdout);
    let ghost after_stdout = kernel;
    drop_stream(&mut kernel,command.stderr);
    proof {
        retain(&after_hooks,&after_stdin,&after_stdout);
        retain(&after_hooks,&after_stdout,&kernel);
        retain(&old_kernel,&after_hooks,&kernel);
        assert(kernel.flag_frame() =~= configured_before + retired_stdio(&owner@));
    }
    (kernel,Ghost((trace@,after_callbacks)))
}

} // verus!
