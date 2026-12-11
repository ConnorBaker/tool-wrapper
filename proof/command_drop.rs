//! Destruction of the pinned Rust command's initialized callback array.

use crate::inheritance::{self, Calls, DescriptorFlags, DescriptorTable};
use crate::native_pipes::{Command, CommandHook, Lease};
use crate::native_wait::Error;
use crate::public_exec::installed_drop;
use crate::response_stage::{LinuxFlags, SetFd};
use crate::staged::OpenFile;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub(super) enum Effect {
    Caller(int),
    Lease(Calls<Error>, DescriptorTable, Seq<usize>),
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

spec fn callback(entry:CommandHook, step:Receipt) -> bool {
    match (entry,step.1) {
        (CommandHook::Caller(key),Effect::Caller(caller)) => key@ == caller,
        (CommandHook::Lease(hook),Effect::Lease(calls,marked,priors)) => {
            &&& if hook.armed() {
                inheritance::flag_pass(hook.owners(),step.0,marked,calls,true,inheritance::pass_result(calls))
                    && calls.len() == hook.owners().len()
            } else { calls.len() == 0 && marked == step.0 }
            &&& retired(hook.owners(),priors,marked,step.2)
        },
        _ => false,
    }
}

pub(super) closed spec fn complete(hooks:Seq<CommandHook>, trace:Seq<Receipt>,
    initial:DescriptorTable, final_table:DescriptorTable) -> bool {
    &&& trace.len() == hooks.len()
    &&& forall|i:int| 0 <= i < trace.len() ==> {
        let step = #[trigger] trace[i];
        &&& callback(hooks[i],step)
        &&& step.0 == if i == 0 { initial } else { trace[i-1].2 }
    }
    &&& final_table == if trace.len() == 0 { initial } else { trace.last().2 }
}

pub(super) trait Runtime: SetFd<Lease> {
    // Destructor effects of a caller-supplied stable trait-object identity.
    // This operation describes a returning destructor at this ordinal.
    fn drop_caller(&mut self, key:Ghost<int>)
        ensures final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
        no_unwind;

    // The actual atomic decrement's prior in the modification order.
    fn fetch_release(&mut self, owner:&Arc<Lease>, amount:usize) -> (prior:usize)
        requires amount == 1,
        ensures prior > 0, final(self).table() == old(self).table(),
            final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
        no_unwind;

    fn acquire_last(&mut self, owner:&Arc<Lease>, prior:usize)
        requires prior == 1,
        ensures final(self).table() == old(self).table(),
            final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
        no_unwind;

    // The final owned File consumes its numeric slot on Linux release.
    fn drop_file(&mut self, owner:&Arc<Lease>, prior:usize)
        requires prior == 1,
        ensures final(self).table() == old(self).table().remove(owner.slot()),
            final(self).pid() == old(self).pid(), final(self).changes() == old(self).changes(),
        no_unwind;
}

fn release_one<K:Runtime>(io:&mut K,owner:&Arc<Lease>) -> (prior:usize)
    ensures prior > 0,
        final(io).table() == if prior == 1 { old(io).table().remove(owner.slot()) } else { old(io).table() },
        final(io).pid() == old(io).pid(), final(io).changes() == old(io).changes(),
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
        final(io).pid() == old(io).pid(), final(io).changes() == old(io).changes(),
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
            io.pid() == old(io).pid(), io.changes() == old(io).changes(),
        decreases owners.len() - i,
    {
        let ghost before = io.table();
        let prior = release_one(io,&owners[i]);
        proof {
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
    -> (r:Ghost<Receipt>)
    requires !(*old(entry) is Supervisor),
    ensures r@.0 == old(flags).table(), r@.2 == final(flags).table(),
        callback(*old(entry),r@), final(flags).0.pid() == old(flags).0.pid(),
{
    proof { use_type_invariant(&*flags); }
    let ghost before = flags.table();
    let result = match entry {
        CommandHook::Caller(key) => {
            flags.0.drop_caller(*key);
            Ghost(Effect::Caller(key@))
        },
        CommandHook::Lease(hook) => {
            flags.begin();
            let _ = installed_drop(hook,flags);
            let ghost marked = flags.table();
            let ghost calls = flags.calls();
            proof { use_type_invariant(&*flags); }
            let prior = release_arcs(&mut flags.0,hook.retained());
            Ghost(Effect::Lease(calls,marked,prior@))
        },
        CommandHook::Supervisor(_) => unreachable!(),
    };
    Ghost((before,result@,flags.table()))
}

// The language's [T] drop glue visits exactly the initialized slice, from
// first to last. The Vec source below determines which slice that means.
fn drop_slice<K:Runtime>(flags:&mut LinuxFlags<K,Lease>, hooks:&mut Vec<CommandHook>, count:usize)
    -> (trace:Ghost<Seq<Receipt>>)
    requires count <= old(hooks).len(),
        forall|i:int| 0 <= i < count ==> !(#[trigger] old(hooks)@[i] is Supervisor),
    ensures complete(old(hooks)@.take(count as int),trace@,old(flags).table(),final(flags).table()),
        final(flags).0.pid() == old(flags).0.pid(),
{
    let ghost initial = flags.table();
    let ghost snapshot = hooks@;
    let ghost result = Seq::<Receipt>::empty();
    let mut i = 0;
    while i < count
        invariant i <= count <= hooks.len(), hooks@.len() == snapshot.len(),
            forall|j:int| i <= j < hooks@.len() ==> #[trigger] hooks@[j] == snapshot[j],
            forall|j:int| 0 <= j < count ==> !(#[trigger] snapshot[j] is Supervisor),
            complete(snapshot.take(i as int),result,initial,flags.table()),
            flags.0.pid() == old(flags).0.pid(),
        decreases count - i,
    {
        let prior = drop_box(flags,&mut hooks[i]);
        proof {
            let next = result.push(prior@);
            assert forall|j:int| 0 <= j < next.len() implies {
                let step = #[trigger] next[j];
                &&& callback(snapshot.take(i as int + 1)[j],step)
                &&& step.0 == if j == 0 { initial } else { next[j-1].2 }
            } by {
                if j < i {
                    assert(prior@.0 == if i == 0 { initial } else { result.last().2 });
                    assert(next[j] == result[j]);
                    assert(snapshot.take(i as int + 1)[j] == snapshot.take(i as int)[j]);
                } else { assert(next[j] == prior@); }
            }
            result = next;
        }
        i += 1;
    }
    Ghost(result)
}

pub(super) fn drop_callbacks<K:Runtime>(kernel:K, mut command:Command)
    -> (r:(K,Ghost<Seq<Receipt>>))
    requires forall|i:int| 0 <= i < command.hooks@.len() ==> !(#[trigger] command.hooks@[i] is Supervisor),
    ensures complete(command.hooks@,r.1@,kernel.table(),r.0.table()), r.0.pid() == kernel.pid(),
{
    let mut flags = LinuxFlags::new(kernel);
    let hooks = &mut command.hooks;
    let trace = include!(concat!(env!("NATIVE_ARC"), "/command-callbacks.rs"));
    (flags.0,trace)
}

} // verus!
