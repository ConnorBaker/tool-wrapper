//! Destruction of the pinned Rust command's initialized callback array.

use crate::inheritance::{self, Calls, DescriptorFlags, DescriptorTable, HookFiles, HookTarget};
use crate::native_arc::strong;
use crate::native_commit::{self, Abi, Call, Observations, Reply, current_slots, retain, retains};
use crate::native_direct_output::close_call;
use crate::native_pipes::{
    self, Command, CommandHook, FileDesc, Lease, Stdio, retired_stdio, retired_stream,
};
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
    // Prior owner multiplicity is one for a directly held File. For shared
    // files it is the actual prior count at each Arc decrement.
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

pub(super) open spec fn final_occurrence<F:OpenFile>(owners:Seq<Arc<F>>, priors:Seq<usize>, slot:u32) -> bool {
    exists|index:int| 0 <= index < owners.len()
        && (#[trigger] owners[index]).slot() == slot && priors[index] == 1
}

pub(super) open spec fn retired<F:OpenFile>(owners:Seq<Arc<F>>, priors:Seq<usize>,
    before:DescriptorTable, after:DescriptorTable) -> bool {
    &&& priors.len() == owners.len()
    &&& forall|i:int| 0 <= i < priors.len() ==> #[trigger] priors[i] > 0
    &&& after =~= Map::new(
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
            &&& hook.owned() ==> priors == seq![1usize]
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

// Count references that have not yet reached the ordered slice drop.
// The same slot in two hooks or twice in one hook counts twice.
pub(super) open spec fn owners(hook:CommandHook) -> Seq<Arc<Lease>> {
    match hook { CommandHook::Lease(h) => h.owners(), _ => Seq::empty() }
}

pub(super) closed spec fn pending(hooks:Seq<CommandHook>,i:int,slot:u32) -> nat
    decreases hooks.len()-i,
{
    if i < 0 || i >= hooks.len() { 0 }
    else { strong(owners(hooks[i]),slot) + pending(hooks,i+1,slot) }
}

// Each atomic decrement must include every command owner still pending.
// Other owners can come and go. Only a sibling present at the last local
// decrement determines whether this command retires the descriptor.
pub(super) open spec fn observed_count(local:nat,prior:usize,shared:bool) -> bool {
    local <= prior && (local == 1 ==> (shared <==> prior > 1))
}

pub(super) open spec fn accounted(hooks:Seq<CommandHook>,trace:Seq<Receipt>,slot:u32,shared:bool) -> bool {
    forall|i:int,j:int| 0 <= i < hooks.len() && 0 <= j < owners(hooks[i]).len()
        && (#[trigger] owners(hooks[i])[j]).slot() == slot ==> {
        let local = strong(owners(hooks[i]).skip(j),slot) + pending(hooks,i+1,slot);
        observed_count(local,trace[i].1->Lease_2[j],shared)
    }
}

proof fn last_in_slice<F:OpenFile>(batch:Seq<Arc<F>>,priors:Seq<usize>,slot:u32,shared:bool,later:nat,k:int)
    requires 0 <= k <= batch.len(), priors.len()==batch.len(),
        forall|j:int| 0<=j<batch.len() && (#[trigger] batch[j]).slot()==slot
            ==> observed_count(strong(batch.skip(j),slot)+later,priors[j],shared),
    ensures (exists|j:int| k <= j < batch.len() && (#[trigger] batch[j]).slot()==slot && priors[j]==1)
        <==> (!shared && later==0 && strong(batch.skip(k),slot)>0),
    decreases batch.len()-k,
{
    if k == batch.len() {
        assert(batch.skip(k) =~= Seq::empty());
    } else {
        last_in_slice(batch,priors,slot,shared,later,k+1);
        let head=seq![batch[k]];
        let tail=batch.skip(k+1);
        assert(batch.skip(k) =~= head + tail);
        crate::native_arc::occurrences(head,tail,slot);
        crate::native_arc::one(batch[k],slot);
        let now = batch[k].slot()==slot && priors[k]==1;
        let next = exists|j:int| k+1<=j<batch.len() && (#[trigger] batch[j]).slot()==slot && priors[j]==1;
        assert((exists|j:int| k<=j<batch.len() && (#[trigger] batch[j]).slot()==slot && priors[j]==1)
            <==> (now || next)) by {
            if now { assert(batch[k].slot()==slot); }
            if next {
                let j=choose|j:int| k+1<=j<batch.len() && (#[trigger] batch[j]).slot()==slot && priors[j]==1;
                assert(k<=j && batch[j].slot()==slot);
            }
        }
    }
}

// With no later batch, precisely the slots whose last occurrence
// lacks a sibling disappear. Other bindings keep their flags as well.
pub(super) proof fn batch_lifetime<F:OpenFile>(batch:Seq<Arc<F>>,priors:Seq<usize>,
    before:DescriptorTable,after:DescriptorTable,slot:u32,shared:bool)
    requires retired(batch,priors,before,after),
        forall|j:int| 0<=j<batch.len() && (#[trigger] batch[j]).slot()==slot
            ==> observed_count(strong(batch.skip(j),slot),priors[j],shared),
    ensures if shared || strong(batch,slot)==0 { after.contains_key(slot)==before.contains_key(slot) && (before.contains_key(slot) ==> after[slot]==before[slot]) }
        else { !after.contains_key(slot) },
{
    last_in_slice(batch,priors,slot,shared,0,0);
    assert(batch.skip(0) =~= batch);
    assert(final_occurrence(batch,priors,slot) <==> !shared && strong(batch,slot)>0);
}

pub(super) open spec fn binding(table:DescriptorTable,slot:u32) -> Option<int> {
    if table.contains_key(slot) { Some(table[slot].description) } else { None }
}

pub(super) open spec fn caller_preserves(trace:Seq<Receipt>,slot:u32) -> bool {
    forall|i:int| 0<=i<trace.len() && (#[trigger] trace[i]).1 is Caller
        ==> binding(trace[i].0,slot)==binding(trace[i].2,slot)
}

// Prior built-in drops leave the fresh slot alone. A caller destructor
// only needs to respect this still-owned descriptor, never the whole map.
pub(super) open spec fn before_copy(trace:Seq<Receipt>,i:int,slot:u32,source:Option<int>) -> bool {
    &&& forall|j:int| 0<=j<i && !((#[trigger] trace[j]).1 is Caller) ==> {
        &&& binding(trace[j].0,slot)==binding(trace[j].2,slot)
        &&& trace[j].0.contains_key(slot) ==> trace[j].0[slot]==trace[j].2[slot]
    }
    &&& caller_preserves(trace,slot) ==> forall|j:int| 0<=j<=i ==> binding((#[trigger] trace[j]).0,slot)==source
}

#[verifier::spinoff_prover]
pub(super) proof fn prior_drops(original:&Command,before:DescriptorTable,hooks:Seq<CommandHook>,
    trace:Seq<Receipt>,start:DescriptorTable,end:DescriptorTable,slot:u32,i:int)
    requires inheritance::captured_bindings(original.captures(),before), !before.contains_key(slot),
        complete(hooks,trace,start,end), hooks.len()>=2, hooks.drop_last().drop_last()==original.hooks@,
        0<=i<=original.hooks@.len(),
    ensures before_copy(trace,i,slot,binding(start,slot)),
    decreases i,
{
    if i>0 {
        let j=i-1;
        prior_drops(original,before,hooks,trace,start,end,slot,j);
        assert(hooks[j]==original.hooks@[j]);
        if let CommandHook::Lease(hook)=hooks[j] {
            original.vacant(j,before,slot);
            assert(!final_occurrence(hook.owners(),trace[j].1->Lease_2,slot));
            if hook.armed() {
                let calls=trace[j].1->Lease_0;
                inheritance::project_pass(hook.owners(),trace[j].0,trace[j].1->Lease_1,calls,true,inheritance::pass_result(calls));
            }
        }
        assert(caller_preserves(trace,slot) ==> binding(trace[i].0,slot)==binding(start,slot));
    }
}

// Before the last local occurrence the slot is still held, even if a
// previous hook released this same slot. Flags can change independently.
proof fn disposition(hooks:Seq<CommandHook>,trace:Seq<Receipt>,start:DescriptorTable,finish:DescriptorTable,
    slot:u32,shared:bool,i:int)
    requires complete(hooks,trace,start,finish), 0<=i<=trace.len(),
        caller_preserves(trace,slot), accounted(hooks,trace,slot,shared),
    ensures pending(hooks,0,slot)>=pending(hooks,i,slot),
        binding(if i==0 {start} else {trace[i-1].2},slot)==
        if shared || pending(hooks,0,slot)==0 || pending(hooks,i,slot)>0 {binding(start,slot)} else {None},
    decreases i,
{
    if i>0 {
        let k=i-1;
        disposition(hooks,trace,start,finish,slot,shared,k);
        let step=trace[k];
        let batch=owners(hooks[k]);
        let remaining=pending(hooks,i,slot);
        assert(pending(hooks,k,slot)==strong(batch,slot)+remaining);
        if let CommandHook::Lease(hook)=hooks[k] {
            let marked=step.1->Lease_1;
            let priors=step.1->Lease_2;
            assert(binding(step.0,slot)==binding(marked,slot));
            assert(retired(batch,priors,marked,step.2));
            last_in_slice(batch,priors,slot,shared,remaining,0);
            assert(batch.skip(0) =~= batch);
            assert(final_occurrence(batch,priors,slot) <==>
                !shared && remaining==0 && strong(batch,slot)>0);
        } else {
            assert(batch.len()==0);
            assert(strong(batch,slot)==0);
            assert(binding(step.0,slot)==binding(step.2,slot));
        }
    }
}

// Apply this to the actual command destruction trace on any returning path.
pub(super) proof fn lifetime(command:&Command, trace:Seq<Receipt>, before:DescriptorTable,
    retired_table:DescriptorTable,after:DescriptorTable,slot:u32,shared:bool)
    requires complete(command.hooks@,trace,before,retired_table),
        after==native_pipes::retire_configured_stdio(retired_table,command),
        caller_preserves(trace,slot), accounted(command.hooks@,trace,slot,shared),
        !retired_stdio(command).contains(slot),
    ensures if shared || pending(command.hooks@,0,slot)==0 {
        binding(before,slot)==binding(after,slot)
    } else { !after.contains_key(slot) },
{
    disposition(command.hooks@,trace,before,retired_table,slot,shared,trace.len() as int);
    if let Some(Stdio::Fd(f))=command.stdin { assert(retired_stdio(command)[0]==f.owned_slot()); }
    if let Some(Stdio::Fd(f))=command.stdout {
        assert(retired_stdio(command)[retired_stream(command.stdin).len() as int]==f.owned_slot());
    }
    if let Some(Stdio::Fd(f))=command.stderr { assert(retired_stdio(command).last()==f.owned_slot()); }
    assert(pending(command.hooks@,trace.len() as int,slot)==0);
}

// A separate Rust owner cannot already be an owned stream or lease
// captured in the command. Only the copy is installed on successful dup.
pub(super) open spec fn apart(command:&Command,slot:u32) -> bool {
    &&& !retired_stdio(command).contains(slot)
    &&& forall|i:int| 0 <= i < command.hooks@.len()
        ==> !inheritance::captured(owners(#[trigger] command.hooks@[i]),slot)
}

pub(super) proof fn original_survives<M,E>(
    before:DescriptorTable, original:&Command, command:&Command, lease:Lease, stage:crate::launch::Stage<M,E>,
    retiring:DescriptorTable, trace:Seq<Receipt>, retired_table:DescriptorTable, after:DescriptorTable,
)
    requires apart(original,lease.slot()), original.stdio()==command.stdio(),
        crate::launch::placement(before,retiring,original,command,Some(lease),stage),
        crate::launch::registrations(original,command,true,stage),
        stage is Initial || stage is LeaseFailed || command.hooks@.last() is Supervisor,
        complete(command.hooks@,trace,retiring,retired_table), caller_preserves(trace,lease.slot()),
        after==native_pipes::retire_configured_stdio(retired_table,command),
    ensures binding(before,lease.slot())==binding(after,lease.slot()),
{
    let slot=lease.slot();
    native_pipes::same_stream_owners(original,command);
    let hooks=command.hooks@;
    assert forall|i:int,j:int| 0 <= i < hooks.len() && 0 <= j < owners(hooks[i]).len()
        implies (#[trigger] owners(hooks[i])[j]).slot()!=slot by {
        if i < original.hooks@.len() {
            assert(hooks[i] == original.hooks@[i]);
            assert(!inheritance::captured(owners(original.hooks@[i]),slot));
        } else {
            assert(i==hooks.len()-2);
            assert(hooks[i]==hooks.drop_last().last());
            assert(owners(hooks[i])==command.captures().last());
        }
    }
    assert(accounted(hooks,trace,slot,true));
    lifetime(command,trace,retiring,retired_table,after,slot,true);
}

#[cfg(target_arch = "aarch64")]
pub(super) const ABI: Abi = Abi::Arm;
#[cfg(target_arch = "x86_64")]
pub(super) const ABI: Abi = Abi::X86;

// The private File closes immediately before the owned stdio suffix.
// The reply may be an error. Other kernel references may remain live.
pub(super) open spec fn attempted<K:Observations + ?Sized>(after:&K,start:nat,tail:nat,slot:u32) -> bool {
    let history=after.history();
    let i=history.len()-tail-1;
    let reply=history[i].1;
    &&& start <= i
    &&& history[i].0 == close_call(ABI,slot as i32)
    &&& (reply == Reply::Done || (reply matches Reply::Error(errno) && 0 < errno <= 4095))
    &&& native_commit::released(after.slots_at(i),after.slots_at(i+1),slot as i32,reply)
}

// Even an invalid close has a trace. The call cannot establish ownership.
pub(super) closed spec fn close_attempt<K:Observations + ?Sized>(before:&K,after:&K,fd:u32) -> bool {
    &&& after.history() == before.history().push(after.history().last())
    &&& native_commit::carries_slots(before,after)
    &&& attempted(after,before.history().len(),0,fd)
}

pub(super) closed spec fn closed_owner<K:Observations + ?Sized>(before:&K,after:&K,fd:u32,description:int) -> bool {
    &&& fd <= i32::MAX as u32 && native_commit::borrowed(current_slots(before),fd as i32,description)
    &&& close_attempt(before,after,fd)
}

pub(super) proof fn kept_on_close<K:Observations>(before:&K,after:&K,slot:u32,description:int)
    requires closed_owner(before,after,slot,description),
    ensures retains(before,after), current_slots(after)==current_slots(before).remove(slot),
        after.history()==before.history().push(after.history().last()),
        attempted(after,before.history().len(),0,slot),
{
    assert(before.slots_at(before.history().len() as int)==after.slots_at(before.history().len() as int));
}

pub(super) open spec fn respected<K:Runtime>(trace:Seq<Receipt>) -> bool {
    forall|slot:u32| #[trigger] K::borrowed(slot) ==> caller_preserves(trace,slot)
}

pub(super) trait ArcDrop: SetFd<Lease,FlagFrame=Seq<u32>> + crate::native_stdio_guard::Bounds {
    // The current Arc is the first in the initialized suffix. Its actual
    // prior includes each pending occurrence and any distinct live owners.
    fn fetch_release<F:OpenFile>(&mut self, files:&[Arc<F>], index:usize, live:&mut Vec<Arc<F>>, amount:usize) -> (prior:usize)
        requires index < files.len(), amount == 1,
        ensures {
            let owner = files@[index as int];
            &&& prior > 0 && strong(files@.skip(index as int),owner.slot()) <= prior && *final(live) == *old(live)
            &&& prior == 1 ==> forall|i:int| 0<=i<old(live).len() ==> (#[trigger] old(live)@[i]).slot() != owner.slot()
            &&& final(self).history() == old(self).history().push((
                Call::ArcReleased(owner.slot(),owner.description(),prior),Reply::Done))
        },
            final(self).table() == old(self).table(), final(self).pid() == old(self).pid(),
            final(self).flag_frame() == old(self).flag_frame(),
            native_commit::unchanged_slots(old(self),final(self)),
        no_unwind;

    fn acquire_last<F:OpenFile>(&mut self, owner:&Arc<F>, prior:usize)
        requires prior == 1,
        ensures final(self).table() == old(self).table(),
            final(self).pid() == old(self).pid(),
            final(self).flag_frame() == old(self).flag_frame(),
            native_commit::unchanged_history(old(self),final(self)),
        no_unwind;

    // Linux supplies the actual close reply when the File is dropped.
    fn drop_file<F:OpenFile>(&mut self, owner:&F)
        ensures close_attempt(old(self),final(self),owner.slot()),
            final(self).table() == old(self).table().remove(owner.slot()),
            final(self).pid() == old(self).pid(),
            final(self).flag_frame() == old(self).flag_frame(),
        no_unwind;
}

pub(super) trait Runtime: ArcDrop {
    // Other owners live throughout this invocation. Only a caller-supplied
    // destructor needs an external non-interference contract.
    spec fn borrowed(slot:u32) -> bool;

    // Destructor effects of a caller-supplied stable trait-object identity.
    // A stop observes transfer before the initialized suffix can resume.
    // The current descriptor map is observed here, after the opaque effect.
    fn drop_caller(&mut self, key:Ghost<int>) -> (stop:Option<Stop>)
        ensures forall|slot:u32| #[trigger] Self::borrowed(slot)
                ==> binding(old(self).table(),slot)==binding(final(self).table(),slot),
            final(self).pid() == old(self).pid(),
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

    fn drop_stdio(&mut self,file:FileDesc)
        ensures close_attempt(old(self),final(self),file.owned_slot()),
            final(self).table() == old(self).table().remove(file.owned_slot()),
            final(self).flag_frame() == old(self).flag_frame().push(file.owned_slot()),
            final(self).pid() == old(self).pid(),
        no_unwind;
}

fn release_one<K:ArcDrop,F:OpenFile>(io:&mut K,files:&[Arc<F>], index:usize,live:&mut Vec<Arc<F>>) -> (prior:usize)
    requires index < files.len(),
    ensures prior > 0, strong(files@.skip(index as int),files@[index as int].slot()) <= prior, *final(live) == *old(live),
        prior == 1 ==> forall|i:int| 0<=i<old(live).len() ==> (#[trigger] old(live)@[i]).slot() != files@[index as int].slot(),
        final(io).history().len()==old(io).history().len()+if prior==1 {2int} else {1int},
        sampled(final(io),old(io).history().len() as int,files@[index as int],prior),
        retains(old(io),final(io)),
        final(io).table() == if prior == 1 { old(io).table().remove(files@[index as int].slot()) } else { old(io).table() },
        final(io).pid() == old(io).pid(),
        final(io).flag_frame() == old(io).flag_frame(),
    no_unwind
{
    let owner=&files[index];
    include!(concat!(env!("NATIVE_ARC"), "/drop-occurrence.rs"))
}

proof fn summarize<F:OpenFile>(owners:Seq<Arc<F>>,log:Seq<usize>,owner:Arc<F>,prior:usize,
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
}

// Every occurrence observes a positive prior at its own decrement.
// A last owner alone adds the immediate Linux close, including its reply.
pub(super) open spec fn sampled<K:Observations,F:OpenFile>(io:&K,i:int,owner:Arc<F>,prior:usize) -> bool {
    let h=io.history();
    &&& 0<=i<h.len() && prior>0
    &&& h[i]==(Call::ArcReleased(owner.slot(),owner.description(),prior),Reply::Done)
    &&& io.slots_at(i)==io.slots_at(i+1)
    &&& prior==1 ==> i+1<h.len() && attempted(io,(i+1) as nat,(h.len()-i-2) as nat,owner.slot())
}

// Each earlier last release contributes one more event to the prefix.
pub(super) open spec fn extent(priors:Seq<usize>) -> int {
    priors.len() as int+priors.filter(|p:usize| p==1).len()
}

pub(super) open spec fn decrements<K:Observations,F:OpenFile>(
    before:&K,after:&K,owners:Seq<Arc<F>>,priors:Seq<usize>,
) -> bool {
    &&& retains(before,after) && priors.len()==owners.len()
    &&& after.history().len()==before.history().len()+extent(priors)
    &&& forall|i:int| 0<=i<owners.len() ==>
        sampled(after,before.history().len()+extent(priors.take(i)),#[trigger] owners[i],priors[i])
}

proof fn append_decrement<K:Observations,F:OpenFile>(
    start:&K,before:&K,after:&K,owners:Seq<Arc<F>>,priors:Seq<usize>,owner:Arc<F>,prior:usize,
)
    requires decrements(start,before,owners,priors), retains(before,after),
        after.history().len()==before.history().len()+if prior==1 {2int} else {1int},
        sampled(after,before.history().len() as int,owner,prior),
    ensures decrements(start,after,owners.push(owner),priors.push(prior)),
{
    retain(start,before,after);
    priors.lemma_filter_push(prior,|p:usize| p==1);
    let files=owners.push(owner);
    let counts=priors.push(prior);
    assert forall|i:int| 0<=i<files.len() implies
        sampled(after,start.history().len()+extent(counts.take(i)),#[trigger] files[i],counts[i]) by {
        if i<owners.len() {
            let j=start.history().len()+extent(priors.take(i));
            assert(files[i]==owners[i] && counts[i]==priors[i]);
            assert(counts.take(i) =~= priors.take(i));
            assert(after.history()[j]==before.history()[j]);
            assert(after.slots_at(j)==before.slots_at(j));
            assert(after.slots_at(j+1)==before.slots_at(j+1));
            if priors[i]==1 {
                assert(after.history()[j+1]==before.history()[j+1]);
                assert(after.slots_at(j+2)==before.slots_at(j+2));
            }
        } else { assert(counts.take(i) =~= priors); }
    }
}

pub(super) open spec fn kept<F:OpenFile>(live:Seq<Arc<F>>,start:DescriptorTable,after:DescriptorTable) -> bool {
    forall|j:int| 0<=j<live.len() ==> {
        let fd=(#[trigger] live[j]).slot();
        start.contains_key(fd) ==> after.contains_key(fd) && after[fd]==start[fd]
    }
}

// The raw prior can include external siblings. It cannot exclude any
// occurrence whose turn in this slice has not yet arrived.
pub(super) open spec fn includes_pending<F:OpenFile>(owners:Seq<Arc<F>>,priors:Seq<usize>) -> bool {
    forall|i:int| 0<=i<priors.len() ==> strong(owners.skip(i),owners[i].slot()) <= #[trigger] priors[i]
}

pub(super) fn release_arcs<K:ArcDrop,F:OpenFile>(io:&mut K, owners:&[Arc<F>],live:&mut Vec<Arc<F>>) -> (r:Ghost<Seq<usize>>)
    ensures *final(live)==*old(live), kept(old(live)@,old(io).table(),final(io).table()),
        retired(owners@,r@,old(io).table(),final(io).table()),
        decrements(old(io),final(io),owners@,r@), includes_pending(owners@,r@),
        final(io).pid() == old(io).pid(),
        final(io).flag_frame() == old(io).flag_frame(),
    no_unwind
{
    let ghost initial = io.table();
    let ghost status = Seq::<usize>::empty();
    let mut i = 0;
    while i < owners.len()
        invariant i <= owners.len(), *live==*old(live), kept(old(live)@,initial,io.table()),
            retired(owners@.take(i as int),status,initial,io.table()),
            decrements(old(io),io,owners@.take(i as int),status), includes_pending(owners@,status),
            io.pid() == old(io).pid(),
            io.flag_frame() == old(io).flag_frame(),
        decreases owners.len() - i,
    {
        let ghost before = io.table();
        let ghost prefix = *io;
        let prior = release_one(io,owners,i,live);
        proof {
            append_decrement(old(io),&prefix,io,owners@.take(i as int),status,owners@[i as int],prior);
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
        r.0@.1 is Caller ==> (forall|slot:u32| #[trigger] K::borrowed(slot)
            ==> binding(r.0@.0,slot)==binding(r.0@.2,slot)),
        *old(entry) is Supervisor ==> final(flags).0 == old(flags).0,
        *old(entry) matches CommandHook::Lease(hook) ==> hook.owned() && !hook.armed() ==>
            closed_copy(&final(flags).0,old(flags).0.history().len(),0,hook.owners()[0].slot(),r.0@),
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
            proof { use_type_invariant(&*flags); flags.0.descriptor_cut(); }
            let prior = match hook.retained() {
                HookFiles::Shared(files) => release_arcs(&mut flags.0,files,&mut Vec::new()),
                HookFiles::Owned(file) => {
                    flags.0.drop_file(file);
                    let ghost count=seq![1usize];
                    proof { assert(hook.owners()[0].slot()==file.slot()); }
                    Ghost(count)
                },
            };
            proof { retain(&old(flags).0,&before_close,&flags.0); }
            (Ghost(Effect::Lease(calls,marked,prior@)),None)
        },
        CommandHook::Restore(_) => (Ghost(Effect::Restore),None),
        CommandHook::Supervisor(_) => (Ghost(Effect::Supervisor),None),
    };
    (Ghost((before,result@,flags.table())),stop)
}

proof fn append_receipt<K:Runtime>(hooks:Seq<CommandHook>, trace:Seq<Receipt>, receipt:Receipt,
    initial:DescriptorTable, index:int)
    requires complete(hooks.take(index),trace,initial,receipt.0),
        0 <= index < hooks.len(), callback(hooks[index],receipt), stopped(receipt) is None,
        respected::<K>(trace), receipt.1 is Caller ==> (forall|slot:u32| #[trigger] K::borrowed(slot)
            ==> binding(receipt.0,slot)==binding(receipt.2,slot)),
    ensures complete(hooks.take(index+1),trace.push(receipt),initial,receipt.2),
        respected::<K>(trace.push(receipt)),
{
    let next = trace.push(receipt);
    assert forall|j:int| 0 <= j < next.len() implies {
        let step = #[trigger] next[j];
        &&& callback(hooks.take(index+1)[j],step)
        &&& step.1 is Caller ==> forall|slot:u32| #[trigger] K::borrowed(slot)
            ==> binding(step.0,slot)==binding(step.2,slot)
        &&& stopped(step) is None
        &&& step.0 == if j == 0 { initial } else { next[j-1].2 }
    } by {
        if j < index {
            assert(next[j] == trace[j]);
            assert(hooks.take(index+1)[j] == hooks.take(index)[j]);
        } else { assert(next[j] == receipt); }
    }
}

// Only the inert supervisor follows the private lease. Earlier callbacks
// and their observed strong counts need no extra restrictions.
pub(super) open spec fn closed_copy<K:Runtime>(after:&K,start:nat,tail:nat,slot:u32,step:Receipt) -> bool {
    let i=after.history().len()-tail-1;
    &&& step.1 matches Effect::Lease(calls,_,priors) && calls.len()==0 && priors==seq![1usize]
    &&& step.2 =~= step.0.remove(slot) && !after.table().contains_key(slot)
    &&& binding(step.0,slot) == binding(crate::native_directory::descriptors(after.slots_at(i)),slot)
    &&& attempted(after,start,tail,slot)
}

pub(super) open spec fn private_retired<K:Runtime>(hooks:Seq<CommandHook>,trace:Seq<Receipt>,after:&K,start:nat,tail:nat) -> bool {
    let i=hooks.len()-2;
    i>=0 && hooks.last() is Supervisor ==> (hooks[i] matches CommandHook::Lease(hook) ==>
        hook.owned() && !hook.armed() ==> closed_copy(after,start,tail,hook.owners()[0].slot(),trace[i]))
}

// The language's [T] drop glue visits exactly the initialized slice, from
// first to last. The Vec source below determines which slice that means.
fn drop_slice<K:Runtime>(flags:&mut LinuxFlags<K,Lease>, hooks:&mut Vec<CommandHook>, count:usize,
    owner:Ghost<Command>) -> (trace:Ghost<Seq<Receipt>>)
    requires count <= old(hooks).len(), owner@.hooks@ == old(hooks)@,
    ensures count==owner@.hooks@.len() ==> private_retired(owner@.hooks@,trace@,&final(flags).0,old(flags).0.history().len(),0),
        respected::<K>(trace@), complete(old(hooks)@.take(count as int),trace@,old(flags).table(),final(flags).table()),
        retains(&old(flags).0,&final(flags).0),
        final(flags).0.pid() == old(flags).0.pid(),
        final(flags).0.flag_frame() == old(flags).0.flag_frame(),
{
    hide(native_commit::released); hide(callback);
    let ghost initial = flags.table();
    let ghost snapshot = hooks@;
    let ghost result = Seq::<Receipt>::empty();
    let mut i = 0;
    while i < count
        invariant i <= count <= hooks.len(), hooks@.len() == snapshot.len(), owner@.hooks@ == snapshot,
            forall|j:int| i <= j < hooks@.len() ==> #[trigger] hooks@[j] == snapshot[j],
            i+1>=snapshot.len() ==> private_retired(snapshot,result,&flags.0,old(flags).0.history().len(),0),
            respected::<K>(result), complete(snapshot.take(i as int),result,initial,flags.table()),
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
            let k=snapshot.len()-2;
            if 0 <= k < i {
                assert(result.push(prior@)[k]==result[k]);
                assert(entry==snapshot.last());
            }
        }
        if let Some(stop) = stop {
            proof { assert(result.len() == i && i < owner@.hooks@.len() && snapshot[i as int] is Caller); }
            flags.0.resume_stop(stop,owner,Ghost(result),prior,Ghost(initial));
        }
        proof {
            retain(&old(flags).0,&prefix,&flags.0);
            append_receipt::<K>(snapshot,result,prior@,initial,i as int);
            result = result.push(prior@);
        }
        i += 1;
    }
    Ghost(result)
}

fn drop_stream<K:Runtime>(kernel:&mut K, stream:Option<Stdio>)
    ensures final(kernel).pid() == old(kernel).pid(),
        retains(old(kernel),final(kernel)),
        final(kernel).table() == native_pipes::retire_configured_stream(old(kernel).table(),stream),
        final(kernel).flag_frame() == old(kernel).flag_frame() + retired_stream(stream),
        final(kernel).history().len()==old(kernel).history().len()+retired_stream(stream).len(),
        stream matches Some(Stdio::Fd(file)) ==> {
            &&& close_attempt(old(kernel),final(kernel),file.owned_slot())
            &&& file.owned_slot() <= i32::MAX && native_commit::borrowed(current_slots(old(kernel)),file.owned_slot() as i32,file.owned_description())
                ==> closed_owner(old(kernel),final(kernel),file.owned_slot(),file.owned_description())
        },
{
    if let Some(Stdio::Fd(file)) = stream {
        kernel.drop_stdio(file);
    }
}

pub(super) fn release<K:Runtime>(kernel:K, mut command:Command)
    -> (r:(K,Ghost<(Seq<Receipt>,DescriptorTable)>))
    ensures private_retired(command.hooks@,r.1@.0,&r.0,kernel.history().len(),retired_stdio(&command).len()),
        respected::<K>(r.1@.0), complete(command.hooks@,r.1@.0,kernel.table(),r.1@.1),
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
        let cut=after_hooks.history().len();
        assert(kernel.history().len()==cut+retired_stdio(&owner@).len());
        if cut>0 { assert(kernel.history()[cut-1] == after_hooks.history().last()); }
    }
    (kernel,Ghost((trace@,after_callbacks)))
}

// A single allocation appears twice in one capture and once in a later one.
// Another owner may drop between the two destructors. With no surviving
// sibling, both [3,2],[1] and [4,3],[1] retire the slot on the last drop.
fn repeated_owner(line:crate::command_runtime::CommandLine,shared:bool,transient:bool)
    -> (w:Ghost<(Command,Seq<Receipt>)>)
    ensures ({
        let (cmd,t)=w@;
        &&& t.len()==2 && pending(cmd.hooks@,0,7)==3
        &&& complete(cmd.hooks@,t,t[0].0,t[1].2)
        &&& (t[0].1,t[1].1) matches (Effect::Lease(_,_,p),Effect::Lease(_,_,q))
            && p.len()==2 && q.len()==1 && p[1]==q[0]+if transient {2int} else {1int}
        &&& accounted(cmd.hooks@,t,7,shared) && !accounted(cmd.hooks@,t,7,!shared)
        &&& binding(t[0].0,7)==Some(21) && binding(t[0].2,7)==Some(21)
        &&& binding(t[1].2,7)==if shared {Some(21)} else {None}
    }),
{
    let sibling;
    let mut command=Command::from_tool(line,false,None,None,Ghost(0));
    {
        let owner=Arc::new(Lease::opened_directory(7,Ghost(21)));
        let pair=[Arc::clone(&owner),Arc::clone(&owner)];
        command.hooks.push(CommandHook::Lease(inheritance::Hook::capture(&pair)));
        command.hooks.push(CommandHook::Lease(inheritance::Hook::capture(&[Arc::clone(&owner)])));
        sibling=if shared {Some(owner)} else {None};
    }
    let ghost trace;
    proof {
        let before=map![7u32 => inheritance::Descriptor { description:21, close_on_exec:true }];
        let after=if shared {before} else {before.remove(7)};
        let hooks=command.hooks@;
        let a=owners(hooks[0]);
        let b=owners(hooks[1]);
        let n=if sibling is Some {2usize} else {1usize};
        let base=n+if transient {1int} else {0int};
        let first=seq![(base+2) as usize,(base+1) as usize];
        let last=seq![n];
        trace=seq![(before,Effect::Lease(Seq::empty(),before,first),before),
                   (before,Effect::Lease(Seq::empty(),before,last),after)];
        assert(a =~= b+b);
        assert(b =~= seq![a[0]]);
        assert(a.skip(0) =~= a && a.skip(1) =~= b && b.skip(0) =~= b);
        crate::native_arc::one(a[0],7);
        crate::native_arc::occurrences(b,b,7);
        reveal_with_fuel(pending,4);
        assert(accounted(hooks,trace,7,shared));
        assert(complete(hooks,trace,before,after));
        disposition(hooks,trace,before,after,7,shared,1);
        lifetime(&command,trace,before,after,after,7,shared);
    }
    Ghost((command,trace))
}

} // verus!
