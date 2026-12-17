//! Destruction of the pinned Rust command's initialized callback array.

use crate::inheritance::{self, Calls, DescriptorFlags, DescriptorTable, HookFiles, HookTarget};
use crate::native_commit::{self, Abi, Call, Observations, Reply, current_slots, retain, retains};
use crate::native_direct_output::close_call;
use crate::native_pipes::{
    self, Command, CommandHook, FileDesc, Lease, Stdio, retired_stdio, retired_stream,
};
use crate::native_wait::Error;
use crate::response_stage::{LinuxFlags, SetFd};
use crate::staged::OpenFile;
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub(super) enum Effect {
    Caller(int,Option<Stop>),
    Restore,
    Lease(Calls<Error>, DescriptorTable),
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

// Retirement frames every slot outside the captured owners.
pub(super) open spec fn retirement_frame<F:OpenFile>(files:Seq<F>,before:DescriptorTable,after:DescriptorTable) -> bool {
    &&& after.submap_of(before)
    &&& forall|slot:u32| #[trigger] before.contains_key(slot) && !inheritance::captured(files,slot)
        ==> after.contains_key(slot)
}

pub(super) closed spec fn callback(entry:CommandHook, step:Receipt) -> bool {
    match (entry,step.1) {
        (CommandHook::Caller(key),Effect::Caller(caller,_)) => key@ == caller,
        (CommandHook::Lease(hook),Effect::Lease(calls,marked)) => {
            &&& if hook.armed() {
                inheritance::flag_pass(hook.owners(),step.0,marked,calls,true,inheritance::pass_result(calls))
                    && calls.len() == hook.owners().len()
            } else { calls.len() == 0 && marked == step.0 }
            &&& match hook.owner_storage() {
                HookFiles::Many(_) => retirement_frame(hook.owners(),marked,step.2)
                    && (forall|i:int| 0<=i<hook.owners().len() ==> !step.2.contains_key((#[trigger] hook.owners()[i]).slot())),
                HookFiles::Owned(file) => step.2 == marked.remove(file.slot()),
            }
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

pub(super) proof fn last_hook_releases(
    hooks:Seq<CommandHook>,trace:Seq<Receipt>,initial:DescriptorTable,finish:DescriptorTable,
    files:Seq<Lease>,
)
    requires complete(hooks,trace,initial,finish), hooks.len()>0,
        hooks.last() matches CommandHook::Lease(hook) && hook.owners()==files,
    ensures forall|i:int| 0<=i<files.len() ==> !finish.contains_key((#[trigger] files[i]).slot()),
{
    let last = hooks.len()-1;
    let step = trace[last];
    let hook = hooks[last]->Lease_0;
    assert(trace.last()==step && finish==step.2);
    assert(callback(hooks[last],step));
    if let HookFiles::Owned(file) = hook.owner_storage() {
        assert(files==seq![file]);
    }
}

pub(super) open spec fn owners(hook:CommandHook) -> Seq<Lease> {
    match hook { CommandHook::Lease(h) => h.owners(), _ => Seq::empty() }
}

pub(super) open spec fn binding(table:DescriptorTable,slot:u32) -> Option<int> {
    if table.contains_key(slot) { Some(table[slot].description) } else { None }
}

pub(super) open spec fn caller_preserves(trace:Seq<Receipt>,slot:u32) -> bool {
    forall|i:int| 0<=i<trace.len() && (#[trigger] trace[i]).1 is Caller
        ==> binding(trace[i].0,slot)==binding(trace[i].2,slot)
}

proof fn uncaptured(entry:CommandHook,step:Receipt,slot:u32)
    requires callback(entry,step), !(entry is Caller), !inheritance::captured(owners(entry),slot),
    ensures binding(step.0,slot)==binding(step.2,slot),
        step.0.contains_key(slot) ==> step.2.contains_key(slot) && step.0[slot]==step.2[slot],
{
    if let CommandHook::Lease(hook)=entry {
        let (calls,marked)=(step.1->Lease_0,step.1->Lease_1);
        if hook.armed() {
            inheritance::project_pass(hook.owners(),step.0,marked,calls,true,inheritance::pass_result(calls));
        }
        if let HookFiles::Owned(file)=hook.owner_storage() {
            assert(hook.owners()==seq![file]);
            if file.slot()==slot {
                assert(hook.owners()[0].slot()==slot);
                assert(inheritance::captured(hook.owners(),slot));
            }
        }
    }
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
        if !(hooks[j] is Caller) {
            if hooks[j] is Lease { original.vacant(j,before,slot); }
            uncaptured(hooks[j],trace[j],slot);
        }
        assert(caller_preserves(trace,slot) ==> binding(trace[i].0,slot)==binding(start,slot));
    }
}

proof fn preserved_binding(hooks:Seq<CommandHook>,trace:Seq<Receipt>,start:DescriptorTable,finish:DescriptorTable,
    slot:u32,i:int)
    requires complete(hooks,trace,start,finish), 0<=i<=trace.len(), caller_preserves(trace,slot),
        forall|j:int| 0<=j<hooks.len() ==> !inheritance::captured(owners(#[trigger] hooks[j]),slot),
    ensures if i==0 { true } else { binding(trace[i-1].2,slot)==binding(start,slot) },
    decreases i,
{
    if i>0 {
        preserved_binding(hooks,trace,start,finish,slot,i-1);
        if !(hooks[i-1] is Caller) { uncaptured(hooks[i-1],trace[i-1],slot); }
    }
}

// A separate Rust owner cannot already be an owned stream or lease
// captured in the command. Only the copy is installed on successful dup.
pub(super) open spec fn apart(command:&Command,slot:u32) -> bool {
    &&& !retired_stdio(command).contains(slot)
    &&& forall|i:int| 0 <= i < command.hooks@.len()
        ==> !inheritance::captured(owners(#[trigger] command.hooks@[i]),slot)
}

// Registration can add only the fresh copy and a supervisor without owners.
#[verifier::spinoff_prover]
proof fn placement_preserves_lease<M,E>(
    before:DescriptorTable, original:&Command, command:&Command, lease:Lease,
    stage:crate::launch::Stage<M,E>, retiring:DescriptorTable,
)
    requires apart(original,lease.slot()),
        crate::launch::placement(before,retiring,original,command,Some(lease),stage),
        crate::launch::registrations(original,command,true,stage),
        stage is Initial || stage is LeaseFailed || command.hooks@.last() is Supervisor,
    ensures binding(before,lease.slot())==binding(retiring,lease.slot()),
        forall|i:int| 0<=i<command.hooks@.len() ==> !inheritance::captured(owners(#[trigger] command.hooks@[i]),lease.slot()),
{
    let slot=lease.slot();
    let hooks=command.hooks@;
    if !(stage is Initial || stage is LeaseFailed) {
        let copy=command.captures().last()[0];
        assert(copy.slot()!=slot);
        assert(owners(hooks.drop_last().last())==seq![copy]);
    }
    assert forall|i:int| 0<=i<hooks.len() implies !inheritance::captured(owners(#[trigger] hooks[i]),slot) by {
        if i<original.hooks@.len() {
            assert(hooks[i]==original.hooks@[i]);
        } else if i==hooks.len()-2 {
            assert(hooks[i]==hooks.drop_last().last());
        } else {
            assert(hooks[i]==hooks.last());
        }
    }
}

proof fn stdio_preserves_slot(table:DescriptorTable,command:&Command,slot:u32)
    requires !retired_stdio(command).contains(slot),
    ensures binding(table,slot)==binding(native_pipes::retire_configured_stdio(table,command),slot),
{
    if let Some(Stdio::Fd(f))=command.stdin { assert(retired_stdio(command)[0]==f.owned_slot()); }
    if let Some(Stdio::Fd(f))=command.stdout {
        assert(retired_stdio(command)[retired_stream(command.stdin).len() as int]==f.owned_slot());
    }
    if let Some(Stdio::Fd(f))=command.stderr { assert(retired_stdio(command).last()==f.owned_slot()); }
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
    placement_preserves_lease(before,original,command,lease,stage,retiring);
    preserved_binding(command.hooks@,trace,retiring,retired_table,slot,trace.len() as int);
    native_pipes::same_stream_owners(original,command);
    stdio_preserves_slot(retired_table,command,slot);
}

#[cfg(target_arch = "aarch64")]
pub(super) const ABI: Abi = Abi::Arm;
#[cfg(target_arch = "x86_64")]
pub(super) const ABI: Abi = Abi::X86;

// The private File closes immediately before the owned stdio suffix.
// The reply may be an error. Other kernel references may remain live.
pub(super) open spec fn attempted<K:Observations + ?Sized>(after:&K,start:nat,tail:nat,slot:u32) -> bool {
    let i=after.history().len()-tail-1;
    start <= i && close_at(after,i,slot)
}

pub(super) open spec fn close_at<K:Observations + ?Sized>(after:&K,i:int,slot:u32) -> bool {
    let reply=after.history()[i].1;
    &&& 0 <= i < after.history().len()
    &&& after.history()[i].0 == close_call(ABI,slot as i32)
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
        attempted(after,before.history().len(),0,slot), close_attempt(before,after,slot),
{
    assert(before.slots_at(before.history().len() as int)==after.slots_at(before.history().len() as int));
}

pub(super) open spec fn respected<K:Runtime>(trace:Seq<Receipt>) -> bool {
    forall|slot:u32| #[trigger] K::borrowed(slot) ==> caller_preserves(trace,slot)
}

// Consuming the initialized File vector closes its owners in order.
pub(super) open spec fn batch_close<K:Observations + ?Sized,F:OpenFile>(io:&K,files:Seq<F>,start:int,end:int) -> bool {
    &&& 0<=start<=end<=io.history().len()
    &&& end==start+files.len()
    &&& forall|i:int| 0<=i<files.len() ==> close_at(io,start+i,(#[trigger] files[i]).slot())
}

proof fn carried_batch_close<K:Observations,F:OpenFile>(before:&K,after:&K,files:Seq<F>,start:int,end:int)
    requires retains(before,after), batch_close(before,files,start,end),
    ensures batch_close(after,files,start,end),
{
    assert forall|i:int| 0<=i<files.len() implies close_at(after,start+i,(#[trigger] files[i]).slot()) by {
        let j=start+i;
        assert(close_at(before,j,files[i].slot()));
        assert(after.history()[j]==before.history()[j]);
        assert(after.slots_at(j)==before.slots_at(j));
        assert(after.slots_at(j+1)==before.slots_at(j+1));
    }
}

pub(super) proof fn append_close<K:Observations,F:OpenFile>(before:&K,after:&K,files:Seq<F>,file:F,start:int)
    requires batch_close(before,files,start,before.history().len() as int), close_attempt(before,after,file.slot()),
    ensures batch_close(after,files.push(file),start,after.history().len() as int), retains(before,after),
{
    let cut=before.history().len() as int;
    carried_batch_close(before,after,files,start,cut);
    assert forall|i:int| 0<=i<files.push(file).len() implies
        close_at(after,start+i,(#[trigger] files.push(file)[i]).slot()) by {
        if i<files.len() { assert(files.push(file)[i]==files[i]); }
        else { assert(files.push(file)[i]==file); }
    }
}

pub(super) trait Runtime: SetFd<Lease,FlagFrame=Seq<u32>> + crate::native_stdio_guard::Bounds {
    // Pinned Vec drop visits the initialized File owners in order.
    fn drop_batch(&mut self, files:Vec<Lease>)
        ensures retains(old(self),final(self)),
            final(self).pid()==old(self).pid(), final(self).flag_frame()==old(self).flag_frame(),
            batch_close(final(self),files@,old(self).history().len() as int,final(self).history().len() as int),
            retirement_frame(files@,old(self).table(),final(self).table()),
            forall|i:int| 0<=i<files.len() ==> !final(self).table().contains_key((#[trigger] files@[i]).slot()),
        no_unwind;

    // File owns its close attempt even if Linux reports an error.
    fn drop_file(&mut self, owner:Lease)
        ensures close_attempt(old(self),final(self),owner.slot()),
            final(self).table() == old(self).table().remove(owner.slot()),
            final(self).pid() == old(self).pid(), final(self).flag_frame() == old(self).flag_frame(),
        no_unwind;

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

fn drop_box<K:Runtime>(flags:&mut LinuxFlags<K,Lease>, entry:CommandHook)
    -> (r:(Ghost<Receipt>,Option<Stop>))
    ensures r.0@.0 == old(flags).table(), r.0@.2 == final(flags).table(),
        r.0@.1 is Caller ==> (forall|slot:u32| #[trigger] K::borrowed(slot)
            ==> binding(r.0@.0,slot)==binding(r.0@.2,slot)),
        entry is Supervisor ==> final(flags).0 == old(flags).0,
        entry matches CommandHook::Lease(hook) ==> hook.owned() && !hook.armed() ==>
            closed_copy(&final(flags).0,old(flags).0.history().len(),0,hook.owners()[0].slot(),r.0@),
        callback(entry,r.0@), final(flags).0.pid() == old(flags).0.pid(),
        retains(&old(flags).0,&final(flags).0),
        r.1 is Some ==> entry is Caller, stopped(r.0@) == r.1,
        final(flags).0.flag_frame() == old(flags).0.flag_frame(),
{
    proof { use_type_invariant(&*flags); }
    let ghost before = flags.table();
    let ghost snapshot = entry;
    let (result,stop) = match entry {
        CommandHook::Caller(key) => {
            let stop = flags.0.drop_caller(key);
            (Ghost(Effect::Caller(key@,stop)),stop)
        },
        CommandHook::Lease(mut hook) => {
            flags.begin();
            let _ = hook.restore(flags);
            let ghost marked = flags.table();
            let ghost calls = flags.calls();
            let ghost before_close = flags.0;
            proof { use_type_invariant(&*flags); flags.0.descriptor_cut(); }
            let retained=hook.into_retained();
            proof { assert(retained==snapshot->Lease_0.owner_storage()); }
            match retained {
                HookFiles::Many(files) => {
                    proof { assert(files@==snapshot->Lease_0.owners()); }
                    flags.0.drop_batch(files);
                },
                HookFiles::Owned(file) => {
                    proof { assert(snapshot->Lease_0.owners()==seq![file]); }
                    flags.0.drop_file(file);
                },
            }
            proof { retain(&old(flags).0,&before_close,&flags.0); }
            (Ghost(Effect::Lease(calls,marked)),None)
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
// may retire staged files or perform caller effects.
pub(super) open spec fn closed_copy<K:Runtime>(after:&K,start:nat,tail:nat,slot:u32,step:Receipt) -> bool {
    let i=after.history().len()-tail-1;
    &&& step.1 matches Effect::Lease(calls,_) && calls.len()==0
    &&& step.2 =~= step.0.remove(slot) && !after.table().contains_key(slot)
    &&& binding(step.0,slot) == binding(crate::native_directory::descriptors(after.slots_at(i)),slot)
    &&& attempted(after,start,tail,slot)
}

pub(super) open spec fn private_retired<K:Runtime>(hooks:Seq<CommandHook>,trace:Seq<Receipt>,after:&K,start:nat,tail:nat) -> bool {
    let i=hooks.len()-2;
    i>=0 && hooks.last() is Supervisor ==> (hooks[i] matches CommandHook::Lease(hook) ==>
        hook.owned() && !hook.armed() ==> closed_copy(after,start,tail,hook.owners()[0].slot(),trace[i]))
}

proof fn append_private_retirement<K:Runtime>(before:&K,after:&K,hooks:Seq<CommandHook>,trace:Seq<Receipt>,
    step:Receipt, start:nat, i:int)
    requires trace.len()==i, 0<=i<hooks.len(), start<=before.history().len(),
        i+1>=hooks.len() ==> private_retired(hooks,trace,before,start,0),
        hooks[i] is Supervisor ==> *before==*after,
        hooks[i] matches CommandHook::Lease(hook) ==> hook.owned() && !hook.armed() ==>
            closed_copy(after,before.history().len(),0,hook.owners()[0].slot(),step),
    ensures i+2>=hooks.len() ==> private_retired(hooks,trace.push(step),after,start,0),
{
    let k=hooks.len()-2;
    if 0<=k<=i && hooks.last() is Supervisor {
        if k==i {
            assert(trace.push(step)[k]==step);
        } else {
            assert(hooks[i]==hooks.last());
            assert(trace.push(step)[k]==trace[k]);
        }
    }
}

proof fn empty_retirement<K:Runtime>(hooks:Seq<CommandHook>,initial:&K)
    ensures complete(hooks.take(0),Seq::empty(),initial.table(),initial.table()),
        hooks.len()<=1 ==> private_retired(hooks,Seq::empty(),initial,initial.history().len(),0),
{}

// The language's [T] drop glue visits exactly the initialized slice, from
// first to last. The Vec source below determines which slice that means.
fn drop_slice<K:Runtime>(flags:&mut LinuxFlags<K,Lease>, hooks:Vec<CommandHook>,
    owner:Ghost<Command>) -> (trace:Ghost<Seq<Receipt>>)
    requires owner@.hooks@ == hooks@,
    ensures private_retired(owner@.hooks@,trace@,&final(flags).0,old(flags).0.history().len(),0),
        respected::<K>(trace@), complete(hooks@,trace@,old(flags).table(),final(flags).table()),
        retains(&old(flags).0,&final(flags).0),
        final(flags).0.pid() == old(flags).0.pid(),
        final(flags).0.flag_frame() == old(flags).0.flag_frame(),
{
    hide(native_commit::released);
    hide(callback); hide(closed_copy); hide(complete); hide(private_retired);
    let ghost initial=flags.table();
    let ghost snapshot=hooks@;
    let ghost result=Seq::<Receipt>::empty();
    proof { empty_retirement(snapshot,&flags.0); }
    for entry in iter: hooks.into_iter()
        invariant iter.seq()==snapshot, owner@.hooks@==snapshot, snapshot==hooks@, initial==old(flags).table(),
            iter.iter.obeys_prophetic_iter_laws(), iter.iter.decrease() is Some,
            iter.index()+1>=snapshot.len() ==> private_retired(snapshot,result,&flags.0,old(flags).0.history().len(),0),
            result.len()==iter.index(), respected::<K>(result),
            complete(snapshot.take(iter.index()),result,initial,flags.table()),
            retains(&old(flags).0,&flags.0),
            flags.0.pid()==old(flags).0.pid(), flags.0.flag_frame()==old(flags).0.flag_frame(),
    {
        let ghost i=iter.index();
        let ghost current=entry;
        let ghost previous=flags.table();
        let ghost prefix=flags.0;
        let (prior,stop)=drop_box(flags,entry);
        proof {
            assert(current==snapshot[i] && prior@.0==previous);
            assert(callback(snapshot[i],prior@));
        }
        if let Some(stop)=stop {
            proof { assert(snapshot[i] is Caller); }
            flags.0.resume_stop(stop,owner,Ghost(result),prior,Ghost(initial));
        }
        proof {
            retain(&old(flags).0,&prefix,&flags.0);
            append_private_retirement(&prefix,&flags.0,snapshot,result,prior@,old(flags).0.history().len(),i);
            append_receipt::<K>(snapshot,result,prior@,initial,i);
            result=result.push(prior@);
        }
    }
    proof { assert(snapshot.take(result.len() as int) =~= snapshot); }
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

pub(super) fn release<K:Runtime>(kernel:K, command:Command)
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
    let trace = drop_slice(&mut flags, command.hooks, owner);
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

} // verus!
