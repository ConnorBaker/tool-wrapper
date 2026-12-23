//! Destruction of the pinned Rust command's initialized callback array.

use crate::inheritance::Table;
use crate::inheritance::{self, DescriptorTable};
use crate::native_commit::{self, Abi, Call, Observations, Reply, current_slots, retain, retains};
use crate::native_direct_output::close_call;
use crate::native_invocation::Running;
use crate::native_pipes::{
    self, Capture, Command, FileDesc, Lease, Stdio, retired_stdio, retired_stream,
};
use crate::staged::{OpenFile, owner_slots};
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub(super) enum Stop {
    Unwind,
    Exit(i32),
    Signal(i32),
    Replaced,
    Pending,
}

// Each capture determines its own interval of the native history. A caller
// destructor is one opaque effect. A batch contributes exactly its closes.
spec fn width(entry:Capture) -> int {
    match entry { Capture::Caller(_) => 1, Capture::Restore(_) => 0, Capture::Lease(files) => files@.len() as int }
}

pub(super) closed spec fn cut(hooks:Seq<Capture>,start:int,i:int) -> int
    decreases i
{
    if i<=0 {start} else {cut(hooks,start,i-1) + width(hooks[i-1])}
}

pub(super) open spec fn binding(table:DescriptorTable,slot:u32) -> Option<int> {
    if table.contains_key(slot) { Some(table[slot].description) } else { None }
}

pub(super) closed spec fn callback<K:Borrowed + ?Sized>(io:&K,entry:Capture,pos:int,returned:bool) -> bool {
    let end = pos + width(entry);
    &&& 0<=pos<=end<=io.history().len()
    &&& match entry {
        Capture::Caller(key) => {
            &&& io.history()[pos] == (Call::CallerDropped(key@,returned),Reply::Done)
            &&& forall|s:u32| #[trigger] K::borrowed(s) ==> binding(io.slots_at(pos),s)==binding(io.slots_at(end),s)
        },
        Capture::Lease(files) => returned && batch_close(io,files@,pos,end)
            && io.slots_at(end) =~= io.slots_at(pos).remove_keys(owner_slots(files@).to_set()),
        Capture::Restore(_) => returned,
    }
}

pub(super) closed spec fn prefix<K:Borrowed + ?Sized>(io:&K,hooks:Seq<Capture>,start:int,n:int) -> bool {
    &&& 0<=n<=hooks.len() && 0<=start<=cut(hooks,start,n)<=io.history().len()
    &&& forall|j:int| 0<=j<n ==> {
        let pos = #[trigger] cut(hooks,start,j);
        &&& start<=pos && cut(hooks,start,j+1)==pos+width(hooks[j])
        &&& cut(hooks,start,j+1)<=cut(hooks,start,n)
        &&& callback(io,hooks[j],pos,true)
    }
}

spec fn at<K:Observations>(io:&K,hooks:Seq<Capture>,start:int,i:int) -> DescriptorTable {
    io.slots_at(cut(hooks,start,i))
}

// All built-in destructors preserve a slot they do not own. An opaque
// destructor need only preserve its binding to carry it across the prefix.
pub(super) closed spec fn preserved<K:Runtime>(io:&K,hooks:Seq<Capture>,start:int,n:int,slot:u32,source:Option<int>) -> bool {
    &&& forall|j:int| 0<=j<n && !(#[trigger] hooks[j] is Caller) ==> {
        let before=at(io,hooks,start,j);
        let after=at(io,hooks,start,j+1);
        &&& binding(before,slot)==binding(after,slot)
        &&& before.contains_key(slot) ==> before[slot]==after[slot]
    }
    &&& (forall|j:int| 0<=j<n && (#[trigger] hooks[j] is Caller) ==>
        binding(at(io,hooks,start,j),slot)==binding(at(io,hooks,start,j+1),slot))
        ==> forall|j:int| 0<=j<=n ==> binding(#[trigger] at(io,hooks,start,j),slot)==source
}

proof fn preserve<K:Runtime>(io:&K,hooks:Seq<Capture>,start:int,n:int,slot:u32)
    requires prefix(io,hooks,start,hooks.len() as int), 0<=n<=hooks.len(),
        forall|j:int| 0<=j<n ==> !inheritance::captured((#[trigger] hooks[j]).owners(),slot),
    ensures preserved(io,hooks,start,n,slot,binding(io.slots_at(start),slot)),
        K::borrowed(slot) ==> binding(at(io,hooks,start,n),slot)==binding(io.slots_at(start),slot),
    decreases n,
{
    hide(prefix);
    hide(callback);
    hide(batch_close);
    if n>0 {
        preserve(io,hooks,start,n-1,slot);
        let entry=hooks[n-1];
        let pos=cut(hooks,start,n-1);
        assert(callback(io,entry,pos,true)) by { reveal(prefix); }
        let a=at(io,hooks,start,n-1);
        let b=at(io,hooks,start,n);
        assert(!(entry is Caller) || K::borrowed(slot) ==> binding(a,slot)==binding(b,slot)
            && (!(entry is Caller) && a.contains_key(slot) ==> a[slot]==b[slot])) by {
            reveal(callback);
            if let Capture::Lease(files)=entry {
                assert(!owner_slots(files@).to_set().contains(slot));
            }
        }
    }
}

pub(super) proof fn last_hook_releases<K:Runtime>(before:&K,after:&K,command:&Command)
    requires retired(before,after,command), command.hooks@.len()>0,
    ensures forall|i:int| 0<=i<command.hooks@.last().owners().len() ==>
        !after.table().contains_key((#[trigger] command.hooks@.last().owners()[i]).slot()),
{
    let hooks=command.hooks@;
    let files=hooks.last().owners();
    let n=hooks.len()-1;
    let start=before.history().len() as int;
    assert(callback(after,hooks[n],cut(hooks,start,n),true));
    assert forall|i:int| 0<=i<files.len() implies !after.table().contains_key((#[trigger] files[i]).slot()) by {
        assert(owner_slots(files)[i] == files[i].slot());
        assert(owner_slots(files).to_set().contains(files[i].slot()));
        assert(!at(after,hooks,start,n+1).contains_key(files[i].slot()));
    }
}

pub(super) closed spec fn copy_closed<K:Runtime>(before:&K,after:&K,command:&Command,slot:u32,source:int) -> bool {
    let hooks=command.hooks@;
    let start=before.history().len() as int;
    let n=hooks.len()-1;
    let i=after.history().len()-retired_stdio(command).len()-1;
    &&& preserved(after,hooks,start,n,slot,Some(source))
    &&& cut(hooks,start,n)==i && start<=i && close_at(after,i,slot)
    &&& after.slots_at(i+1) =~= after.slots_at(i).remove(slot)
    &&& !after.table().contains_key(slot)
}

#[verifier::spinoff_prover]
pub(super) proof fn prior_drops<K:Runtime>(original:&Command,before:DescriptorTable,command:&Command,
    retiring:&K,after:&K,copy:Lease)
    requires inheritance::captured_bindings(original.hooks@,before), !before.contains_key(copy.slot()),
        retired(retiring,after,command), command.hooks@.len()>=1, command.hooks@.drop_last()==original.hooks@,
        command.hooks@.last().owners()==seq![copy], binding(retiring.table(),copy.slot())==Some(copy.description()),
    ensures copy_closed(retiring,after,command,copy.slot(),copy.description()), !after.table().contains_key(copy.slot()),
{
    hide(prefix);
    hide(preserved);
    let hooks=command.hooks@;
    let slot=copy.slot();
    let n=hooks.len()-1;
    let start=retiring.history().len() as int;
    assert forall|j:int| 0<=j<n implies !inheritance::captured((#[trigger] hooks[j]).owners(),slot) by {
        assert(hooks[j]==original.hooks@[j]);
        assert forall|k:int| 0 <= k < hooks[j].owners().len() implies (#[trigger] hooks[j].owners()[k]).slot() != slot by {
            assert(original.hooks@[j].owners()[k] == hooks[j].owners()[k]);
        }
    }
    preserve(after,hooks,start,n,slot);
    last_hook_releases(retiring,after,command);
    let pos=cut(hooks,start,n);
    assert(hooks[n] is Lease && width(hooks[n])==1);
    assert(start<=pos && cut(hooks,start,n+1)==pos+1 && callback(after,hooks[n],pos,true)) by { reveal(prefix); }
    let files=hooks[n].owners();
    assert(files[0]==copy && batch_close(after,files,pos,pos+1));
    assert(close_at(after,pos,files[0].slot()));

}

// A separate Rust owner cannot already be an owned stream or lease
// captured in the command. Only the copy is installed on successful dup.
pub(super) open spec fn apart(command:&Command,slot:u32) -> bool {
    &&& !retired_stdio(command).contains(slot)
    &&& forall|i:int| 0 <= i < command.hooks@.len()
        ==> !inheritance::captured((#[trigger] command.hooks@[i]).owners(),slot)
}

// Registration can add only the fresh copy.
#[verifier::spinoff_prover]
proof fn placement_preserves_lease<M,E>(
    before:DescriptorTable, original:&Command, command:&Command, lease:Lease,
    stage:crate::launch::Stage<M,E>, retiring:DescriptorTable,
)
    requires apart(original,lease.slot()),
        crate::launch::placement(before,retiring,original,command,Some(lease),stage),
    ensures binding(before,lease.slot())==binding(retiring,lease.slot()),
        forall|i:int| 0<=i<command.hooks@.len() ==> !inheritance::captured((#[trigger] command.hooks@[i]).owners(),lease.slot()),
{
    let slot=lease.slot();
    let hooks=command.hooks@;
    if !(stage is Initial || stage is LeaseFailed) {
        let copy=command.hooks@.last().owners()[0];
        assert(copy.slot()!=slot);
        assert(hooks.last().owners()==seq![copy]);
    }
    assert forall|i:int| 0<=i<hooks.len() implies !inheritance::captured((#[trigger] hooks[i]).owners(),slot) by {
        if i<original.hooks@.len() {
            assert(hooks[i]==original.hooks@[i]);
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

pub(super) proof fn original_survives<M,E,K:Runtime>(
    before:DescriptorTable, original:&Command, command:&Command, lease:Lease, stage:crate::launch::Stage<M,E>,
    retiring:&K,after:&K,
)
    requires apart(original,lease.slot()), original.stdio()==command.stdio(), K::borrowed(lease.slot()),
        crate::launch::placement(before,retiring.table(),original,command,Some(lease),stage),
        retired(retiring,after,command),
    ensures binding(before,lease.slot())==binding(after.table(),lease.slot()),
{
    let slot=lease.slot();
    let start=retiring.history().len() as int;
    placement_preserves_lease(before,original,command,lease,stage,retiring.table());
    preserve(after,command.hooks@,start,command.hooks@.len() as int,slot);
    native_pipes::same_stream_owners(original,command);
    stdio_preserves_slot(at(after,command.hooks@,start,command.hooks@.len() as int),command,slot);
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
    // Linux can have no live slot outside the signed descriptor range.
    &&& after.slots_at(i).contains_key(slot) ==> slot <= i32::MAX
    &&& native_commit::released(after.slots_at(i),after.slots_at(i+1),slot as i32,reply)
}

proof fn removed<K:Observations>(io:&K,i:int,slot:u32)
    requires close_at(io,i,slot),
    ensures io.slots_at(i+1)==io.slots_at(i).remove(slot),
{
    assert(slot as i32 as u32 == slot) by (bit_vector);
    assert(io.slots_at(i+1) =~= io.slots_at(i).remove(slot));
}

// Even an invalid close has a trace. The call cannot establish ownership.
pub(super) open spec fn close_attempt<K:Observations + ?Sized>(before:&K,after:&K,fd:u32) -> bool {
    &&& after.history() == before.history().push(after.history().last())
    &&& native_commit::carries_slots(before,after)
    &&& attempted(after,before.history().len(),0,fd)
}

pub(super) open spec fn closed_owner<K:Observations + ?Sized>(before:&K,after:&K,fd:u32,description:int) -> bool {
    &&& fd <= i32::MAX as u32 && native_commit::borrowed(current_slots(before),fd as i32,description)
    &&& close_attempt(before,after,fd)
}

pub(super) proof fn kept_on_close<K:Observations>(before:&K,after:&K,slot:u32,description:int)
    requires closed_owner(before,after,slot,description),
    ensures retains(before,after), current_slots(after)==current_slots(before).remove(slot),
        after.history()==before.history().push(after.history().last()),
        attempted(after,before.history().len(),0,slot), close_attempt(before,after,slot),
{}

// Consuming the initialized File vector closes its owners in order.
pub(super) open spec fn batch_close<K:Observations + ?Sized,F:OpenFile>(io:&K,files:Seq<F>,start:int,end:int) -> bool {
    &&& 0<=start<=end<=io.history().len()
    &&& end==start+files.len()
    &&& forall|i:int| 0<=i<files.len() ==> close_at(io,start+i,(#[trigger] files[i]).slot())
}

// The close replies determine the whole change, even for a repeated
// slot, EBADF, or a late error. A batch has no separate table effect.
pub(super) proof fn batch_result<K:Observations,F:OpenFile>(io:&K,files:Seq<F>,start:int,end:int)
    requires batch_close(io,files,start,end),
    ensures io.slots_at(end) == io.slots_at(start).remove_keys(owner_slots(files).to_set()),
    decreases files.len(),
{
    let keys = owner_slots(files);
    if files.len() > 0 {
        let prior = files.drop_last();
        let slot = files.last().slot();
        assert(batch_close(io,prior,start,end-1));
        batch_result(io,prior,start,end-1);
        assert(close_at(io,end-1,files[files.len()-1].slot()));
        removed(io,end-1,slot);
        owner_slots(prior).lemma_push_to_set_commute(slot);
        assert(keys =~= owner_slots(prior).push(slot));
    } else {
        assert(keys.to_set() =~= Set::<u32>::empty());
    }
    assert(io.slots_at(end) =~= io.slots_at(start).remove_keys(keys.to_set()));
}

proof fn carried_batch_close<K:Observations,F:OpenFile>(before:&K,after:&K,files:Seq<F>,start:int,end:int)
    requires retains(before,after), batch_close(before,files,start,end),
    ensures batch_close(after,files,start,end),
{}

pub(super) proof fn append_close<K:Observations,F:OpenFile>(before:&K,after:&K,files:Seq<F>,file:F,start:int)
    requires batch_close(before,files,start,before.history().len() as int), close_attempt(before,after,file.slot()),
    ensures batch_close(after,files.push(file),start,after.history().len() as int), retains(before,after),
{}

pub(super) trait Borrowed: Running + Observations {
    // Other owners live throughout this invocation. Only a caller-supplied
    // destructor needs an external non-interference contract.
    spec fn borrowed(slot:u32) -> bool;
}

pub(super) trait Runtime: Borrowed {
    // Rust destroys the initialized slice of File owners in order.
    fn drop_owned(&mut self, files: Vec<Lease>)
        ensures retains(old(self),final(self)),
            final(self).pid()==old(self).pid(),
            batch_close(final(self),files@,old(self).history().len() as int,final(self).history().len() as int),
        no_unwind;

    // Destructor effects of a caller-supplied stable trait-object identity.
    // A stop observes transfer before the initialized suffix can resume.
    // The current descriptor map is observed here, after the opaque effect.
    fn drop_caller(&mut self, key:Ghost<int>) -> (stop:Option<Stop>)
        ensures forall|slot:u32| #[trigger] Self::borrowed(slot)
                ==> binding(old(self).table(),slot)==binding(final(self).table(),slot),
            final(self).pid() == old(self).pid(),
            native_commit::carries_slots(old(self),final(self)),
            final(self).history() == old(self).history().push((Call::CallerDropped(key@,stop is None),Reply::Done)),
        no_unwind;

    // An external destructor stopped at this index. Rust owns an unwind's
    // remaining fields, and the other outcomes have no returning cleanup.
    fn resume_stop(&self, stop:Stop, command:Ghost<Command>, index:Ghost<int>, initial:Ghost<int>)
        requires prefix(self,command@.hooks@,initial@,index@), index@<command@.hooks@.len(),
            command@.hooks@[index@] is Caller,
            callback(self,command@.hooks@[index@],cut(command@.hooks@,initial@,index@),false),
            self.history().len()==cut(command@.hooks@,initial@,index@)+1,
        ensures false;

    fn drop_stdio(&mut self,file:FileDesc)
        ensures close_attempt(old(self),final(self),file.owned_slot()),
            final(self).pid() == old(self).pid(),
        no_unwind;
}

proof fn kept<K:Runtime>(before:&K,after:&K,hooks:Seq<Capture>,start:int,n:int)
    requires retains(before,after), prefix(before,hooks,start,n),
    ensures prefix(after,hooks,start,n),
{
    assert forall|i:int| 0<=i<n implies callback(after,hooks[i],#[trigger] cut(hooks,start,i),true) by {
        let pos=cut(hooks,start,i);
        assert(callback(before,hooks[i],pos,true));
        if let Capture::Lease(files)=hooks[i] {
            carried_batch_close(before,after,files@,pos,cut(hooks,start,i+1));
        }
    }
}

fn drop_box<K:Runtime>(io:&mut K, entry:Capture) -> (stop:Option<Stop>)
    ensures callback(final(io),entry,old(io).history().len() as int,stop is None),
        final(io).history().len()==old(io).history().len()+width(entry),
        final(io).pid()==old(io).pid(), retains(old(io),final(io)), stop is Some ==> entry is Caller,
{
    match entry {
        Capture::Caller(key) => io.drop_caller(key),
        Capture::Lease(files) => {
            io.drop_owned(files);
            proof { batch_result(io,files@,old(io).history().len() as int,io.history().len() as int); }
            None
        },
        Capture::Restore(_) => None,
    }
}

// The pinned slice destructor visits the initialized prefix in order.
fn drop_slice<K:Runtime>(io:&mut K,hooks:Vec<Capture>,owner:Ghost<Command>)
    requires owner@.hooks@==hooks@,
    ensures retains(old(io),final(io)), final(io).pid()==old(io).pid(),
        prefix(final(io),hooks@,old(io).history().len() as int,hooks@.len() as int),
        final(io).history().len()==cut(hooks@,old(io).history().len() as int,hooks@.len() as int),
{
    let ghost start=io.history().len() as int;
    let ghost list=hooks@;
    for entry in iter: hooks.into_iter()
        invariant iter.seq()==list, owner@.hooks@==list, list==hooks@, start==old(io).history().len(),
            iter.iter.obeys_prophetic_iter_laws(), iter.iter.decrease() is Some,
            retains(old(io),io), io.pid()==old(io).pid(),
            prefix(io,list,start,iter.index()), io.history().len()==cut(list,start,iter.index()),
    {
        let ghost i=iter.index();
        let ghost prior=*io;
        let stop=drop_box(io,entry);
        proof {
            retain(old(io),&prior,io);
            kept(&prior,io,list,start,i);
            assert(entry==list[i]);
            assert(cut(list,start,i+1)==cut(list,start,i)+width(list[i]));
        }
        if let Some(stop)=stop {
            io.resume_stop(stop,owner,Ghost(i),Ghost(start));
        }
    }
}

fn drop_stream<K:Runtime>(io:&mut K,stream:Option<Stdio>)
    ensures final(io).pid()==old(io).pid(), retains(old(io),final(io)),
        final(io).table()==native_pipes::retire_configured_stream(old(io).table(),stream),
        final(io).history().len()==old(io).history().len()+retired_stream(stream).len(),
        stream matches Some(Stdio::Fd(file)) ==> close_attempt(old(io),final(io),file.owned_slot()),
{
    if let Some(Stdio::Fd(file)) = stream {
        io.drop_stdio(file);
        proof { removed(io,old(io).history().len() as int,file.owned_slot()); }
    }
}

pub(super) closed spec fn retired<K:Runtime>(before:&K,after:&K,command:&Command) -> bool {
    let start=before.history().len() as int;
    let hooks=command.hooks@;
    let end=cut(hooks,start,hooks.len() as int);
    let streams=retired_stdio(command);
    &&& retains(before,after) && before.pid()==after.pid()
    &&& prefix(after,hooks,start,hooks.len() as int)
    &&& after.history().len()==end+streams.len()
    &&& forall|j:int| 0<=j<streams.len() ==> close_at(after,end+j,#[trigger] streams[j])
    &&& after.table()==native_pipes::retire_configured_stdio(after.slots_at(end),command)
}

pub(super) fn release<K:Runtime>(kernel:K,command:Command) -> (r:K)
    ensures retired(&kernel,&r,&command), retains(&kernel,&r), r.pid()==kernel.pid(),
{
    let ghost original=kernel;
    let mut io=kernel;
    let owner=Ghost(command);
    drop_slice(&mut io,command.hooks,owner);
    let ghost hooks=io;
    drop_stream(&mut io,command.stdin);
    let ghost input=io;
    drop_stream(&mut io,command.stdout);
    let ghost output=io;
    drop_stream(&mut io,command.stderr);
    proof {
        retain(&hooks,&input,&output);
        retain(&hooks,&output,&io);
        retain(&original,&hooks,&io);
        kept(&hooks,&io,owner@.hooks@,original.history().len() as int,owner@.hooks@.len() as int);
        let streams=retired_stdio(&owner@);
        let end=hooks.history().len() as int;
        assert forall|j:int| 0<=j<streams.len() implies close_at(&io,end+j,#[trigger] streams[j]) by {
            if end+j<input.history().len() { assert(io.history()[end+j]==input.history()[end+j]); }
            else if end+j<output.history().len() { assert(io.history()[end+j]==output.history()[end+j]); }
        }
    }
    io
}
} // verus!
