//! Strong owners refine the existing hook occurrences and descriptor table.

use crate::inheritance::DescriptorTable;
use crate::staged::OpenFile;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

const MAX_REFCOUNT: usize = include!(concat!(env!("NATIVE_ARC"), "/max.rs"));
pub(super) const FIRST: usize = include!(concat!(env!("NATIVE_ARC"), "/strong.rs"));

enum Order { Relaxed, Release, Acquire }
use Order::*;

enum CloneReply { Retained(u32), Abort }

// A live slot uniquely identifies its allocation under Rust I/O safety, even
// when several distinct slots share the same open file description.
struct Strong {
    slot: u32,
    count: usize,
    acquired: Ghost<bool>,
    table: Ghost<DescriptorTable>,
}

impl Strong {
    fn new(slot: u32, table: Ghost<DescriptorTable>) -> (r: Self)
        requires table@.contains_key(slot),
        ensures r.slot == slot, r.count == 1, r.table@ == table@, !r.acquired@,
    {
        Self {slot, count: FIRST, acquired: Ghost(false), table}
    }

    // Atomic RMW uses the actual prior count from the process-local
    // modification order. A live borrow prevents a concurrent last drop.
    fn fetch_add(&mut self, by: usize, ordering: Order) -> (previous: usize)
        requires by == 1, ordering is Relaxed, 0 < old(self).count < usize::MAX,
        ensures previous == old(self).count, final(self).count == previous + 1,
            final(self).table@ == old(self).table@, final(self).slot == old(self).slot,
            final(self).acquired@ == old(self).acquired@,
    {
        let prior = self.count;
        self.count += by;
        prior
    }

    fn fetch_sub(&mut self, by: usize, ordering: Order) -> (previous: usize)
        requires by == 1, ordering is Release, 0 < old(self).count,
        ensures previous == old(self).count, final(self).count == previous - 1,
            final(self).table@ == old(self).table@, final(self).slot == old(self).slot,
            final(self).acquired@ == old(self).acquired@,
    {
        let prior = self.count;
        self.count -= by;
        prior
    }

    fn acquire(&mut self, ordering: Order)
        requires ordering is Acquire,
        ensures final(self).acquired@, final(self).count == old(self).count,
            final(self).table@ == old(self).table@, final(self).slot == old(self).slot,
    {
        proof { self.acquired = Ghost(true); }
    }

    fn drop_data(&mut self)
        requires old(self).count == 0, old(self).acquired@,
            old(self).table@.contains_key(old(self).slot),
        ensures final(self).table@ == old(self).table@.remove(old(self).slot),
            final(self).count == 0, final(self).slot == old(self).slot,
            final(self).acquired@,
    {
        proof { self.table = Ghost(self.table@.remove(self.slot)); }
    }

    fn drop_slow(&mut self)
        requires old(self).count == 0, old(self).acquired@,
            old(self).table@.contains_key(old(self).slot),
        ensures final(self).table@ == old(self).table@.remove(old(self).slot),
            final(self).count == 0, final(self).slot == old(self).slot,
            final(self).acquired@,
    { include!(concat!(env!("NATIVE_ARC"), "/drop-slow.rs")) }

    fn duplicate(&mut self) -> (r: CloneReply)
        requires 0 < old(self).count < usize::MAX, old(self).table@.contains_key(old(self).slot),
        ensures final(self).count == old(self).count + 1, final(self).slot == old(self).slot,
            final(self).table@ == old(self).table@,
            final(self).acquired@ == old(self).acquired@,
            if old(self).count <= isize::MAX as usize { r == CloneReply::Retained(old(self).slot) } else { r is Abort },
    { include!(concat!(env!("NATIVE_ARC"), "/clone.rs")) }

    fn release(&mut self)
        requires 0 < old(self).count, old(self).table@.contains_key(old(self).slot),
            !old(self).acquired@,
        ensures final(self).count == old(self).count - 1, final(self).slot == old(self).slot,
            final(self).acquired@ <==> old(self).count == 1,
            final(self).table@ == if old(self).count == 1 {
                old(self).table@.remove(old(self).slot)
            } else { old(self).table@ },
    { include!(concat!(env!("NATIVE_ARC"), "/drop.rs")) }

    // The Vec/slice drop contract supplies each removed occurrence once.
    // Project its iteration to this slot, retaining all sibling occurrences.
    fn release_slice<F: OpenFile>(&mut self, count: usize,
        retained: Ghost<Seq<Arc<F>>>, removed: Ghost<Seq<Arc<F>>>,
    )
        requires old(self).count > 0, !old(self).acquired@,
            old(self).table@.contains_key(old(self).slot),
            old(self).count == strong(retained@ + removed@, old(self).slot),
            count == strong(removed@, old(self).slot),
        ensures final(self).count == strong(retained@, old(self).slot),
            final(self).slot == old(self).slot,
            final(self).table@ == if strong(retained@, old(self).slot) == 0 {
                old(self).table@.remove(old(self).slot)
            } else { old(self).table@ },
    {
        let start = self.count;
        let ghost initial = self.table@;
        let ghost slot = self.slot;
        proof { occurrences(retained@, removed@, slot); }
        let mut i = 0;
        while i < count
            invariant i <= count <= start, self.count == start - i, self.slot == slot,
                initial.contains_key(slot), self.acquired@ <==> i == start,
                self.table@ == if i == start { initial.remove(slot) } else { initial },
            decreases count - i,
        {
            self.release();
            i += 1;
        }
    }
}

// The ReadDir loop admits an entry only while its iterator holds the first
// occurrence. Ending that entry scope restores the same one-owner invariant.
pub(super) fn release_serial_owner(slot: u32, original: Ghost<DescriptorTable>)
    -> (table: Ghost<DescriptorTable>)
    requires original@.contains_key(slot),
    ensures table@ == original@.remove(slot),
{
    let mut holder = Strong::new(slot, original);
    let r = holder.duplicate();
    assert(r == CloneReply::Retained(slot));
    holder.release();
    assert(holder.count == 1 && holder.table@ == original@);
    holder.release();
    holder.table
}

pub(super) open spec fn at<F:OpenFile>(slot:u32) -> spec_fn(Arc<F>) -> bool {
    |owner: Arc<F>| owner.slot() == slot
}

pub(super) open spec fn strong<F: OpenFile>(owners: Seq<Arc<F>>, slot: u32) -> nat {
    owners.filter(at(slot)).len()
}

pub(super) proof fn one<F:OpenFile>(f:Arc<F>,slot:u32)
    ensures strong(seq![f],slot) == if f.slot()==slot {1nat} else {0nat},
{
    let empty=Seq::<Arc<F>>::empty();
    empty.lemma_filter_push(f,at(slot));
    assert(seq![f] =~= empty.push(f));
}

pub(super) proof fn occurrences<F: OpenFile>(left: Seq<Arc<F>>, right: Seq<Arc<F>>, slot: u32)
    ensures strong(left + right, slot) == strong(left, slot) + strong(right, slot),
    decreases right.len(),
{
    if right.len() > 0 {
        let earlier = right.drop_last();
        let next = right.last();
        occurrences(left, earlier, slot);
        let belongs = at::<F>(slot);
        right.drop_last().lemma_filter_push(next, belongs);
        (left + earlier).lemma_filter_push(next, belongs);
        assert(right =~= earlier.push(next));
        assert(left + right =~= (left + earlier).push(next));
    } else {
        assert(right =~= Seq::empty());
        assert(left + right =~= left);
    }
}

// At each earlier occurrence at least one more local owner remains.
pub(super) proof fn last_owner<F:OpenFile>(batch:Seq<Arc<F>>,from:int) -> (last:int)
    requires 0<=from<batch.len(),
    ensures from<=last<batch.len(), batch[last].slot()==batch[from].slot(),
        strong(batch,batch[from].slot())>0,
        forall|i:int| last<i<batch.len() ==> (#[trigger] batch[i]).slot()!=batch[from].slot(),
        forall|i:int| 0<=i<last && (#[trigger] batch[i]).slot()==batch[from].slot()
            ==> strong(batch.skip(i),batch[from].slot())>=2,
    decreases batch.len()-from,
{
    let slot=batch[from].slot();
    if exists|i:int| from<i<batch.len() && (#[trigger] batch[i]).slot()==slot {
        let i=choose|i:int| from<i<batch.len() && (#[trigger] batch[i]).slot()==slot;
        last_owner(batch,i)
    } else {
        batch.lemma_filter_contains(at(slot),from);
        let tail=batch.skip(from);
        assert(tail[0]==batch[from]);
        tail.lemma_filter_contains(at(slot),0);
        assert forall|i:int| 0<=i<from && (#[trigger] batch[i]).slot()==slot implies
            strong(batch.skip(i),slot)>=2 by {
            let earlier=batch.subrange(i,from);
            assert(earlier[0]==batch[i]);
            earlier.lemma_filter_contains(at(slot),0);
            assert(batch.skip(i) =~= earlier + tail);
            occurrences(earlier,tail,slot);
        }
        from
    }
}

pub(super) proof fn absent<F:OpenFile>(files:Seq<Arc<F>>,slot:u32)
    requires !crate::inheritance::captured(files,slot),
    ensures strong(files,slot)==0,
{
    let keep=at::<F>(slot);
    let found=files.filter(keep);
    if found.len()>0 {
        files.lemma_filter_pred(keep,0);
        assert(found.contains(found[0]));
        files.lemma_filter_contains_rev(keep,found[0]);
        let i=choose|i:int| 0<=i<files.len() && files[i]==found[0];
        assert(files[i].slot()==slot);
    }
}

} // verus!
