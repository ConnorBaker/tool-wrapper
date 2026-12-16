//! Laws for counting strong owner occurrences by live descriptor slot.

use crate::staged::OpenFile;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub(super) const FIRST: usize = 1;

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
