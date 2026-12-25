//! On both linked targets the retained slot is the only caller-state
//! capture. Unwind setup runs immediately before it. The two extra
//! AArch64 initializers may touch their own CPU feature state.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const WORD: usize = 8;

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn table(first: usize, end: usize, len: nat) -> bool {
        first % WORD == 0 && end == first as int + len * WORD
    }

    pub(crate) open spec fn binding(words:Seq<usize>,slot:int,save:usize) -> bool {
        &&& 0<=slot<words.len() && words[slot]==save
        &&& forall|i:int| 0<=i<words.len() && i!=slot ==> #[trigger] words[i]!=save
    }

    pub(crate) open spec fn linked(words:Seq<usize>,first:usize,end:usize,retained:usize,slot:int,
        save:usize,unwind:usize,cpu:Option<(usize,usize)>) -> bool {
        &&& table(first,end,words.len())
        &&& retained == first + slot * WORD
        &&& binding(words,slot,save)
        &&& slot>0 && words[slot-1]==unwind
        &&& match cpu {
            None => slot==1 && words.len()==slot+1,
            Some((atomics,features)) => slot==2 && words.len()==slot+2
                && words[0]==atomics && words.last()==features,
        }
    }
}

// The addresses and the words use the same image-relative coordinates.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        Some(i) => linked(words@,first,end,retained,i as int,save,unwind,cpu),
        None => forall|i:int| !#[trigger] linked(words@,first,end,retained,i,save,unwind,cpu),
    },
))]
pub(crate) fn constructor_slot(
    words: &[usize],
    first: usize,
    end: usize,
    retained: usize,
    save: usize,
    unwind: usize,
    cpu: Option<(usize, usize)>,
) -> Option<usize> {
    let (slot, valid) = match cpu {
        Some((atomics, features)) => (
            2,
            words.len() == 4
                && words[0] == atomics
                && words[3] == features
                && atomics != save
                && features != save,
        ),
        None => (1, words.len() == 2),
    };
    if valid
        && first % WORD == 0
        && end >= first
        && end - first == words.len() * WORD
        && retained >= first
        && retained - first == slot * WORD
        && unwind != save
        && words[slot - 1] == unwind
        && words[slot] == save
    {
        Some(slot)
    } else {
        None
    }
}
