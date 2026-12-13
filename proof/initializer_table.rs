//! On both linked targets the retained slot is the only caller-state
//! capture. Unwind setup runs immediately before it. The two extra
//! AArch64 initializers may touch their own CPU feature state.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn binding(words:Seq<usize>,slot:int,save:usize) -> bool {
        &&& 0<=slot<words.len() && words[slot]==save
        &&& forall|i:int| 0<=i<words.len() && i!=slot ==> #[trigger] words[i]!=save
    }
}

// Use the actual constructor targets, with PIE relocations already applied
// in image-relative coordinates. Every slot must have a known role.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok <==> {
        &&& binding(words@,slot as int,save)
        &&& slot>0 && words@[slot-1]==unwind
        &&& match cpu {
            None => slot==1 && words.len()==slot+1,
            Some((atomics,features)) => slot==2 && words.len()==slot+2
                && words@[0]==atomics && words@.last()==features,
        }
    },
))]
pub(crate) fn constructor_order(
    words: &[usize],
    slot: usize,
    save: usize,
    unwind: usize,
    cpu: Option<(usize, usize)>,
) -> bool {
    let valid = match cpu {
        Some((atomics, features)) => {
            words.len() == 4
                && slot == 2
                && words[0] == atomics
                && words[3] == features
                && atomics != save
                && features != save
        }
        None => words.len() == 2 && slot == 1,
    };
    valid && unwind != save && words[slot - 1] == unwind && words[slot] == save
}
