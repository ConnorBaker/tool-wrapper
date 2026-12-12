//! Ordered callback history of the slice search used by staged::accepted_image.
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {

// The first true reply (rejection) ends the search. Indices distinguish
// successive calls even when two words are equal.
pub(crate) open spec fn searched(n:int, found:Option<usize>, calls:Seq<(int,bool)>) -> bool {
    &&& match found {
        Some(i) => i < n && calls.len() == i + 1,
        None => calls.len() == n,
    }
    &&& forall|j:int| 0 <= j < calls.len() ==> #[trigger] calls[j] == (j,found == Some(j as usize))
}

#[verifier::prophetic]
spec fn scanning(words:&[Vec<u8>], predicate:impl Fn(&Vec<u8>) -> bool,
    i:int, tail:Seq<&Vec<u8>>, calls:Seq<(int,bool)>,
) -> bool {
    &&& i + tail.len() == words.len()
    &&& forall|j:int| 0 <= j < tail.len() ==> *#[trigger] tail[j] == words@[i+j]
    &&& searched(i,None,calls)
    &&& forall|j:int| #![trigger words@[j]] 0 <= j < i ==> predicate.ensures((&words@[j],),false)
}

#[verifier::loop_isolation(false)]
pub(crate) fn position(words:&[Vec<u8>], predicate:impl Fn(&Vec<u8>) -> bool,
    calls:&mut Ghost<Seq<(int,bool)>>,
) -> (found:Option<usize>)
    requires
        old(calls)@.len() == 0,
        forall|j:int| #![trigger words@[j]] 0 <= j < words.len() ==> predicate.requires((&words@[j],)),
    ensures
        searched(words.len() as int,found,final(calls)@),
        forall|j:int| #![trigger words@[j]] 0 <= j < final(calls)@.len() ==>
            predicate.ensures((&words@[j],),final(calls)@[j].1),
{
    let mut iter = words.iter();
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/position.rs"))
}

}
