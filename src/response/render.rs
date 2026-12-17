//! Edits derived from the completed occurrences of a response walk.

use super::{
    model::{Address, Words},
    observations::{self as obs, History, Reply, Shape, Site},
    paths::PathEdit,
};
use crate::byte_edits::splice;
use vstd::prelude::*;

verus! {

// An included file contributes an optional splice at the field that opened it.
// Rendering a field never examines any replies made by its child.
impl PathEdit<Seq<u8>> {
    pub(super) open spec fn replacement(self) -> Option<Seq<u8>> {
        match self {
            PathEdit::Keep => None,
            PathEdit::Rebase(text) | PathEdit::Stage(text) => Some(text),
        }
    }

    pub(super) open spec fn commit(self,input:Seq<u8>,start:int,end:int,reply:Option<Seq<u8>>,staged:bool) -> Self {
        match reply {
            Some(bytes) => {
                let text=splice(input.len(),self.replacement().unwrap_or(input),start,end,bytes);
                if staged || self is Stage { PathEdit::Stage(text) } else { PathEdit::Rebase(text) }
            },
            None => self,
        }
    }
}

pub(super) open spec fn staged_at(log:History,at:Address,path:Seq<u8>) -> bool {
    log.len()>0 && (log.last() matches Reply::Stage(reg) && reg.address==at && reg.image.path==path)
}

// Every Encode names its scan cursor. The span from that scan selects bytes
// in the original operand, while the immediately preceding Stage binds an owner.
#[verifier::opaque]
pub(super) open spec fn ledger_file_edits(log:History,at:Address,group:int,input:Seq<u8>) -> PathEdit<Seq<u8>>
    decreases log.len(),
{
    if log.len()==0 { PathEdit::Keep }
    else {
        let before=log.drop_last();
        let edits=ledger_file_edits(before,at,group,input);
        match log.last() {
            Reply::Encode(address,index,cursor,path,reply) if address==at && index==group && cursor>=0 => {
                match obs::lookup(before,(at,Site::Field(group,cursor))) {
                    Some(Reply::Field(_,_,_,Ok(Some(field)))) if field.valid(cursor,input.len()) =>
                        edits.commit(input,field.span.start as int,field.span.end as int,reply,
                            staged_at(before,at.push((group,field.span.start as int)),path)),
                    _ => edits,
                }
            },
            _ => edits,
        }
    }
}

pub(super) proof fn encode_edit(log:History,at:Address,group:int,cursor:int,path:Seq<u8>,
    reply:Option<Seq<u8>>,field:super::bounds::IncludeField,input:Seq<u8>)
    requires obs::lookup(log,(at,Site::Field(group,cursor))) == Some(Reply::Field(at,group,cursor,Ok(Some(field)))),
        0<=cursor, field.valid(cursor,input.len()),
    ensures ledger_file_edits(log.push(Reply::Encode(at,group,cursor,path,reply)),at,group,input) ==
        ledger_file_edits(log,at,group,input).commit(input,field.span.start as int,field.span.end as int,reply,
            staged_at(log,at.push((group,field.span.start as int)),path)),
{
    reveal(ledger_file_edits);
    assert(log.push(Reply::Encode(at,group,cursor,path,reply)).drop_last() =~= log);
}

pub(super) open spec fn writes_field(key:obs::Key,at:Address,group:int) -> bool {
    key.0==at && (key.1 matches Site::Encode(index,cursor) && index==group && cursor>=0)
}

pub(super) proof fn ignore_file_edits(before:History,after:History,region:obs::Region,
    at:Address,group:int,input:Seq<u8>)
    requires obs::grows(before,after,region),
        forall|key:obs::Key| #[trigger] region(key) ==> !writes_field(key,at,group),
    ensures ledger_file_edits(before,at,group,input) == ledger_file_edits(after,at,group,input),
    decreases after.len(),
{
    if before.len() < after.len() {
        let earlier=after.drop_last();
        assert(obs::grows(before,earlier,region)) by {
            assert forall|i:int| 0<=i<before.len() implies #[trigger] earlier[i]==before[i] by {
                assert(after[i]==before[i]);
            }
            assert forall|i:int| before.len()<=i<earlier.len() implies region(#[trigger] earlier[i].key()) by {
                assert(earlier[i]==after[i]);
            }
        }
        assert(region(after.last().key()));
        reveal(ledger_file_edits);
        ignore_file_edits(before,earlier,region,at,group,input);
    } else {
        assert(before =~= after);
    }
}

// A grammar group owns the last slot it consumes. All other slots keep their
// source spelling unless their own group supplied a replacement.
pub(super) open spec fn writes_slot(reply:Reply, at:Address, slot:int) -> bool {
    reply matches Reply::Group(address,start,Some((end,_,_)))
        && address == at && 0 <= start < end && end == slot + 1
}

pub(super) open spec fn group_word(log:History,at:Address,start:int,prefix:Seq<u8>,shape:Shape) -> Option<Seq<u8>> {
    let value = match shape {
        Shape::Word => match obs::lookup(log,(at,Site::Word(start))) {
            Some(Reply::Word(_,_,call)) => call.replacement,
            _ => None,
        },
        Shape::Fields(input,_) => ledger_file_edits(log,at,start,input).replacement(),
    };
    match value { Some(bytes) => Some(prefix + bytes), None => None }
}

pub(super) open spec fn argument(log:History,at:Address,original:Words,slot:int) -> Seq<u8> {
    let groups = log.filter(|reply:Reply| writes_slot(reply,at,slot));
    if groups.len() > 0 {
        match groups.last() {
            Reply::Group(_,start,Some((_,prefix,shape))) =>
                group_word(log,at,start,prefix,shape).unwrap_or(original[slot]),
            _ => original[slot],
        }
    } else { original[slot] }
}

#[verifier::opaque]
pub(super) open spec fn frame_words(log:History,at:Address,original:Words) -> Words {
    Seq::new(original.len(),|i:int| argument(log,at,original,i))
}

pub(super) proof fn frame_words_initial(log:History,at:Address,original:Words)
    requires obs::fresh(log,obs::group_suffix(at,0)),
    ensures frame_words(log,at,original) == original,
{
    reveal(frame_words);
    assert forall|i:int| 0 <= i < original.len() implies
        #[trigger] frame_words(log,at,original)[i] == original[i] by {
        let selects = |reply:Reply| writes_slot(reply,at,i);
        assert forall|p:int| 0 <= p < log.len() implies !selects(#[trigger] log[p]) by {
            if selects(log[p]) { assert((obs::group_suffix(at,0))(log[p].key())); }
        }
        log.lemma_all_neg_filter_empty(selects);
    }
    assert(frame_words(log,at,original) =~= original);
}

pub(super) proof fn frame_words_extend(before:History,after:History,at:Address,original:Words,
    start:int,end:int,prefix:Seq<u8>,shape:Shape,body:obs::Region)
    requires
        0 <= start < end <= original.len(),
        obs::fresh(before,obs::group_suffix(at,start)),
        obs::grows(before.push(Reply::Group(at,start,Some((end,prefix,shape)))),after,body),
        forall|key:obs::Key| #[trigger] body(key) ==>
            (obs::group_suffix(at,start))(key) && !(key.0 == at && key.1 is Group),
    ensures frame_words(after,at,original) == frame_words(before,at,original).update(end-1,
        group_word(after,at,start,prefix,shape).unwrap_or(original[end-1])),
{
    let entry = Reply::Group(at,start,Some((end,prefix,shape)));
    let begun = before.push(entry);
    let tail = after.skip(begun.len() as int);
    let scope = obs::group_suffix(at,start);
    assert(after =~= begun + tail);
    assert(begun.drop_last() =~= before);
    obs::combine(before,begun,after,scope,body);
    reveal(frame_words);
    let output = frame_words(before,at,original).update(end-1,
        group_word(after,at,start,prefix,shape).unwrap_or(original[end-1]));
    assert forall|i:int| 0 <= i < original.len() implies
        #[trigger] frame_words(after,at,original)[i] == output[i] by {
        let selects = |reply:Reply| writes_slot(reply,at,i);
        assert forall|p:int| 0 <= p < tail.len() implies !selects(#[trigger] tail[p]) by {
            assert(tail[p] == after[begun.len()+p]);
            assert(body(tail[p].key()));
        }
        tail.lemma_all_neg_filter_empty(selects);
        Seq::filter_distributes_over_add(begun,tail,selects);
        assert(after.filter(selects) =~= begun.filter(selects));
        reveal(Seq::filter);
        if i != end-1 {
            let old = before.filter(selects);
            assert(after.filter(selects) == old);
            if old.len() > 0 {
                old.lemma_index_contains(old.len()-1);
                before.lemma_filter_pred(selects,old.len()-1);
                before.lemma_filter_contains_rev(selects,old.last());
                let p = choose|p:int| 0 <= p < before.len() && before[p] == old.last();
                assert(!scope(before[p].key()));
                if let Reply::Group(_,id,Some((_,_,kind))) = old.last() {
                    assert(id < start);
                    match kind {
                        Shape::Word => obs::settles(before,after,scope,(at,Site::Word(id))),
                        Shape::Fields(input,_) => {
                            assert forall|key:obs::Key| #[trigger] scope(key) implies !writes_field(key,at,id) by {};
                            ignore_file_edits(before,after,scope,at,id,input);
                        }
                    }
                }
            }
        } else {
            assert(after.filter(selects) == before.filter(selects).push(entry));
            assert(after.filter(selects).last() == entry);
        }
    }
    assert(frame_words(after,at,original) =~= output);
}

pub(super) open spec fn refused(reply:Reply,at:Address) -> bool {
    reply matches Reply::Encode(address,_,_,_,None) && address == at
}

// A staged encoding refusal cuts the walk. At a completed frame, a refusal
// at this address therefore records an optional rebase that could not be used.
pub(super) open spec fn missed(log:History,at:Address,base:int) -> bool {
    exists|i:int| base <= i < log.len() && refused(#[trigger] log[i],at)
}

pub(super) proof fn extend_missed(before:History,after:History,at:Address,base:int)
    requires 0 <= base <= before.len(), super::replay::prefix(before,after),
    ensures missed(after,at,base) == (missed(before,at,base) || missed(after,at,before.len() as int)),
{
    if missed(after,at,base) {
        let i = choose|i:int| base <= i < after.len() && refused(#[trigger] after[i],at);
        if i < before.len() { assert(before[i] == after[i]); }
    }
    if missed(before,at,base) {
        let i = choose|i:int| base <= i < before.len() && refused(#[trigger] before[i],at);
        assert(after[i] == before[i]);
    }
}

pub(super) proof fn preserve_missed(before:History,after:History,at:Address,base:int,region:obs::Region)
    requires 0 <= base <= before.len(), obs::grows(before,after,region),
        forall|key:obs::Key| #[trigger] region(key) ==> !(key.0 == at && key.1 is Encode),
    ensures missed(after,at,base) == missed(before,at,base),
{
    extend_missed(before,after,at,base);
    assert forall|i:int| before.len() <= i < after.len() implies !refused(#[trigger] after[i],at) by {
        assert(region(after[i].key()));
    }
}

}
