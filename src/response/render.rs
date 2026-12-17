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

// The completed group interval can replace only the last word it consumed.
pub(super) open spec fn group_edit(log: History, item: History) -> Option<(int, Seq<u8>)> {
    match item[0] {
        Reply::Group(at, start, Some((next, prefix, shape))) => {
            let bytes = match shape {
                Shape::Word => match item.last() {
                    Reply::Word(_, _, call) => call.replacement,
                    _ => None,
                },
                Shape::Fields(input, _) => ledger_file_edits(log, at, start, input).replacement(),
            };
            match bytes { Some(bytes) => Some((next - 1, prefix + bytes)), None => None }
        },
        _ => None,
    }
}

pub(super) open spec fn group_output(log: History, item: History, prior: Words) -> Words {
    match group_edit(log,item) { Some((slot,word)) => prior.update(slot,word), None => prior }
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
