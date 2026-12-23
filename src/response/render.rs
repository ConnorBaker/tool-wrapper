//! Edits derived from the completed occurrences of a response walk.

use super::{
    model::Address,
    observations::{self as obs, History, Reply},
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
