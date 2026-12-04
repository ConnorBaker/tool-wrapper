//! A normalized archive decodes to an empty metadata edit plan.

use super::{edit, header, layout, members};
use crate::file_bytes::overwrite;
use vstd::prelude::*;

verus! {
    /// Unfold the metadata plan by one decoded physical header.
    pub(super) proof fn step(image:Seq<u8>, at:u64, limit:u64, thin:bool, value:Seq<u8>, declared:u64, table:bool, next:u64)
        requires at < next <= limit, image.len() == limit, at as int + header::LENGTH <= limit,
            layout::decoded_at(image.subrange(at as int,at+header::LENGTH),at,limit,thin) == Some((declared,table,next)),
        ensures members(image,at,limit,thin,value) == if edit(image.subrange(at as int,at+header::LENGTH),value) {
            layout::prepend(seq![at],members(image,next,limit,thin,value))
        } else { members(image,next,limit,thin,value) },
    {
        if let Some(tail) = layout::members(image,next,limit,thin) {
            let member = layout::Member {offset:at,declared,table};
            assert((seq![member] + tail).drop_first() =~= tail);
        }
    }

    proof fn same_suffix(a:Seq<u8>, b:Seq<u8>, at:u64, limit:u64, thin:bool, value:Seq<u8>)
        requires a.len() == limit, b.len() == limit, at <= limit,
            forall|p:int| at <= p < limit ==> #[trigger] a[p] == b[p],
        ensures members(a,at,limit,thin,value) == members(b,at,limit,thin,value),
        decreases limit-at,
    {
        if at < limit && at as int + header::LENGTH <= limit {
            let raw = a.subrange(at as int,at+header::LENGTH);
            assert(raw =~= b.subrange(at as int,at+header::LENGTH));
            if let Some((size,table,next)) = layout::decoded_at(raw,at,limit,thin) {
                if at < next <= limit {
                    step(a,at,limit,thin,value,size,table,next);
                    step(b,at,limit,thin,value,size,table,next);
                    same_suffix(a,b,next,limit,thin,value);
                }
            }
        }
    }

    /// Writing the first pending field removes exactly that edit from a fresh wire parse.
    pub(super) proof fn first_edit(image:Seq<u8>, at:u64, limit:u64, thin:bool, value:Seq<u8>, offsets:Seq<u64>)
        requires image.len() == limit, value.len() == header::MODE - header::DATE, at <= limit,
            members(image,at,limit,thin,value) == Some(offsets), offsets.len() > 0,
        ensures at <= offsets.first(), offsets.first() as int + header::LENGTH <= limit,
            members(overwrite(image,offsets.first() as int+header::DATE,value),at,limit,thin,value) == Some(offsets.drop_first()),
        decreases limit-at,
    {
        let raw = image.subrange(at as int,at+header::LENGTH);
        let (size,table,next) = layout::decoded_at(raw,at,limit,thin)->Some_0;
        step(image,at,limit,thin,value,size,table,next);
        let after = overwrite(image,offsets.first() as int+header::DATE,value);
        let updated = after.subrange(at as int,at+header::LENGTH);
        if edit(raw,value) {
            assert(offsets.first() == at);
            assert(updated.take(16) =~= raw.take(16));
            assert(updated.subrange(48,58) =~= raw.subrange(48,58));
            assert(updated.subrange(header::DATE as int,header::MODE as int) =~= value);
            same_suffix(after,image,next,limit,thin,value);
            assert(offsets.drop_first() =~= members(image,next,limit,thin,value)->Some_0);
        } else {
            first_edit(image,next,limit,thin,value,offsets);
            assert(updated =~= raw);
        }
        step(after,at,limit,thin,value,size,table,next);
    }
}
