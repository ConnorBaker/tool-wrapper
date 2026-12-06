//! A normalized archive decodes to an empty metadata edit plan.

use super::{edit, header, layout, members};
use crate::file_bytes::overwrite;
use vstd::prelude::*;

verus! {
    proof fn same_suffix(a:Seq<u8>, b:Seq<u8>, at:u64, limit:u64, thin:bool, value:Seq<u8>)
        requires a.len() == limit, b.len() == limit, at <= limit,
            forall|p:int| at <= p < limit ==> #[trigger] a[p] == b[p],
        ensures members(a,at,limit,thin,value) == members(b,at,limit,thin,value),
        decreases limit-at,
    {
        if at < limit && at as int + header::LENGTH <= limit {
            let raw = a.subrange(at as int,at+header::LENGTH);
            assert(raw =~= b.subrange(at as int,at+header::LENGTH));
            if let Some((member,next)) = layout::decoded_at(raw,at,limit,thin) {
                if at < next <= limit {
                    same_suffix(a,b,next,limit,thin,value);
                }
            }
        }
    }

    /// Writing the first pending field removes exactly that edit from a fresh wire parse.
    pub(super) proof fn first_edit(image:Seq<u8>, at:u64, limit:u64, thin:bool, value:Seq<u8>, offsets:Seq<u64>)
        requires image.len() == limit, value.len() == header::MODE - header::DATE, at <= limit,
            members(image,at,limit,thin,value) == Some(offsets), offsets.len() > 0,
        ensures at + header::DATE <= offsets.first(),
            offsets.first() as int + header::LENGTH <= limit + header::DATE,
            members(overwrite(image,offsets.first() as int,value),at,limit,thin,value) == Some(offsets.drop_first()),
        decreases limit-at,
    {
        let raw = image.subrange(at as int,at+header::LENGTH);
        let (member,next) = layout::decoded_at(raw,at,limit,thin)->Some_0;
        let after = overwrite(image,offsets.first() as int,value);
        let updated = after.subrange(at as int,at+header::LENGTH);
        if edit(raw,value) {
            assert(offsets.first() as int == at + header::DATE);
            assert(updated.take(16) =~= raw.take(16));
            assert(updated.subrange(48,58) =~= raw.subrange(48,58));
            assert(updated.subrange(header::DATE as int,header::MODE as int) =~= value);
            same_suffix(after,image,next,limit,thin,value);
            assert(offsets.drop_first() =~= members(image,next,limit,thin,value)->Some_0);
        } else {
            first_edit(image,next,limit,thin,value,offsets);
            assert(updated =~= raw);
        }
    }
}
