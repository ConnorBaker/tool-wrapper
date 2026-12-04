//! The terminal branch of the pinned object's GNU/COFF name-table decoder.

use vstd::prelude::*;

verus! {
    // parse_sysv_extended_name has converted the decimal offset, obtained this
    // suffix, and located its first newline or NUL with memchr2.
    fn name_at_terminator(name_data: &[u8], len: usize) -> (r: Result<&[u8], ()>)
        requires len < name_data.len(), name_data@[len as int] == 0 || name_data@[len as int] == 10,
            forall|i:int| 0 <= i < len ==> #[trigger] name_data@[i] != 0 && name_data@[i] != 10,
        ensures r.is_ok() == (name_data@[len as int] == 0 || (len > 0 && name_data@[len-1] == 47)),
            r matches Ok(name) ==> name@ == name_data@.take(if name_data@[len as int] == 0 {len as int} else {len-1})
                && !name@.contains(0) && !name@.contains(10),
    {
        include!(env!("OBJECT_ARCHIVE_SYSV"))
    }
}
