#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) use crate::file_bytes::range_end;

// Sorted, nonempty file regions, including the ELF and table headers. Only
// an overlap involving an editable region could affect an unintended byte.
pub(super) struct Region {
    pub start: u64,
    pub end: u64,
    pub edit: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == forall|i:int, j:int| 0 <= i < j < regions.len() &&
        (regions@[i].edit || regions@[j].edit) ==> regions@[i].end <= regions@[j].start,
))]
pub(super) fn isolated_edits(regions: &[Region]) -> bool {
    let mut end = 0;
    let mut edit_end = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= regions.len(),
            forall|j:int| 0 <= j < i ==> regions@[j].end <= end
                && (regions@[j].edit ==> regions@[j].end <= edit_end),
            end == 0 || exists|j:int| 0 <= j < i && regions@[j].end == end,
            edit_end == 0 || exists|j:int| 0 <= j < i && regions@[j].edit && regions@[j].end == edit_end,
            forall|a:int,b:int| 0 <= a < b < i && (regions@[a].edit || regions@[b].edit)
                ==> regions@[a].end <= regions@[b].start,
        decreases regions.len()-i,
    ))]
    while i < regions.len() {
        let region = &regions[i];
        if edit_end > region.start || (region.edit && end > region.start) {
            return false;
        }
        end = end.max(region.end);
        if region.edit {
            edit_end = edit_end.max(region.end);
        }
        i += 1;
    }
    true
}
