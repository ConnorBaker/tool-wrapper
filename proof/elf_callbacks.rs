//! Relate each callback to its section's bytes in the image at entry.

use super::super::sections::{Visit, approved, edit_image, follows, prefix_at};
use super::{LayoutView, Section, Source, selected, selection, within};
use crate::file_bytes::{located, overwrite, positioned_write};
use vstd::prelude::*;

verus! {
    // The number of selections preceding the source row is its index in the plan.
    proof fn selected_row(rows: Seq<Section>, n: nat, index: int) -> (row: nat)
        requires n <= rows.len(), 0 <= index < selected(rows, n).len(),
        ensures row < n, selection(rows[row as int]) == Some(selected(rows, n)[index]),
            selected(rows, row).len() == index,
        decreases n,
    {
        if n == 0 {
            assert(rows.take(0) =~= Seq::empty());
            0
        } else {
            let prior = (n - 1) as nat;
            rows.lemma_filter_map_take_succ(|r| selection(r), prior as int);
            if index < selected(rows, prior).len() { selected_row(rows, prior, index) } else { prior }
        }
    }

    proof fn disjoint_targets<S: Source>(source: &S, layout: LayoutView, ranges: Seq<(u64, u64)>, i: int, j: int)
        requires layout.rejection(source) is None, layout.ranges() == ranges, 0 <= i < j < ranges.len(), ranges[i].1 > 0, ranges[j].1 > 0,
        ensures ranges[i].0 as int + ranges[i].1 <= ranges[j].0 || ranges[j].0 as int + ranges[j].1 <= ranges[i].0,
    {
        let left = selected_row(layout.sections, layout.sections.len(), i);
        let right = selected_row(layout.sections, layout.sections.len(), j);
        layout.distinct_sections(source, left, right);
    }

    pub(crate) proof fn after_section<S: Source>(source: &S, layout: LayoutView, ranges: Seq<(u64,u64)>,
        before: Seq<u8>, after: Seq<u8>, visits: Seq<Visit>, buffered: bool, written: Result<(), S::Error>)
        requires
            layout.rejection(source) is None, layout.ranges() == ranges, within(ranges,source.image().len()), follows(visits,ranges), visits.len() > 0,
            edit_image(source.image(),before,visits.drop_last(),visits.len() - 1),
            located(before,visits.last().offset as int,visits.last().before),
            if visits.last().selected {
                positioned_write(before,visits.last().offset,visits.last().after,after,buffered,written)
            } else { written is Ok && after == before },
        ensures edit_image(source.image(),after,visits,visits.len() - (if written is Err { 1int } else { 0int })),
            written is Err && buffered ==> exists|k:int| #[trigger] prefix_at(after,visits.last(),k),
    {
        let n = visits.len() - 1;
        let last = visits[n];
        let earlier = visits.drop_last();
        if written is Err && buffered {
            let k = choose|k:int| 0 <= k <= last.after.len() && after == #[trigger] overwrite(before,last.offset as int,last.after.take(k));
            assert(after.subrange(last.offset as int,last.offset + last.before.len()) =~= last.after.take(k) + last.before.skip(k));
            assert(prefix_at(after,last,k));
        }
        assert forall|i:int| 0 <= i < n implies #[trigger] earlier[i] == visits[i] by {};
        assert forall|k:int| 0 <= k < last.before.len() implies #[trigger] last.before[k] == source.image()[last.offset + k] by {
            let p = last.offset + k;
            if approved(earlier,p) {
                let i = choose|i:int| 0 <= i < n && (#[trigger] earlier[i]).selected && earlier[i].offset <= p < earlier[i].offset + earlier[i].after.len();
                disjoint_targets(source,layout,ranges,i,n);
            }
        }
        assert(last.before =~= source.image().subrange(last.offset as int,last.offset as int + last.before.len()));
        assert forall|i:int| 0 <= i < visits.len() implies
            located(source.image(),(#[trigger] visits[i]).offset as int,visits[i].before) by {
            if i < n { assert(visits[i] == earlier[i]); }
        }
        assert forall|p:int| 0 <= p < source.image().len() && !approved(visits,p) implies #[trigger] after[p] == source.image()[p] by {
            if approved(earlier,p) {
                let i = choose|i:int| 0 <= i < n && (#[trigger] earlier[i]).selected && earlier[i].offset <= p < earlier[i].offset + earlier[i].after.len();
                assert(earlier[i] == visits[i]);
            }
        }
        assert forall|i:int,k:int| 0 <= i < visits.len() - (if written is Err { 1int } else { 0int }) &&
            visits[i].selected && 0 <= k < visits[i].after.len() implies after[visits[i].offset + k] == #[trigger] visits[i].after[k] by {
            let p = visits[i].offset + k;
            if i < n {
                assert(earlier[i] == visits[i]);
                assert(before[p] == earlier[i].after[k]);
                if last.after.len() > 0 { disjoint_targets(source,layout,ranges,i,n); }
                assert(after[p] == before[p]);
            } else {
                assert(i == n && written is Ok);
                assert(after[p] == last.after[k]);
            }
        }
    }
}
