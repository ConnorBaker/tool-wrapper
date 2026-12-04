//! Relate each callback to its section's bytes in the image at entry.

use super::super::sections::{Visit, applied, follows, observed, original_payloads, requested};
use super::{Section, Source, layout, plan, selected, selection, within};
use crate::file_bytes::located;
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

    proof fn disjoint_targets<S: Source>(source: &S, name: Seq<u8>, ranges: Seq<(u64, u64)>, i: int, j: int)
        requires plan(source, name) == Ok(ranges), 0 <= i < j < ranges.len(), ranges[i].1 > 0, ranges[j].1 > 0,
        ensures ranges[i].0 as int + ranges[i].1 <= ranges[j].0 || ranges[j].0 as int + ranges[j].1 <= ranges[i].0,
    {
        let layout = layout(source, name)->Ok_0;
        let left = selected_row(layout.sections, layout.sections.len(), i);
        let right = selected_row(layout.sections, layout.sections.len(), j);
        layout.distinct_sections(source, left, right);
    }

    // Applying any prefix of callback writes preserves every byte of a later target.
    proof fn unvisited_byte<S: Source>(source: &S, name: Seq<u8>, ranges: Seq<(u64, u64)>,
        visits: Seq<Visit>, next: int, byte: int)
        requires plan(source, name) == Ok(ranges), within(ranges, source.image().len()),
            follows(visits, ranges), visits.len() <= next < ranges.len(), 0 <= byte < ranges[next].1,
        ensures ({
            let current = applied(source.image(), requested(visits));
            let at = ranges[next].0 + byte;
            current.len() == source.image().len() && current[at] == source.image()[at]
        }),
        decreases visits.len(),
    {
        if visits.len() > 0 {
            let earlier = visits.drop_last();
            assert forall|j: int| 0 <= j < earlier.len() implies #[trigger] earlier[j] == visits[j] by {};
            unvisited_byte(source, name, ranges, earlier, next, byte);
            let last = visits.last();
            if last.selected {
                assert(requested(visits) =~= requested(earlier).push((last.offset, last.after)));
                assert(requested(visits).drop_last() =~= requested(earlier));
                if last.after.len() > 0 { disjoint_targets(source, name, ranges, visits.len() - 1, next); }
            } else { assert(requested(visits) =~= requested(earlier)); }
        }
    }

    pub(crate) proof fn after_visit<S: Source>(source: &S, name: Seq<u8>, ranges: Seq<(u64, u64)>, visits: Seq<Visit>)
        requires plan(source, name) == Ok(ranges), within(ranges, source.image().len()),
            visits.len() > 0, follows(visits, ranges), observed(source.image(), visits),
            original_payloads(source.image(), visits.drop_last()),
        ensures original_payloads(source.image(), visits),
    {
        let last = visits.len() - 1;
        let visit = visits[last];
        let earlier = visits.drop_last();
        assert forall|k: int| 0 <= k < visit.before.len() implies
            #[trigger] visit.before[k] == source.image()[visit.offset + k] by {
            unvisited_byte(source, name, ranges, earlier, last, k);
        }
        assert(visit.before =~= source.image().subrange(visit.offset as int, visit.offset as int + visit.before.len()));
        assert forall|i: int| 0 <= i < visits.len() implies
            located(source.image(), (#[trigger] visits[i]).offset as int, visits[i].before) by {
            if i < last { assert(visits[i] == earlier[i]); }
        }
    }
}
