//! Validate the ranges and names of the admitted ELF section rows.

use super::object_row::{self, Observed};
use crate::file_bytes::range_end;
use std::ops::Range;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../proof/artifact/elf_callbacks.rs"]
pub(super) mod callbacks;

// Include the ELF and table headers. Only overlaps involving an editable
// region could affect an unintended byte. The public planning law uses
// this type to name the allocation budget for regions.
pub(super) struct Region {
    start: u64,
    end: u64,
    edit: bool,
}

pub(super) struct Headers {
    pub size: u64,
    pub header_size: u64,
    pub section_headers: Range<u64>,
    pub program_headers: Range<u64>,
}

verus! {
    impl Headers {
        pub(super) open spec fn valid(self) -> bool {
            self.header_size <= self.size
                && self.section_headers.start <= self.section_headers.end <= self.size
                && self.program_headers.start <= self.program_headers.end <= self.size
        }
    }
}

pub(super) struct Table<R, N> {
    pub headers: Headers,
    pub rows: R,
    pub names: N,
}

pub(super) type Tables<'a> = Table<&'a [object_row::Header], &'a [u8]>;

type Extent = (u64, u64);

pub(super) struct Plan(Vec<Extent>);

impl Plan {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self@,))]
    pub(super) fn ranges(&self) -> &[Extent] {
        &self.0
    }
}

#[cfg(verus_keep_ghost)]
use crate::native_artifact::Error;
#[cfg(not(verus_keep_ghost))]
use std::io::Error;

#[cfg(not(verus_keep_ghost))]
use super::object_elf::{compressed_section, malformed_elf};

#[cfg(not(verus_keep_ghost))]
fn reserve<T>(items: &mut Vec<T>) -> Result<(), Error> {
    items
        .try_reserve(1)
        .map_err(|_| std::io::ErrorKind::OutOfMemory.into())
}

verus! {
    pub(super) fn malformed_elf() -> (e:Error) ensures e == Error::Malformed { Error::Malformed }
    fn compressed_section() -> (e:Error) ensures e == Error::CompressedSection { Error::CompressedSection }

    // Each vector grows by one slot at a time. A refusal ends selection.
    pub(super) trait Reservations {
        type Failure;
        spec fn budget<T>(&self) -> nat;
        fn try_reserve<T>(&self, items:&mut Vec<T>, count:usize) -> (r:Result<(),Self::Failure>)
            requires count == 1,
            ensures final(items)@ == old(items)@, (r is Ok) == (old(items).len() < self.budget::<T>());
    }

    fn reserve<B:Reservations,T>(alloc:&B,items:&mut Vec<T>) -> (r:Result<(),Error>)
        ensures final(items)@ == old(items)@,
            if old(items).len() < alloc.budget::<T>() { r is Ok } else { r == Err(Error::Allocation) },
    {
        match alloc.try_reserve(items,1) { Ok(()) => Ok(()), Err(_) => Err(Error::Allocation) }
    }
}

verus! {
    pub(super) type TableValues = Table<Seq<Seq<u8>>,Seq<u8>>;

    impl View for Tables<'_> {
        type V = TableValues;
        open(super) spec fn view(&self) -> Self::V {
            Table { headers:self.headers, rows:self.rows@.map_values(|row:object_row::Header| row@), names:self.names@ }
        }
    }

    pub(super) open spec fn values<E>(tables:Result<Tables<'_>,E>) -> Result<TableValues,E> {
        match tables { Ok(t) => Ok(t@), Err(e) => Err(e) }
    }

    pub(super) struct Capacity { pub regions:nat, pub targets:nat }

    pub(super) open spec fn capacity<B:Reservations>(s:&B) -> Capacity {
        Capacity { regions:s.budget::<Region>(), targets:s.budget::<Extent>() }
    }

    spec fn then<T,U,E>(value: Result<T,E>, next: spec_fn(T) -> Result<U,E>) -> Result<U,E> {
        match value { Ok(value) => next(value), Err(e) => Err(e) }
    }

    impl View for Plan {
        type V = Seq<Extent>;
        closed spec fn view(&self) -> Self::V { self.0@ }
    }

    pub(super) open spec fn meaning<E>(result: Result<Plan,E>) -> Result<Seq<Extent>,E> {
        match result { Ok(plan) => Ok(plan@), Err(e) => Err(e) }
    }

    spec fn take_region(region: Region) -> Option<Extent> {
        if region.edit { Some((region.start, (region.end - region.start) as u64)) } else { None }
    }

    spec fn selection(regions: Seq<Region>) -> Seq<Extent> { regions.filter_map(|r| take_region(r)) }

    pub(super) open spec fn fits(ranges: Seq<Extent>, size: nat) -> bool {
        forall|i:int| 0 <= i < ranges.len() ==> (#[trigger] ranges[i]).0 as int + ranges[i].1 <= size
    }

    pub(super) open spec fn disjoint(ranges: Seq<Extent>) -> bool {
        forall|i:int,j:int| 0 <= i < j < ranges.len() && (#[trigger] ranges[i]).1 > 0 && (#[trigger] ranges[j]).1 > 0 ==>
            ranges[i].0 as int + ranges[i].1 <= ranges[j].0 || ranges[j].0 as int + ranges[j].1 <= ranges[i].0
    }

    spec fn overlaps(a: Region, b: Region) -> bool {
        a.start < a.end && b.start < b.end && a.end > b.start && b.end > a.start
    }

    spec fn isolated(regions: Seq<Region>) -> bool { isolated_prefix(regions, regions.len()) }

    spec fn isolated_prefix(regions: Seq<Region>, n: nat) -> bool {
        forall|i:int,j:int| 0 <= i < j < n && ((#[trigger] regions[i]).edit || (#[trigger] regions[j]).edit) ==>
            !overlaps(regions[i],regions[j])
    }

    spec fn unselected(regions: Seq<Region>) -> bool {
        forall|i:int| 0 <= i < regions.len() ==> !(#[trigger] regions[i]).edit
    }

    type Declaration = Result<Option<Region>,Error>;

    spec fn region(size:nat, range:Extent, edit:bool) -> Declaration {
        let (start,len) = range;
        if start + len > size { Err(Error::Malformed) }
        else { planned_region(start,(start + len) as u64,edit) }
    }

    spec fn planned_region(start:u64, end:u64, edit:bool) -> Declaration {
        if start == end && !edit { Ok(None) }
        else { Ok(Some(Region {start,end,edit})) }
    }

    // The two budgets describe successful reservations in the two vectors.
    spec fn retain(cap:Capacity, regions:Seq<Region>, next:Declaration) -> Result<Seq<Region>,Error> {
        match next {
            Err(e) => Err(e),
            Ok(None) => Ok(regions),
            Ok(Some(r)) => if regions.len() >= cap.regions
                || r.edit && selection(regions).len() >= cap.targets {
                Err(Error::Allocation)
            } else { Ok(regions.push(r)) },
        }
    }

    spec fn prefix(cap:Capacity, declarations:Seq<Declaration>, n:nat)
        -> Result<Seq<Region>,Error>
        decreases n,
    {
        if n == 0 { Ok(Seq::empty()) }
        else { then(prefix(cap,declarations,(n-1) as nat), |rs| retain(cap,rs,declarations[n-1])) }
    }

    spec fn layout(ds:Seq<Declaration>) -> Seq<Region> { ds.filter_map(|d:Declaration| d.unwrap_or(None)) }

    spec fn fits_storage(cap:Capacity, ds:Seq<Declaration>) -> bool {
        &&& forall|i:int| 0 <= i < ds.len() ==> (#[trigger] ds[i]) is Ok
        &&& layout(ds).len() <= cap.regions
        &&& selection(layout(ds)).len() <= cap.targets
    }

    // Short-circuiting at the first failed declaration preserves exactly the
    // layouts that fit, in declaration order.
    proof fn prefix_law(cap:Capacity, ds:Seq<Declaration>, n:nat)
        requires n <= ds.len(),
        ensures prefix(cap,ds,n).is_ok() == fits_storage(cap,ds.take(n as int)),
            prefix(cap,ds,n) matches Ok(rs) ==> rs == layout(ds.take(n as int)),
        decreases n,
    {
        if n == 0 { return; }
        let i = n-1;
        prefix_law(cap,ds,i as nat);
        ds.lemma_filter_map_take_succ(|d:Declaration| d.unwrap_or(None),i);
        let before = layout(ds.take(i));
        let after = layout(ds.take(n as int));
        if ds[i].unwrap_or(None) is Some {
            after.lemma_filter_map_take_succ(|r| take_region(r),before.len() as int);
            assert(after.take(before.len() as int) =~= before);
            assert(after.take(after.len() as int) =~= after);
        }
        assert((forall|j:int| 0 <= j < n ==> (#[trigger] ds.take(n as int)[j]) is Ok)
            == ((forall|j:int| 0 <= j < i ==> (#[trigger] ds.take(i)[j]) is Ok) && ds[i] is Ok));
    }

    impl TableValues {
        spec fn declarations(&self, target:Seq<u8>) -> Seq<Declaration> {
            let h = self.headers;
            let size = h.size as nat;
            seq![planned_region(0u64,h.header_size,false),
                planned_region(h.section_headers.start,h.section_headers.end,false),
                planned_region(h.program_headers.start,h.program_headers.end,false)] + self.rows.map_values(|row:Seq<u8>|
                match crate::elf_wire_rows::observation(row,self.names) {
                    Err(()) => Err(Error::Malformed),
                    Ok(Some((name,Some(range),compressed))) =>
                        if name == target && compressed { Err(Error::CompressedSection) }
                        else { region(size,range,name == target) },
                    _ => Ok(None),
                })
        }

        spec fn collect(&self, cap:Capacity, target:Seq<u8>, n:nat) -> Result<Seq<Region>,Error> {
            prefix(cap,self.declarations(target),n+3)
        }

        proof fn first_error(&self, cap:Capacity, target: Seq<u8>, first: nat, last: nat)
            requires first <= last <= self.rows.len(),
            ensures self.collect(cap,target,first) matches Err(e) ==> self.collect(cap,target,last) == Err(e),
            decreases last-first,
        {
            if first < last { self.first_error(cap,target,first,(last-1) as nat); }
        }

        pub(super) closed spec fn plan(&self, cap:Capacity, target: Seq<u8>) -> Result<Seq<Extent>, Error> {
            then(self.collect(cap,target,self.rows.len()), |regions: Seq<Region>|
                if isolated(regions) { Ok(selection(regions)) } else { Err(Error::Malformed) })
        }

        pub(super) closed spec fn eligible(&self, cap:Capacity, target:Seq<u8>) -> Option<Seq<Extent>> {
            let ds = self.declarations(target);
            if fits_storage(cap,ds) && isolated(layout(ds)) {
                Some(selection(layout(ds)))
            } else { None }
        }

        proof fn plan_law(&self, cap:Capacity, target:Seq<u8>)
            ensures self.eligible(cap,target) == self.plan(cap,target).ok(),
        {
            let ds = self.declarations(target);
            prefix_law(cap,ds,ds.len());
            assert(ds.take(ds.len() as int) =~= ds);
        }
    }

    pub(super) open spec fn prepared(cap:Capacity, target:Seq<u8>,
        observed:Result<TableValues,Error>, planned:Result<Seq<Extent>,Error>,
    ) -> bool {
        match observed {
            Err(e) => planned == Err(e),
            Ok(t) => planned == t.plan(cap,target) && t.eligible(cap,target) == planned.ok(),
        }
    }

    /// The callback order is the order of the selected occurrences in the plan.
    proof fn selected_at(regions: Seq<Region>, n: nat, i: int) -> (j: nat)
        requires n <= regions.len(), 0 <= i < selection(regions.take(n as int)).len(),
        ensures j < n, take_region(regions[j as int]) == Some(selection(regions.take(n as int))[i]),
            selection(regions.take(j as int)).len() == i,
        decreases n,
    {
        if n == 0 { 0 } else {
            let prior = (n-1) as nat;
            regions.lemma_filter_map_take_succ(|r| take_region(r), prior as int);
            if i < selection(regions.take(prior as int)).len() {
                selected_at(regions,prior,i)
            } else { prior }
        }
    }

    proof fn disjoint_targets(regions: Seq<Region>, targets: Seq<Extent>)
        requires isolated(regions), targets == selection(regions),
            forall|i:int| 0 <= i < regions.len() ==> (#[trigger] regions[i]).start <= regions[i].end,
        ensures disjoint(targets),
    {
        assert(regions.take(regions.len() as int) =~= regions);
        assert forall|i:int,j:int| 0 <= i < j < targets.len() && (#[trigger] targets[i]).1 > 0 &&
            (#[trigger] targets[j]).1 > 0 implies
            targets[i].0 as int + targets[i].1 <= targets[j].0 || targets[j].0 as int + targets[j].1 <= targets[i].0 by {
            let a = selected_at(regions,regions.len(),i) as int;
            let b = selected_at(regions,regions.len(),j) as int;
            assert(a != b && !overlaps(regions[a],regions[b]));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires span.start <= span.end <= size@,
        old(targets)@ == selection(old(regions)@), fits(old(targets)@,size@),
        old(targets).len() == 0 ==> unselected(old(regions)@),
        forall|i:int| 0 <= i < old(regions).len() ==> (#[trigger] old(regions)@[i]).start <= old(regions)@[i].end,
    ensures match retain(capacity(alloc),old(regions)@,planned_region(span.start,span.end,edit)) {
        Err(e) => r == Err(e),
        Ok(planned) => r is Ok && planned == final(regions)@ && final(targets)@ == selection(planned) &&
            fits(final(targets)@,size@) &&
            (final(targets).len() == 0 ==> unselected(planned)) &&
            forall|i:int| 0 <= i < final(regions).len() ==> (#[trigger] final(regions)@[i]).start <= final(regions)@[i].end,
    },
))]
fn append<#[cfg(verus_keep_ghost)] B: Reservations>(
    #[cfg(verus_keep_ghost)] alloc: &B,
    #[cfg(verus_keep_ghost)] size: Ghost<nat>,
    regions: &mut Vec<Region>,
    targets: &mut Vec<Extent>,
    span: Range<u64>,
    edit: bool,
) -> Result<(), Error> {
    let Range { start, end } = span;
    if start != end || edit {
        with_actor!(alloc, reserve(regions))?;
        regions.push(Region { start, end, edit });
        if edit {
            with_actor!(alloc, reserve(targets))?;
            targets.push((start, end - start));
        }
        proof! {
            let before = old(regions)@;
            assert(regions@.take(before.len() as int) =~= before);
            assert(regions@.take(regions@.len() as int) =~= regions@);
            regions@.lemma_filter_map_take_succ(|x| take_region(x),before.len() as int);
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires admitted matches Ok(table) ==> table.headers.valid() && table.headers.size == size@,
    ensures prepared(capacity(alloc),target@,values(admitted),meaning(r)),
        r matches Ok(p) ==> fits(p@,size@) && disjoint(p@),
))]
pub(super) fn prepare<#[cfg(verus_keep_ghost)] B: Reservations>(
    #[cfg(verus_keep_ghost)] alloc: &B,
    #[cfg(verus_keep_ghost)] size: Ghost<nat>,
    target: &[u8],
    admitted: Result<Tables<'_>, Error>,
) -> Result<Plan, Error> {
    proof! { if let Ok(t) = &admitted { t@.plan_law(capacity(alloc),target@); } }
    with_actor!((alloc, size), project(target, admitted?))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires table.headers.valid(), table.headers.size == size@,
    ensures meaning(r) == table@.plan(capacity(alloc),target@),
        r matches Ok(p) ==> fits(p@,size@) && disjoint(p@),
))]
pub(super) fn project<#[cfg(verus_keep_ghost)] B: Reservations>(
    #[cfg(verus_keep_ghost)] alloc: &B,
    #[cfg(verus_keep_ghost)] size: Ghost<nat>,
    target: &[u8],
    table: Tables<'_>,
) -> Result<Plan, Error> {
    let h = table.headers;
    let mut regions = Vec::new();
    let mut targets = Vec::new();
    proof! {
        table@.first_error(capacity(alloc),target@,0,table.rows.len() as nat);
        reveal_with_fuel(prefix,4);
    }
    with_actor!(
        (alloc, size),
        append(&mut regions, &mut targets, 0..h.header_size, false)
    )?;
    with_actor!(
        (alloc, size),
        append(&mut regions, &mut targets, h.section_headers, false)
    )?;
    with_actor!(
        (alloc, size),
        append(&mut regions, &mut targets, h.program_headers, false)
    )?;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant h == table.headers, h.size == size@, i <= table.rows.len(),
            table@.collect(capacity(alloc),target@,i as nat) == Ok(regions@),
            targets@ == selection(regions@), fits(targets@,size@),
            targets.len() == 0 ==> unselected(regions@),
            forall|j:int| 0 <= j < regions.len() ==> (#[trigger] regions@[j]).start <= regions@[j].end,
        decreases table.rows.len() - i,
    ))]
    while i < table.rows.len() {
        proof! { table@.first_error(capacity(alloc),target@,(i+1) as nat,table.rows.len() as nat); }
        let Ok(row) = object_row::observe(&table.rows[i], table.names) else {
            return Err(malformed_elf());
        };
        if let Some(Observed {
            name,
            range: Some(range),
            compressed,
        }) = row
        {
            let edit = crate::bytes::equal(name, target);
            if edit && compressed {
                return Err(compressed_section());
            }
            proof! { assert(table@.declarations(target@)[i+3] == region(h.size as nat,range,edit)); }
            let (start, len) = range;
            let Some(end) = range_end(start, len, h.size) else {
                return Err(malformed_elf());
            };
            with_actor!(
                (alloc, size),
                append(&mut regions, &mut targets, start..end, edit)
            )?;
        }
        i += 1;
    }
    proof_decl! { let ghost entry = regions@; }
    if !targets.is_empty() && !isolated_after_sort(&mut regions) {
        return Err(malformed_elf());
    }
    proof! { disjoint_targets(entry,targets@); }
    Ok(Plan(targets))
}

verus! {
    proof fn occurrence(a: Seq<Region>, b: Seq<Region>, i: int) -> (j: int)
        requires a.to_multiset() == b.to_multiset(), 0 <= i < a.len(),
        ensures 0 <= j < b.len(), b[j] == a[i],
    {
        vstd::seq_lib::to_multiset_contains(a, a[i]);
        vstd::seq_lib::to_multiset_contains(b, a[i]);
        a.lemma_index_contains(i);
        b.lemma_contains_to_index(a[i])
    }

    /// A multiset preserves distinct occurrences, including two identical region records.
    proof fn locate_pair(a: Seq<Region>, b: Seq<Region>, i: int, j: int)
        requires a.to_multiset() == b.to_multiset(), 0 <= i < j < a.len(),
        ensures exists|x: int, y: int| 0 <= x < b.len() && 0 <= y < b.len() && x != y &&
            #[trigger] b[x] == a[i] && #[trigger] b[y] == a[j],
    {
        broadcast use vstd::seq_lib::to_multiset_remove;
        let x = occurrence(a,b,i);
        assert(a.remove(i)[j - 1] == a[j]);
        let k = occurrence(a.remove(i),b.remove(x),j-1);
        let y = if k < x { k } else { k + 1 };
        assert(b[y] == a[j]);
    }

    proof fn isolation_permuted(a: Seq<Region>, b: Seq<Region>)
        requires a.to_multiset() == b.to_multiset(), isolated(b),
        ensures isolated(a),
    {
        assert forall|i: int, j: int| 0 <= i < j < a.len() && ((#[trigger] a[i]).edit || (#[trigger] a[j]).edit)
                implies !overlaps(a[i],a[j]) by {
            locate_pair(a, b, i, j);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(key => ensures key == region.start,))]
fn region_start(region: &Region) -> u64 {
    region.start
}

#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == isolated(old(regions)@),
))]
fn isolated_after_sort(regions: &mut [Region]) -> bool {
    proof_decl! { let ghost input = regions@; }
    regions.sort_unstable_by_key(region_start);
    proof! {
        assert forall|i: int, j: int| 0 <= i < j < regions.len() implies
            (#[trigger] regions@[i]).start <= (#[trigger] regions@[j]).start by {
            assert(call_ensures(region_start, (&regions@[i],), regions@[i].start));
            assert(call_ensures(region_start, (&regions@[j],), regions@[j].start));
        }
        if isolated(input) { isolation_permuted(regions@,input); }
        if isolated(regions@) { isolation_permuted(input,regions@); }
    }
    // In start order a nonempty region can collide only with an earlier end
    // beyond its start. An edited region must clear every earlier end.
    let mut end = 0;
    let mut edit_end = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= regions.len(), isolated_prefix(regions@, i as nat),
            forall|j:int| 0 <= j < i && (#[trigger] regions@[j]).start < regions@[j].end ==> regions@[j].end <= end
                && (regions@[j].edit ==> regions@[j].end <= edit_end),
            isolated(regions@) ==> forall|j:int| i <= j < regions.len() && (#[trigger] regions@[j]).start < regions@[j].end ==>
                edit_end <= regions@[j].start && (regions@[j].edit ==> end <= regions@[j].start),
        decreases regions.len()-i,
    ))]
    while i < regions.len() {
        let region = &regions[i];
        i += 1;
        if region.start >= region.end {
            continue;
        }
        if edit_end > region.start || (region.edit && end > region.start) {
            return false;
        }
        end = end.max(region.end);
        if region.edit {
            edit_end = region.end;
        }
    }
    true
}
