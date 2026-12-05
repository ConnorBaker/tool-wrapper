//! Validate the offsets and section observations supplied by the object reader.

use super::range::{Region, range_end};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../proof/elf_callbacks.rs"]
pub(super) mod callbacks;

pub(super) struct Headers {
    pub size: u64,
    pub header_size: u64,
    pub section_headers: (u64, u64),
    pub program_headers: (u64, u64),
}

pub(super) struct Tables<'a, R> {
    pub headers: Headers,
    pub rows: &'a [R],
    pub names: &'a [u8],
}

pub(super) struct Layout {
    headers: Headers,
    sections: Vec<Section>,
}

pub(super) struct Section {
    pub range: Option<(u64, u64)>,
    pub matches: bool,
    pub compressed: bool,
}

pub(super) enum Fault {
    Malformed,
    Compressed,
}

proof_trait! {
    trait Source {
        spec {
            spec fn image(&self) -> Seq<u8>;
            spec fn object_tables(&self) -> Result<Tables<'_, Self::Raw>,Self::Error>;
            spec fn fresh(cache: &Self::Cache) -> bool;
            spec fn diagnostic(fault: Fault) -> Self::Error;
            spec fn allocation_error() -> Self::Error;
            // A fresh oracle per edit. Each type has one append-only vector;
            // execution stops at its first unsuccessful reservation.
            spec fn budget<T>(&self) -> nat;
        }
        type Error;
        type Raw: ObjectRow;
        type Cache;
        fn cache(&self) -> (c: Self::Cache) { ensures Self::fresh(&c), }
        fn tables<'a>(&'a self, cache: &'a mut Self::Cache) -> (r: Result<Tables<'a,Self::Raw>,Self::Error>) {
            requires Self::fresh(old(cache)),
            ensures r == self.object_tables(),
        }
        fn size(&self) -> (len: u64) { ensures len == self.image().len(), }
        fn error(&self, fault: Fault) -> (e: Self::Error) { ensures e == Self::diagnostic(fault), }
        fn reserve<T>(&self, items: &mut Vec<T>) -> (r: Result<(), Self::Error>) {
            ensures final(items)@ == old(items)@,
                if old(items).len() < self.budget::<T>() { r is Ok } else { r == Err(Self::allocation_error()) },
        }
    }
}

/// One non-null row as interpreted by the object reader.
pub(super) struct Row<'a> {
    pub name: &'a [u8],
    pub range: Option<(u64, u64)>,
    pub compressed: bool,
}

// Apply the pinned row accessors and the editor's empty-name rule together.
macro_rules! read_row {
    ($row:expr, $names:expr) => {{
        if $row.sh_type(LittleEndian) == abi::SHT_NULL {
            return Ok(None);
        }
        // In an empty table index zero still denotes an unnamed section.
        let name = if $names.is_empty() && $row.sh_name(LittleEndian) == 0 {
            $names
        } else {
            $row.name(
                LittleEndian,
                StringTable::lazy(NameBytes($names), 0, $names.len() as u64),
            )
            .map_err(|_| ())?
        };
        let range = $row.file_range(LittleEndian);
        let compressed = $row.sh_flags(LittleEndian).contains(abi::SHF_COMPRESSED);
        Ok(Some(elf::Row {
            name,
            range,
            compressed,
        }))
    }};
}
pub(super) use read_row;

proof_trait! {
    trait ObjectRow {
        spec {
            spec fn observation(&self, names: Seq<u8>) -> Result<Option<(Seq<u8>, Option<(u64,u64)>, bool)>, ()>;
        }
        fn read<'a>(&self, names: &'a [u8]) -> (r: Result<Option<Row<'a>>, ()>) {
            ensures self.observation(names@) == match r {
                Ok(Some(row)) => Ok(Some((row.name@,row.range,row.compressed))),
                Ok(None) => Ok(None),
                Err(()) => Err(()),
            },
        }
    }
}

verus! {
    spec fn selection(row: Section) -> Option<(u64,u64)> { if row.matches { row.range } else { None } }

    spec fn selected(rows: Seq<Section>, n: nat) -> Seq<(u64,u64)> {
        rows.take(n as int).filter_map(|r| selection(r))
    }

    pub(super) open spec fn layout<S: Source>(source: &S, target: Seq<u8>) -> Result<LayoutView, S::Error> {
        match source.object_tables() {
            Err(e) => Err(e),
            Ok(t) => match t.project(source,target,t.rows.len() as nat) {
                Err(e) => Err(e),
                Ok(rows) => Ok(LayoutView { headers:t.headers, sections:rows }),
            },
        }
    }

    pub(super) open spec fn plan<S: Source>(source: &S, target: Seq<u8>) -> Result<Seq<(u64,u64)>, S::Error> {
        match layout(source,target) {
            Err(e) => Err(e),
            Ok(l) => match l.rejection(source) { Some(e) => Err(e), None => Ok(l.ranges()) },
        }
    }

    impl<R: ObjectRow> Tables<'_,R> {
        pub(super) open spec fn project<S: Source>(&self, source: &S, target: Seq<u8>, n: nat)
            -> Result<Seq<Section>,S::Error>
            decreases n,
        {
            if n == 0 { Ok(Seq::empty()) } else {
                match self.project(source,target,(n-1) as nat) {
                    Err(e) => Err(e),
                    Ok(rows) => match self.rows@[n-1].observation(self.names@) {
                        Err(()) => Err(S::diagnostic(Fault::Malformed)),
                        Ok(None) => Ok(rows),
                        Ok(Some((name,range,compressed))) => if rows.len() < source.budget::<Section>() {
                            Ok(rows.push(Section { range, matches:name == target, compressed }))
                        } else { Err(S::allocation_error()) },
                    },
                }
            }
        }
        proof fn first_error<S: Source>(&self, source: &S, target: Seq<u8>, i: nat, n: nat)
            requires i <= n <= self.rows.len(),
            ensures self.project(source,target,i) matches Err(e) ==> self.project(source,target,n) == Err(e),
            decreases n-i,
        {
            if i < n { self.first_error(source,target,i,(n-1) as nat); }
        }
    }
}

/// Drop the bounded metadata cache as soon as the typed rows have been projected.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures layout(source,target@) == match r { Err(e) => Err(e), Ok(l) => Ok(l@) },
))]
pub(super) fn load<S: Source>(source: &S, target: &[u8]) -> Result<Layout, S::Error> {
    let mut cache = source.cache();
    let table = source.tables(&mut cache)?;
    project(source, target, table)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source.object_tables() == Ok(table),
    ensures layout(source,target@) == match r { Err(e) => Err(e), Ok(l) => Ok(l@) },
))]
pub(super) fn project<S: Source>(
    source: &S,
    target: &[u8],
    table: Tables<'_, S::Raw>,
) -> Result<Layout, S::Error> {
    let mut sections = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant source.object_tables() == Ok(table), i <= table.rows.len(),
            table.project(source,target@,i as nat) == Ok(sections@),
        decreases table.rows.len() - i,
    ))]
    while i < table.rows.len() {
        proof! { table.first_error(source, target@, (i+1) as nat, table.rows.len() as nat); }
        match table.rows[i].read(table.names) {
            Err(()) => return Err(source.error(Fault::Malformed)),
            Ok(Some(row)) => {
                source.reserve(&mut sections)?;
                sections.push(Section {
                    matches: crate::bytes::equal(row.name, target),
                    range: row.range,
                    compressed: row.compressed,
                });
            }
            Ok(None) => {}
        }
        i += 1;
    }
    Ok(Layout {
        headers: table.headers,
        sections,
    })
}

verus! {
    pub(super) open spec fn nonempty(regions: Seq<Region>) -> bool {
        forall|i:int| 0 <= i < regions.len() ==> (#[trigger] regions[i]).start < regions[i].end
    }

    pub(super) open spec fn no_edits(regions: Seq<Region>) -> bool {
        forall|i:int| 0 <= i < regions.len() ==> !(#[trigger] regions[i]).edit
    }

    pub(super) open spec fn within(ranges: Seq<(u64,u64)>, len: nat) -> bool {
        forall|i:int| 0 <= i < ranges.len() ==> (#[trigger] ranges[i]).0 as int + ranges[i].1 <= len
    }

    pub(super) open spec fn isolated(regions: Seq<Region>) -> bool {
        forall|i:int,j:int| 0 <= i < j < regions.len() && ((#[trigger] regions[i]).edit || (#[trigger] regions[j]).edit) ==>
            regions[i].end <= regions[j].start || regions[j].end <= regions[i].start
    }

    pub(super) open spec fn add(regions: Seq<Region>, range: (u64,u64), edit: bool) -> Seq<Region> {
        if range.1 == 0 { regions }
        else { regions.push(Region { start: range.0, end: (range.0 + range.1) as u64, edit }) }
    }

    spec fn first<E>(a: Option<E>, b: Option<E>) -> Option<E> { if a is Some { a } else { b } }

    spec fn region_error<S: Source>(s: &S, count: nat, range: (u64,u64)) -> Option<S::Error> {
        if range.0 as int + range.1 > s.image().len() { Some(S::diagnostic(Fault::Malformed)) }
        else if range.1 != 0 && count >= s.budget::<Region>() { Some(S::allocation_error()) }
        else { None }
    }

    pub(super) struct LayoutView {
        pub headers: Headers,
        pub sections: Seq<Section>,
    }

    impl View for Layout {
        type V = LayoutView;
        closed spec fn view(&self) -> Self::V { LayoutView { headers: self.headers, sections: self.sections@ } }
    }

    impl LayoutView {
        closed spec fn structural(&self) -> Seq<Region> {
            add(add(add(Seq::empty(), (0u64,self.headers.header_size),false), self.headers.section_headers,false),self.headers.program_headers,false)
        }
        closed spec fn occupied(&self, n: nat) -> Seq<Region>
            decreases n,
        {
            if n == 0 { self.structural() } else {
                let prev = self.occupied((n-1) as nat);
                let row = self.sections[n-1];
                match row.range { None => prev, Some(range) => add(prev,range,row.matches) }
            }
        }
        pub(super) closed spec fn ranges(&self) -> Seq<(u64,u64)> {
            selected(self.sections,self.sections.len())
        }
        closed spec fn fault<S: Source>(&self, source: &S, n: nat) -> Option<S::Error>
            decreases n,
        {
            if n == 0 {
                let a = (0u64,self.headers.header_size);
                let b = self.headers.section_headers;
                let prefix = add(Seq::empty(),a,false);
                if self.headers.size != source.image().len() { Some(S::diagnostic(Fault::Malformed)) }
                else { first(region_error(source,0,a), first(region_error(source,prefix.len(),b),
                    region_error(source,add(prefix,b,false).len(),self.headers.program_headers))) }
            } else {
                let prior = (n-1) as nat;
                let row = self.sections[n-1];
                first(self.fault(source,prior), match row.range {
                    None => None,
                    Some(range) if row.matches && row.compressed => Some(S::diagnostic(Fault::Compressed)),
                    Some(range) => first(region_error(source,self.occupied(prior).len(),range),
                        if row.matches && selected(self.sections,prior).len() >= source.budget::<(u64,u64)>() {
                            Some(S::allocation_error())
                        } else { None }),
                })
            }
        }
        pub(super) closed spec fn rejection<S: Source>(&self, source: &S) -> Option<S::Error> {
            let n = self.sections.len();
            first(self.fault(source,n), if isolated(self.occupied(n)) { None } else { Some(S::diagnostic(Fault::Malformed)) })
        }
        proof fn prefix<S: Source>(&self, source: &S, first: nat, last: nat)
            requires first <= last <= self.sections.len(),
            ensures self.fault(source,first) is Some ==> self.fault(source,last) == self.fault(source,first),
                self.occupied(first).len() <= self.occupied(last).len(),
                forall|i:int| 0 <= i < self.occupied(first).len() ==>
                    #[trigger] self.occupied(first)[i] == self.occupied(last)[i],
            decreases last-first,
        {
            if first < last { self.prefix(source,first,(last-1) as nat); }
        }

        /// Each selected nonempty file range is separate from every other
        /// nonempty file-backed section, including the section-name table.
        pub(super) proof fn distinct_sections<S: Source>(&self, source: &S, i: nat, j: nat)
            requires self.rejection(source) is None, i != j,
                i < self.sections.len(), j < self.sections.len(),
                self.sections[i as int].matches,
                self.sections[i as int].range matches Some((_, len)) && len > 0,
                self.sections[j as int].range matches Some((_, len)) && len > 0,
            ensures ({
                let a = self.sections[i as int].range->Some_0;
                let b = self.sections[j as int].range->Some_0;
                a.0 as int + a.1 <= b.0 || b.0 as int + b.1 <= a.0
            }),
        {
            let n = self.sections.len();
            let a = self.occupied(i).len() as int;
            let b = self.occupied(j).len() as int;
            self.prefix(source,i+1,n);
            self.prefix(source,j+1,n);
            if i < j { self.prefix(source,i+1,j); } else { self.prefix(source,j+1,i); }
            assert(self.occupied(n)[a] == self.occupied(i+1)[a]);
            assert(self.occupied(n)[b] == self.occupied(j+1)[b]);
            assert(a != b);
            self.prefix(source,0,n);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures source.image().len() <= u64::MAX,
        match region_error(source,old(regions).len() as nat,(offset,size)) {
            None => r is Ok && offset as int + size <= source.image().len() &&
                final(regions)@ == add(old(regions)@,(offset,size),edit),
            Some(e) => r == Err(e),
        },
))]
fn occupy<S: Source>(
    source: &S,
    regions: &mut Vec<Region>,
    (offset, size): (u64, u64),
    edit: bool,
) -> Result<(), S::Error> {
    let Some(end) = range_end(offset, size, source.size()) else {
        return Err(source.error(Fault::Malformed));
    };
    if size != 0 {
        source.reserve(regions)?;
        regions.push(Region {
            start: offset,
            end,
            edit,
        });
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match layout@.rejection(source) {
        Some(e) => r == Err(e),
        None => r matches Ok(ranges) && ranges@ == layout@.ranges() && within(ranges@,source.image().len()),
    },
))]
pub(super) fn editable_ranges<S: Source>(
    source: &S,
    layout: &Layout,
) -> Result<Vec<(u64, u64)>, S::Error> {
    let size = source.size();
    proof! { if layout@.fault(source,0) is Some {
        layout@.prefix(source,0,layout.sections@.len());
    }}
    if layout.headers.size != size {
        return Err(source.error(Fault::Malformed));
    }
    let mut occupied = Vec::new();
    occupy(
        source,
        &mut occupied,
        (0, layout.headers.header_size),
        false,
    )?;
    occupy(source, &mut occupied, layout.headers.section_headers, false)?;
    occupy(source, &mut occupied, layout.headers.program_headers, false)?;
    let mut ranges = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= layout.sections.len(), size == source.image().len(),
            layout@.fault(source,i as nat) is None,
            nonempty(occupied@), ranges.len() == 0 ==> no_edits(occupied@), within(ranges@, size as nat),
            ranges@ == selected(layout.sections@,i as nat), occupied@ == layout@.occupied(i as nat),
        decreases layout.sections.len()-i,
    ))]
    while i < layout.sections.len() {
        proof! { layout.sections@.lemma_filter_map_take_succ(|r| selection(r),i as int); }
        let row = &layout.sections[i];
        i += 1;
        proof! { if layout@.fault(source,i as nat) is Some {
            layout@.prefix(source,i as nat,layout.sections@.len());
        }}
        if let Some(range) = row.range {
            if row.matches && row.compressed {
                return Err(source.error(Fault::Compressed));
            }
            occupy(source, &mut occupied, range, row.matches)?;
            if row.matches {
                source.reserve(&mut ranges)?;
                ranges.push(range);
            }
        }
    }
    if !ranges.is_empty() && !isolated_after_sort(&mut occupied) {
        return Err(source.error(Fault::Malformed));
    }
    Ok(ranges)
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
                implies a[i].end <= a[j].start || a[j].end <= a[i].start by {
            locate_pair(a, b, i, j);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(key => ensures key == region.start,))]
fn region_start(region: &Region) -> u64 {
    region.start
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires nonempty(old(regions)@),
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
        assert forall|i: int| 0 <= i < regions.len() implies
            (#[trigger] regions@[i]).start < regions@[i].end by { occurrence(regions@,input,i); }
        if isolated(input) { isolation_permuted(regions@,input); }
        if isolated(regions@) { isolation_permuted(input,regions@); }
    }
    super::range::isolated_edits(regions)
}
