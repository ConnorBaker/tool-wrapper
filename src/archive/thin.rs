//! Selection of GNU thin archive members and ordered delivery of validated paths.

use super::header::{self, Raw};
use super::index::{self, Indexed, Table, TableRange};
use super::layout;
use std::collections::HashSet;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash;

// Pinned object probes these leading physical headers to determine the archive variant.
pub(super) const PROBE_HEADERS: usize = 4;

pub(super) enum Kind {
    Symbol,
    Names,
    Ordinary,
    Reference,
    Invalid,
}

verus! {
    pub(super) open spec fn kind(field: Seq<u8>) -> Kind {
        let raw = field.take(header::trim_end(field));
        if raw == header::SYMBOL32@ || raw == header::SYMBOL64@ { Kind::Symbol }
        else if raw == header::NAMES@ { Kind::Names }
        else if raw.len() >= 3 && raw[0] == 35 && raw[1] == 49 && raw[2] == 47 { Kind::Invalid }
        else if raw.len() > 0 && raw[0] == 47 {
            if crate::decimal::digits(raw.skip(1)) || index::nested_offset(field) is Some {Kind::Reference} else {Kind::Invalid}
        } else { Kind::Ordinary }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == kind(field@),))]
fn classify(field: &[u8]) -> Kind {
    let raw = header::unpad(field);
    if crate::bytes::equal(raw, header::SYMBOL32) || crate::bytes::equal(raw, header::SYMBOL64) {
        return Kind::Symbol;
    }
    if crate::bytes::equal(raw, header::NAMES) {
        return Kind::Names;
    }
    if raw.len() >= 3 && raw[0] == b'#' && raw[1] == b'1' && raw[2] == b'/' {
        return Kind::Invalid;
    }
    if raw.is_empty() || raw[0] != b'/' {
        return Kind::Ordinary;
    }
    if raw[1..].iter().all(crate::decimal::is_digit) || index::nested(field).is_some() {
        Kind::Reference
    } else {
        Kind::Invalid
    }
}

verus! {
    pub(super) struct Plan {
        pub valid: bool, pub entries: Seq<Indexed>, pub table: Option<TableRange>,
    }

    // Fixed-size Rust fields are represented by their byte views in the image.
    pub(super) open spec fn raw_at(image:Seq<u8>, at:u64) -> Raw {
        choose|raw:Raw| raw@ == image.subrange(at as int,at+header::LENGTH)
    }

    proof fn read_at(image:Seq<u8>, at:u64, raw:Raw)
        requires index::located(image,at as int,raw@),
        ensures raw_at(image,at) == raw,
    {
        assert(exists|r:Raw| r@ == image.subrange(at as int,at+header::LENGTH));
        assert(raw_at(image,at) =~= raw);
    }

    // Select by physical ordinal. Deduplication compares all sixteen wire
    // bytes, so distinct fields resolving to the same path are both visited.
    pub(super) open spec fn field_at(log:Seq<layout::Member>, image:Seq<u8>, i:int) -> Seq<u8> {
        raw_at(image,log[i].offset)@.take(16)
    }
    pub(super) open spec fn ordinary(field:Seq<u8>) -> bool { kind(field) is Ordinary || kind(field) is Reference }

    pub(super) open spec fn earlier(log:Seq<layout::Member>, image:Seq<u8>, n:int, key:Seq<u8>) -> bool {
        exists|j:int| 0 <= j < n && #[trigger] field_at(log,image,j) == key
    }
    pub(super) open spec fn table_at(log:Seq<layout::Member>, image:Seq<u8>, i:int) -> bool {
        kind(field_at(log,image,i)) is Names
    }
    pub(super) open spec fn preceding_table(log:Seq<layout::Member>, image:Seq<u8>, n:int) -> bool {
        exists|j:int| 0 <= j < n && #[trigger] table_at(log,image,j)
    }
    pub(super) open spec fn stored_range(m:layout::Member) -> TableRange {
        TableRange {start:(m.offset+header::LENGTH) as u64, size:m.declared}
    }
    pub(super) open spec fn retained(log:Seq<layout::Member>, image:Seq<u8>) -> spec_fn(int) -> Option<Indexed> {
        |i:int| {
            let m = log[i];
            let field = field_at(log,image,i);
            let visit = ordinary(field) && !earlier(log,image,i,field);
            if i < PROBE_HEADERS || visit { Some(Indexed {offset:m.offset,raw:raw_at(image,m.offset),visit}) }
            else { None }
        }
    }
    // All references follow the unique table. A malformed physical layout
    // invalidates the whole collection before callback dispatch begins.
    pub(super) open spec fn valid_at(log:Seq<layout::Member>, image:Seq<u8>, i:int) -> bool {
        let m = log[i];
        let k = kind(field_at(log,image,i));
        &&& header::describes(raw_at(image,m.offset)@,m.declared,m.table) && !(k is Invalid)
        &&& (k is Names ==> !preceding_table(log,image,i))
        &&& (k is Reference ==> preceding_table(log,image,i))
    }
    pub(super) open spec fn positions(n:nat) -> Seq<int> {Seq::new(n,|i:int| i)}
    pub(super) open spec fn project(log:Seq<layout::Member>, image:Seq<u8>) -> Plan {
        let n = log.len() as int;
        Plan {
            valid: forall|i:int| 0 <= i < n ==> #[trigger] valid_at(log,image,i),
            entries: positions(log.len()).filter_map(retained(log,image)),
            table: if preceding_table(log,image,n) {
                let i=choose|i:int| 0 <= i < n && #[trigger] table_at(log,image,i);
                Some(stored_range(log[i]))
            } else { None },
        }
    }

    #[verifier::opaque]
    pub(super) open spec fn scanned(image:Seq<u8>, first:u64, size:u64,
        entries:Seq<Indexed>, range:Option<TableRange>) -> bool {
        &&& index::ordered(entries)
        &&& index::headers_located(image,entries)
        &&& {
            let log = modeled(image,first,size);
            let plan = project(log,image);
            &&& wire(log,image,first,size)
            &&& entries == plan.entries && range == plan.table
        }
    }

    #[verifier::opaque]
    pub(super) open spec fn wire(log:Seq<layout::Member>, image:Seq<u8>, first:u64, size:u64) -> bool {
        &&& layout::members(image,first,size,true) == Some(log)
        &&& project(log,image).valid
    }

    pub(super) open spec fn modeled(image:Seq<u8>, first:u64, size:u64) -> Seq<layout::Member> {
        match layout::members(image,first,size,true) {Some(log) => log, None => Seq::empty()}
    }

    proof fn valid_prefix(prefix: Seq<layout::Member>, tail: Seq<layout::Member>, image: Seq<u8>)
        requires project(prefix + tail, image).valid,
        ensures project(prefix, image).valid,
    {
        assert(prefix.take(prefix.len() as int) =~= (prefix + tail).take(prefix.len() as int));
        same_prefix(prefix,prefix+tail,image,prefix.len() as int);
    }

}

proof_trait! {
    trait Source: index::TableIo {
        spec {
            spec fn thin_magic() -> Seq<u8>;
            spec fn candidates(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>) -> spec_fn(u64) -> Option<Seq<u8>>;
            spec fn key_room(&self, set:&HashSet<[u8;16]>) -> nat;
            spec fn header_room(&self, vec:&Vec<Indexed>) -> nat;
            spec fn object_accepts(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>) -> bool;
        }
        type Object<'a>: Members;
        fn parse<'a>(&self, size:u64, headers:&'a [Indexed], table:&'a Table) -> (r:Option<Self::Object<'a>>) {
            requires self.image().len() == size, 8 <= size, self.image().take(8) == Self::thin_magic(),
                index::ordered(headers@), index::headers_located(self.image(),headers@),
                index::located(self.image(),table.start as int,table.bytes@),
            ensures r.is_some() == Self::object_accepts(self.image(),size,headers@,table.start,table.bytes@),
                r matches Some(obj) ==> obj.candidates() == Self::candidates(self.image(),size,headers@,table.start,table.bytes@),
        }
        fn reserve_key(&self, seen:&mut HashSet<[u8;16]>) -> (r:Result<(),Self::Error>) {
            ensures final(seen)@ == old(seen)@, hash::hash_set_wf(old(seen)) ==> hash::hash_set_wf(final(seen)),
                r is Ok ==> self.key_room(final(seen)) >= 1,
                self.resources_available() ==> r is Ok,
        }
        fn read_header(&mut self, offset:u64) -> (r:Result<Raw,Self::Error>) {
            requires old(self).ready(), offset as int + header::LENGTH <= old(self).image().len(),
            ensures final(self).ready(), final(self).header_reads() == old(self).header_reads().push(offset),
                final(self).read_errors() == match r { Ok(_) => old(self).read_errors(), Err(e) => old(self).read_errors().push(e) },
                final(self).image() == old(self).image(),
                old(self).resources_available() ==> final(self).resources_available(),
                old(self).resources_available() && offset as int + header::LENGTH <= old(self).image().len() ==> r is Ok,
                r matches Ok(raw) ==> index::located(old(self).image(),offset as int,raw@),
        }
        fn reserve(&self, headers:&mut Vec<Indexed>) -> (r:Result<(),Self::Error>) {
            ensures final(headers)@ == old(headers)@, r is Ok ==> self.header_room(final(headers)) >= 1,
                self.resources_available() ==> r is Ok,
        }
        fn malformed(&self) -> (e:Self::Error) {}
    }
}

verus! {
    // The caller can reuse an Archive. Order concerns reads made during this visit.
    pub(super) open spec fn forward_reads(prior: Seq<u64>, reads: Seq<u64>, first: u64, size: u64) -> bool {
        &&& prior.is_prefix_of(reads)
        &&& forall|i:int| prior.len() <= i < reads.len() ==> first <= #[trigger] reads[i] && reads[i] as int + header::LENGTH <= size
        &&& forall|i:int,j:int| prior.len() <= i < j < reads.len() ==> #[trigger] reads[i] < #[trigger] reads[j]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= size, size == old(io).image().len(), old(io).ready(), hash::obeys_key_model::<[u8;16]>(),
    ensures final(io).ready(), forward_reads(old(io).header_reads(),final(io).header_reads(),first,size),
        index::propagated(old(io).read_errors(),final(io).read_errors(),r),
        final(io).image() == old(io).image(),
        old(io).resources_available() ==> final(io).resources_available(),
        old(io).resources_available() && wire(modeled(old(io).image(),first,size),
            old(io).image(),first,size) ==> r is Ok,
        r matches Ok((headers,range)) ==> scanned(old(io).image(),first,size,headers@,range),
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(25))]
pub(super) fn collect<S: Source>(
    io: &mut S,
    first: u64,
    size: u64,
) -> Result<(Vec<Indexed>, Option<TableRange>), S::Error> {
    let mut seen = HashSet::<[u8; 16]>::new();
    let mut headers: Vec<Indexed> = Vec::new();
    let mut range = None;
    let mut offset = first;
    proof_decl! { let ghost mut log = Seq::<layout::Member>::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first <= offset <= size, io.ready(), size == old(io).image().len(), io.image() == old(io).image(),
            old(io).resources_available() ==> io.resources_available(),
            layout::members(io.image(),first,size,true) == layout::prepend(log,layout::members(io.image(),offset,size,true)),
            forward_reads(old(io).header_reads(),io.header_reads(),first,size), io.read_errors() == old(io).read_errors(),
            forall|j:int| old(io).header_reads().len() <= j < io.header_reads().len() ==> #[trigger] io.header_reads()[j] < offset,
            project(log,io.image()).valid,
            hash::hash_set_wf(&seen), hash::obeys_key_model::<[u8;16]>(),
            forall|key:[u8;16]| #[trigger] seen@.contains(key) == (ordinary(key@) && earlier(log,io.image(),log.len() as int,key@)),
            project(log,io.image()).entries == headers@, project(log,io.image()).table == range,
            (headers.len() < PROBE_HEADERS || log.len() < PROBE_HEADERS) ==> headers.len() == log.len(),
            index::ordered(headers@),
            headers.len() > 0 ==> headers@.last().offset < offset,
            index::headers_located(io.image(),headers@),
        decreases size-offset,
    ))]
    while offset < size {
        proof! {
            reveal(wire);
            if size - offset >= header::LENGTH {
                assert(forward_reads(old(io).header_reads(),io.header_reads().push(offset),first,size));
            }
        }
        let (raw, member, next) = layout::read_member!(io.read_header, offset, size, true)?;
        proof! {
            read_at(io.image(),offset,raw);
            append_member(log,member,io.image());
            let prefix = log.push(member);
            assert(prefix.drop_last() =~= log);
            if let Some(tail) = layout::members(io.image(),next,size,true) {
                assert(log + (seq![member] + tail) =~= prefix + tail);
                if wire(modeled(io.image(),first,size),io.image(),first,size) {
                    valid_prefix(prefix,tail,io.image());
                }
            }
        }
        let field = header::name(&raw);
        let visit = match classify(field) {
            Kind::Symbol => false,
            Kind::Names => {
                if range.is_some() {
                    return Err(io.malformed());
                }
                range = Some(TableRange {
                    start: offset + header::LENGTH as u64,
                    size: member.declared,
                });
                false
            }
            Kind::Invalid => return Err(io.malformed()),
            Kind::Reference if range.is_none() => return Err(io.malformed()),
            Kind::Reference | Kind::Ordinary => {
                let mut key = [0; 16];
                key.copy_from_slice(field);
                io.reserve_key(&mut seen)?;
                proof! { assert(io.key_room(&seen) >= 1); }
                proof_decl! { let ghost prior = seen; }
                let fresh = seen.insert(key);
                proof! { witness::inserted(&prior,&seen,key,fresh); }
                fresh
            }
        };
        if headers.len() < PROBE_HEADERS || visit {
            io.reserve(&mut headers)?;
            proof! { assert(io.header_room(&headers) >= 1); }
            proof_decl! { let ghost before = headers@; }
            headers.push(Indexed { offset, raw, visit });
            proof! { index::retain(io.image(),before,headers@.last()); }
        }
        proof! { log = log.push(member); }
        offset = next;
    }
    proof! {
        reveal(scanned);
        reveal(wire);
        assert(log + Seq::<layout::Member>::empty() =~= log);
        assert(modeled(io.image(),first,size) == log);

    }
    Ok((headers, range))
}

// ArchiveFile::member uses the active name table. Hand only external names
// to the path validator, even if a table entry spells a stored member.
macro_rules! external_name {
    ($archive:expr, $offset:expr) => {{
        let member = $archive.member(ArchiveOffset($offset)).ok()?;
        if member.is_thin() {
            Some(member.name())
        } else {
            None
        }
    }};
}
pub(super) use external_name;

proof_trait! {
    trait Members {
        spec { spec fn candidates(&self) -> spec_fn(u64) -> Option<Seq<u8>>; }
        fn candidate(&self, offset:u64) -> (r:Option<&[u8]>) {
            ensures (self.candidates())(offset) == match r {Some(name) => Some(name@), None => None},
        }
    }
}

// Consume the reborrow so the one call accounts for the caller's state change.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires visitor.requires((path,)),
    ensures visitor.ensures((path,),()),
))]
fn visit_path<F: FnOnce(&[u8])>(visitor: F, path: &[u8]) {
    visitor(path);
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn path_call<V:FnMut(&[u8])>(before:V, after:V, path:Seq<u8>) -> bool {
        exists|cb:&mut V, arg:&[u8]| #[trigger] cb.ensures((arg,),()) &&
            *cb == before && *final(cb) == after && arg@ == path
    }

    #[verifier::prophetic]
    pub(super) open spec fn path_calls<V:FnMut(&[u8])>(initial:V, paths:Seq<Seq<u8>>, last:V) -> bool
        decreases paths.len(),
    {
        if paths.len() == 0 { initial == last } else {
            exists|prior:V| #[trigger] path_call(prior,last,paths.last()) &&
                path_calls(initial,paths.drop_last(),prior)
        }
    }

    pub(super) open spec fn resolution(entry:Indexed, table:Seq<u8>, candidates:spec_fn(u64)->Option<Seq<u8>>) -> Option<Seq<u8>> {
        let field = entry.raw@.take(16);
        if let Some(at) = index::nested_offset(field) {index::table_entry(table,at)}
        else {match candidates(entry.offset) {
            Some(name) if index::named(field,table,name) => Some(name),
            _ => None,
        }}
    }

    pub(super) open spec fn grounded(entry:Indexed, table:&Table, name:Seq<u8>) -> bool {
        match index::nested_offset(entry.raw@.take(16)) {
            None => index::accepted(entry,table,name),
            Some(at) => name.len() > 0 && !name.contains(0) &&
                forall|image:Seq<u8>| #[trigger] index::located(image,table.start as int,table.bytes@) ==>
                    index::located(image,table.start + at,name),
        }
    }

    pub(super) open spec fn paths_valid(entries:Seq<Indexed>, table:Seq<u8>,
        candidates:spec_fn(u64)->Option<Seq<u8>>) -> bool {
        forall|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).visit ==> resolution(entries[i],table,candidates) is Some
    }

    // Preserve the selected order. Delivery reaches the first selected
    // entry without a name, or exhausts the retained headers.
    pub(super) open spec fn selected_name(table:Seq<u8>, candidates:spec_fn(u64)->Option<Seq<u8>>)
        -> spec_fn(Indexed) -> Option<Seq<u8>> {
        |entry:Indexed| if entry.visit { resolution(entry,table,candidates) } else { None }
    }

    pub(super) open spec fn delivered(entries:Seq<Indexed>, n:int, table:&Table,
        candidates:spec_fn(u64)->Option<Seq<u8>>, paths:Seq<Seq<u8>>) -> bool {
        &&& paths == entries.take(n).filter_map(selected_name(table.bytes@,candidates))
        &&& forall|i:int| 0 <= i < n && (#[trigger] entries[i]).visit ==>
            (resolution(entries[i],table.bytes@,candidates) matches Some(name) && grounded(entries[i],table,name))
    }

    pub(super) open spec fn delivery(entries:Seq<Indexed>, table:&Table,
        candidates:spec_fn(u64)->Option<Seq<u8>>, paths:Seq<Seq<u8>>, ok:bool) -> bool {
        if ok { delivered(entries,entries.len() as int,table,candidates,paths) }
        else {
            exists|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).visit
                && (resolution(entries[i],table.bytes@,candidates) is None)
                && delivered(entries,i,table,candidates,paths)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures resolution(*entry,table.bytes@,obj.candidates()) == match r {Some(name)=>Some(name@),None=>None},
        r matches Some(name) ==> grounded(*entry,table,name@),
))]
fn resolve<'a, O: Members>(obj: &O, entry: &'a Indexed, table: &'a Table) -> Option<&'a [u8]> {
    if let Some(at) = index::nested(header::name(&entry.raw)) {
        index::table_path(table, at)
    } else {
        index::path(entry, table, obj.candidate(entry.offset)?)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|cb:&mut V,arg:&[u8]| #[trigger] cb.requires((arg,)),
    ensures exists|paths:Seq<Seq<u8>>| #[trigger] path_calls(*old(visitor),paths,*final(visitor)) &&
            delivery(headers@,table,obj.candidates(),paths,r),
        r == paths_valid(headers@,table.bytes@,obj.candidates()),
))]
fn dispatch<O: Members, V: FnMut(&[u8])>(
    obj: &O,
    headers: &[Indexed],
    table: &Table,
    visitor: &mut V,
) -> bool {
    let mut i = 0;
    proof_decl! { let ghost mut paths = Seq::<Seq<u8>>::empty(); }
    proof! {
        reveal(Seq::filter_map);
        assert(paths =~= headers@.take(0).filter_map(selected_name(table.bytes@,obj.candidates())));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= headers.len(), delivered(headers@,i as int,table,obj.candidates(),paths),
            path_calls(*old(visitor),paths,*visitor),
            forall|cb:&mut V,arg:&[u8]| #[trigger] cb.requires((arg,)),
        decreases headers.len()-i,
    ))]
    while i < headers.len() {
        let header = &headers[i];
        proof! { headers@.lemma_filter_map_take_succ(selected_name(table.bytes@,obj.candidates()),i as int); }
        if header.visit {
            let Some(name) = resolve(obj, header, table) else {
                return false;
            };
            proof_decl! { let ghost previous = *visitor; }
            let active = &mut *visitor;
            visit_path(active, name);
            proof! {
                assert(path_call(previous,*visitor,name@));
                assert(paths.push(name@) =~= paths + seq![name@]);
                assert(paths.push(name@).drop_last() =~= paths);
                assert(paths.push(name@).last() == name@);
                assert(path_calls(*old(visitor),paths,previous));
                reveal_with_fuel(path_calls,2);
                assert(path_calls(*old(visitor),paths.push(name@),*visitor));
                paths = paths.push(name@);
            }
        }
        proof! {
            assert forall|j:int| 0 <= j < i+1 && (#[trigger] headers@[j]).visit implies
                (resolution(headers@[j],table.bytes@,obj.candidates()) matches Some(name) && grounded(headers@[j],table,name)) by {}
        }
        i += 1;
    }
    true
}

verus! {
    // An empty selection needs only a valid physical scan. Otherwise the
    // pinned object parser must open the snapshot and propose valid names.
    pub(super) open spec fn supported<S:Source>(image:Seq<u8>, first:u64, size:u64) -> bool {
        let log = modeled(image,first,size);
        let plan = project(log,image);
        let (start, len) = match plan.table { Some(r) => (r.start, r.size), None => (0u64,0u64) };
        let bytes = image.subrange(start as int,start as int + len);
        &&& wire(log,image,first,size)
        &&& (exists|i:int| 0 <= i < plan.entries.len() && (#[trigger] plan.entries[i]).visit) ==> {
            &&& len <= usize::MAX && start as int + len <= image.len()
            &&& S::object_accepts(image,size,plan.entries,start,bytes)
            &&& paths_valid(plan.entries,bytes,S::candidates(image,size,plan.entries,start,bytes))
        }
    }
    pub(super) open spec fn visited<S:Source>(image:Seq<u8>,
        first:u64, size:u64, entries:Seq<Indexed>, range:Option<TableRange>, paths:Seq<Seq<u8>>, ok:bool) -> bool {
        &&& scanned(image,first,size,entries,range)
        &&& if exists|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).visit {
            exists|table:Table| #[trigger] index::from_range(image,range,&table)
                && delivery(entries,&table,S::candidates(image,size,entries,table.start,table.bytes@),paths,ok)
        } else { ok && paths.len() == 0 }
    }
    pub(super) open spec fn finished<S:Source>(image:Seq<u8>,first:u64,size:u64,
        paths:Seq<Seq<u8>>,ok:bool,resources_available:bool) -> bool {
        let plan = project(modeled(image,first,size),image);
        &&& ok ==> supported::<S>(image,first,size)
        &&& resources_available && supported::<S>(image,first,size) ==> ok
        &&& (!ok && paths.len() == 0) || visited::<S>(image,first,size,plan.entries,plan.table,paths,ok)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= size, hash::obeys_key_model::<[u8;16]>(), forall|cb:&mut V,arg:&[u8]| #[trigger] cb.requires((arg,)),
        thin ==> old(io).ready() && first == 8 && old(io).image().len() == size && old(io).image().take(8) == S::thin_magic(),
    ensures old(io).ready() ==> final(io).ready(),
        !thin ==> *final(io) == *old(io) && *final(visitor) == *old(visitor),
        forward_reads(old(io).header_reads(),final(io).header_reads(),first,size),
        index::propagated(old(io).read_errors(),final(io).read_errors(),r),
        exists|paths:Seq<Seq<u8>>| #[trigger] path_calls(*old(visitor),paths,*final(visitor)) &&
            if thin { finished::<S>(old(io).image(),first,size,paths,r is Ok,old(io).resources_available()) }
            else { r is Ok && paths.len() == 0 && final(io).header_reads() == old(io).header_reads() },
))]
pub(super) fn visit<S: Source, V: FnMut(&[u8])>(
    io: &mut S,
    first: u64,
    size: u64,
    thin: bool,
    visitor: &mut V,
) -> Result<(), S::Error> {
    proof! { assert(path_calls(*old(visitor),Seq::empty(),*visitor)); }
    if !thin {
        return Ok(());
    }
    let (headers, range) = collect(io, first, size)?;
    proof! { reveal(scanned); }
    if !headers.iter().any({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == h.visit,))]
        |h: &Indexed| h.visit
    }) {
        proof! { assert(visited::<S>(io.image(),first,size,headers@,range,Seq::empty(),true)); }
        return Ok(());
    }
    proof_decl! { let ghost image = io.image(); }
    let table = index::load_table(io, range)?;
    let Some(archive) = io.parse(size, &headers, &table) else {
        return Err(io.malformed());
    };
    let ok = dispatch(&archive, &headers, &table, visitor);
    proof! {
        let paths = choose|paths:Seq<Seq<u8>>| #[trigger] path_calls(*old(visitor),paths,*visitor) &&
            delivery(headers@,&table,archive.candidates(),paths,ok);
        assert(visited::<S>(image,first,size,headers@,range,paths,ok));
    }
    if ok { Ok(()) } else { Err(io.malformed()) }
}

#[cfg(verus_keep_ghost)]
#[path = "../../proof/thin_archive.rs"]
mod witness;
#[cfg(verus_keep_ghost)]
#[cfg(pinned_archive)]
pub(crate) use witness::admission as pinned_object;
#[cfg(verus_keep_ghost)]
use witness::{append_member, same_prefix};
