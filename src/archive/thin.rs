//! Selection of GNU thin archive members and ordered delivery of validated paths.

use super::header::{self, Raw};
#[cfg(verus_keep_ghost)]
use super::index::Request;
use super::index::{self, Indexed, Name, Table, TableRange};
use super::layout;
use std::collections::HashSet;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    pub(super) open spec fn admitted(k:Kind, has_table:bool) -> bool {
        &&& !(k is Invalid)
        &&& (k is Names ==> !has_table)
        &&& (k is Reference ==> has_table)
    }

    pub(super) open spec fn valid_at(log:Seq<layout::Member>, image:Seq<u8>, i:int) -> bool {
        let m = log[i];
        let k = kind(field_at(log,image,i));
        &&& header::describes(raw_at(image,m.offset)@,m.declared,m.table)
        &&& admitted(k,preceding_table(log,image,i))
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
        &&& range matches Some(region) ==> first <= region.start && region.start as int + region.size <= size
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

verus! {
    // A retained header or key always consumes another full physical
    // header after the archive magic. Payload bytes only reduce this bound.
    pub(super) open spec fn room_for_next(bytes:nat, held:nat) -> bool {
        8 + (held + 1) * header::LENGTH <= bytes
    }
}

proof_trait! {
    trait Source: index::TableIo {
        spec {
            spec fn thin_magic() -> Seq<u8>;
            spec fn malformed_error() -> Self::Error;
            spec fn candidates(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>) -> spec_fn(u64) -> Option<Seq<u8>>;
            spec fn header_room(&self, vec:&Vec<Indexed>) -> nat;
            spec fn keys_ready(&self, seen:&HashSet<[u8;16]>) -> bool;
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
        fn new_seen(&self) -> (r:HashSet<[u8;16]>) {
            ensures self.keys_ready(&r), r@ == Set::<[u8;16]>::empty(),
        }
        fn remember(&mut self, seen:&mut HashSet<[u8;16]>, key:[u8;16]) -> (r:Result<bool,Self::Error>) {
            requires old(self).ready(), old(self).keys_ready(old(seen)), room_for_next(old(self).image().len(),old(seen)@.len()),
            ensures index::reservation(old(self),final(self),Request::Key,r),
                final(self).keys_ready(final(seen)), old(self).resources_available() ==> r is Ok,
                match r {
                    Ok(fresh) => final(seen)@ == old(seen)@.insert(key) && fresh == !old(seen)@.contains(key)
                        && forall|k:[u8;16]| k@ == key@ ==> #[trigger] final(seen)@.contains(k),
                    Err(_) => *final(seen) == *old(seen),
                },
        }
        fn read_header(&mut self, offset:u64) -> (r:Result<Raw,Self::Error>) {
            requires old(self).ready(), 8 <= offset, offset as int + header::LENGTH <= old(self).image().len(),
            ensures final(self).history() == old(self).history().push(index::Read::Header(offset,index::report(r))),
                index::retained(old(self),final(self)),
                index::measured(old(self).faults(),final(self).faults(),r),
                forall|seen:&HashSet<[u8;16]>| #[trigger] final(self).keys_ready(seen) == old(self).keys_ready(seen),
                old(self).resources_available() ==> final(self).resources_available(),
                old(self).resources_available() && offset as int + header::LENGTH <= old(self).image().len() ==> r is Ok,
                r matches Ok(raw) ==> index::located(old(self).image(),offset as int,raw@),
        }
        fn reserve(&mut self, headers:&mut Vec<Indexed>) -> (r:Result<(),Self::Error>) {
            requires old(self).ready(), room_for_next(old(self).image().len(),old(headers)@.len()),
            ensures index::reservation(old(self),final(self),Request::Header,r),
                final(headers)@ == old(headers)@, r is Ok ==> final(self).header_room(final(headers)) >= 1,
                old(self).resources_available() ==> r is Ok,
        }
        fn malformed(&self) -> (e:Self::Error) {
            ensures e == Self::malformed_error(),
        }
    }
}

verus! {
    type Position = (u64,bool);

    pub(super) open spec fn next_header<E>(image:Seq<u8>, size:u64, seen:bool, reply:index::Read<E>) -> Option<Position> {
        match reply {
            index::Read::Header(at,Ok(())) => match layout::decoded_at(
                image.subrange(at as int,at+header::LENGTH),at,size,true) {
                Some((_,next)) => {
                    let k = kind(image.subrange(at as int,at+header::LENGTH).take(16));
                    if admitted(k,seen) { Some((next,seen || k is Names)) } else { None }
                },
                None => None,
            },
            _ => None,
        }
    }

    // Fold the chronological observer over the original image. The outer
    // option recognizes a legal request history. The inner option stops it.
    pub(super) open spec fn transition<E>(image:Seq<u8>,size:u64) -> spec_fn(Option<Option<Position>>,index::Read<E>) -> Option<Option<Position>> {
        |previous:Option<Option<Position>>, event:index::Read<E>| {
            match (previous,event) {
                (Some(Some((at,seen))),index::Read::Header(request,_))
                    if request == at && layout::wants_header(at,size) => Some(next_header(image,size,seen,event)),
                _ => None,
            }
        }
    }
    #[verifier::opaque]
    pub(super) open spec fn read_cursor<E>(image:Seq<u8>,first:u64,size:u64,
        prior:Seq<index::Read<E>>, trace:Seq<index::Read<E>>) -> Option<Option<Position>> {
        if prior.is_prefix_of(trace) {
            trace.skip(prior.len() as int).fold_left(Some(Some((first,false))),transition::<E>(image,size))
        } else { None }
    }

    proof fn next_read<E>(image:Seq<u8>, first:u64, size:u64, prior:Seq<index::Read<E>>, trace:Seq<index::Read<E>>,
        at:u64, seen:bool, reply:Result<(),E>)
        requires read_cursor(image,first,size,prior,trace) == Some(Some((at,seen))), layout::wants_header(at,size),
        ensures read_cursor(image,first,size,prior,trace.push(index::Read::Header(at,reply)))
            == Some(next_header(image,size,seen,index::Read::Header(at,reply))),
    {
        reveal(read_cursor);
        let event = index::Read::Header(at,reply);
        let after = trace.push(event);
        let older = trace.skip(prior.len() as int);
        let newer = after.skip(prior.len() as int);
        let start = Some(Some((first,false)));
        let step = transition::<E>(image,size);
        assert(after.take(prior.len() as int) =~= prior);
        assert(newer =~= older + seq![event]);
        newer.lemma_fold_left_split(start,step,older.len() as int);
        assert(newer.take(older.len() as int) =~= older);
        assert(newer.skip(older.len() as int) =~= seq![event]);
    }

    pub(super) open spec fn required_table(image:Seq<u8>,first:u64,size:u64) -> Option<TableRange> {
        let plan = project(modeled(image,first,size),image);
        if plan.table matches Some(region) && region.size > 0 &&
            (exists|i:int| 0 <= i < plan.entries.len() && (#[trigger] plan.entries[i]).visit)
        { plan.table } else { None }
    }

    #[verifier::opaque]
    pub(super) open spec fn scan_reads<E>(image:Seq<u8>,first:u64,size:u64,
        prior:Seq<index::Read<E>>,trace:Seq<index::Read<E>>) -> bool {
        ||| match read_cursor(image,first,size,prior,trace) {
            Some(Some((at,_))) => !layout::wants_header(at,size),
            Some(None) => true,
            None => false,
        }
        ||| trace.len() > prior.len() && (trace.last() matches index::Read::Unissued(kind,_) && (kind is Key || kind is Header))
            && (read_cursor(image,first,size,prior,trace.drop_last()) matches Some(Some((next,_))) && first < next)
    }

    #[verifier::opaque]
    pub(super) open spec fn visit_reads<E>(image:Seq<u8>,first:u64,size:u64,
        prior:Seq<index::Read<E>>,trace:Seq<index::Read<E>>) -> bool {
        ||| scan_reads(image,first,size,prior,trace)
        ||| {
            let headers = trace.drop_last();
            let plan = project(modeled(image,first,size),image);
            &&& prior.len() < trace.len()
            &&& read_cursor(image,first,size,prior,headers) == Some(Some((size,true)))
            &&& wire(modeled(image,first,size),image,first,size)
            &&& plan.table matches Some(region)
            &&& (exists|i:int| 0 <= i < plan.entries.len() && (#[trigger] plan.entries[i]).visit)
            &&& match trace.last() {
                index::Read::Table(at,len,_) => at == region.start && len == region.size && len > 0,
                index::Read::Unissued(Request::Table,_) => true,
                index::Read::Unissued(Request::Bounds(at,len),_) => at == region.start && len == region.size,
                _ => false,
            }
        }
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 8 <= first <= size, size == old(io).image().len(), old(io).ready(),
    ensures index::retained(old(io),final(io)),
        scan_reads(old(io).image(),first,size,old(io).history(),final(io).history()),
        r matches Ok((_,range)) ==> read_cursor(old(io).image(),first,size,old(io).history(),final(io).history()) == Some(Some((size,range is Some))),
        index::propagated(old(io).faults(),final(io).faults(),r),
        old(io).resources_available() ==> final(io).resources_available(),
        old(io).resources_available() ==> old(io).faults() == final(io).faults(),
        old(io).faults() == final(io).faults() && r is Err ==> r == Err(S::malformed_error()),
        old(io).faults() == final(io).faults() && wire(modeled(old(io).image(),first,size),
            old(io).image(),first,size) ==> r is Ok,
        r matches Ok((headers,range)) ==> scanned(old(io).image(),first,size,headers@,range),
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(25))]
pub(super) fn collect<S: Source>(
    io: &mut S,
    first: u64,
    size: u64,
) -> Result<(Vec<Indexed>, Option<TableRange>), S::Error> {
    let mut seen = io.new_seen();
    let mut headers: Vec<Indexed> = Vec::new();
    let mut range: Option<TableRange> = None;
    let mut offset = first;
    proof_decl! { let ghost mut log = Seq::<layout::Member>::empty(); }
    proof! {
        reveal(read_cursor);
        assert(io.history().skip(io.history().len() as int) =~= Seq::empty());
        assert(read_cursor(io.image(),first,size,io.history(),io.history()) == Some(Some((first,false))));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 8 <= first <= offset <= size, index::retained(old(io),io),
            range matches Some(region) ==> first <= region.start && region.start as int + region.size <= offset,
            size == old(io).image().len(),
            old(io).resources_available() ==> io.resources_available(),
            layout::members(io.image(),first,size,true) == layout::prepend(log,layout::members(io.image(),offset,size,true)),
            read_cursor(io.image(),first,size,old(io).history(),io.history()) == Some(Some((offset,range is Some))),
            io.faults() == old(io).faults(),
            project(log,io.image()).valid,
            io.keys_ready(&seen),
            first as int + seen@.len() * header::LENGTH <= offset,
            first as int + headers@.len() * header::LENGTH <= offset,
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
            reveal(scan_reads);
            reveal(wire);
            if size - offset >= header::LENGTH {
                assert forall|reply:Result<(),S::Error>| read_cursor(io.image(),first,size,old(io).history(),
                    #[trigger] io.history().push(index::Read::Header(offset,reply))) ==
                        Some(next_header(io.image(),size,range is Some,index::Read::Header(offset,reply))) by {
                    next_read(io.image(),first,size,old(io).history(),io.history(),offset,range is Some,reply);
                }
            }
        }
        proof_decl! { let ghost before_read = io.history(); }
        let (raw, member, next) = layout::read_member!(io.read_header, offset, size, true)?;
        proof! {
            assert(old(io).history().len() <= before_read.len());
            assert(io.history() == before_read.push(index::Read::Header(offset,Ok(()))));
            assert(io.history().last() == index::Read::Header(offset,Ok(())));
            assert(layout::decoded_at(raw@,offset,size,true) == Some((member,next)));
            let k = kind(raw@.take(16));
            assert(next_header(io.image(),size,range is Some,io.history().last()) ==
                if admitted(k,range is Some) {Some((next,range is Some || k is Names))} else {None});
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
        proof! {
            if admitted(kind(raw@.take(16)),range is Some) {
                assert forall|kind:Request,e:S::Error| (kind is Key || kind is Header) implies scan_reads(io.image(),first,size,old(io).history(),
                    #[trigger] io.history().push(index::Read::Unissued(kind,e))) by {
                    assert(io.history().push(index::Read::Unissued(kind,e)).drop_last() =~= io.history());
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
                proof! {
                    assert(header::name_field(raw@) == header::NAMES@);
                    assert(member.table);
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
                io.remember(&mut seen, key)?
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
        reveal(scan_reads);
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
fn visit_path<F: FnOnce(Name<'_>)>(visitor: F, path: Name<'_>) {
    visitor(path);
}

verus! {
    pub(super) type Loan = (Seq<u8>,index::Origin);

    #[verifier::prophetic]
    pub(super) open spec fn accepts_paths<V:FnMut(Name<'_>)>() -> bool {
        forall|cb:&mut V,arg:Name<'_>| arg@.len() > 0 && !arg@.contains(0) ==> #[trigger] cb.requires((arg,))
    }

    #[verifier::prophetic]
    pub(super) open spec fn path_call<V:FnMut(Name<'_>)>(before:V, after:V, path:Loan) -> bool {
        exists|cb:&mut V, arg:Name<'_>| #[trigger] cb.ensures((arg,),()) &&
            *cb == before && *final(cb) == after && arg@ == path.0 && index::borrowed(arg,path.1)
    }

    #[verifier::prophetic]
    pub(super) open spec fn path_calls<V:FnMut(Name<'_>)>(initial:V, paths:Seq<Loan>, last:V) -> bool
        decreases paths.len(),
    {
        if paths.len() == 0 { initial == last } else {
            exists|prior:V| #[trigger] path_call::<V>(prior,last,paths.last()) &&
                path_calls::<V>(initial,paths.drop_last(),prior)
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
    pub(super) open spec fn selected_name<P:index::NameStorage>(headers:&index::Headers,table:&Table, candidates:spec_fn(u64)->Option<Seq<u8>>)
        -> spec_fn(Indexed) -> Option<Loan> {
        |entry:Indexed| if entry.visit {
            match resolution(entry,table.bytes@,candidates) {
                Some(name) => Some((name,index::origin::<P>(headers,&entry,table))),
                None => None,
            }
        } else { None }
    }

    pub(super) open spec fn delivered<P:index::NameStorage>(headers:&index::Headers, n:int, table:&Table,
        candidates:spec_fn(u64)->Option<Seq<u8>>, paths:Seq<Loan>) -> bool {
        let entries = headers@;
        &&& paths == entries.take(n).filter_map(selected_name::<P>(headers,table,candidates))
        &&& forall|i:int| 0 <= i < n && (#[trigger] entries[i]).visit ==>
            (resolution(entries[i],table.bytes@,candidates) matches Some(name) && grounded(entries[i],table,name))
    }

    pub(super) open spec fn delivery<P:index::NameStorage>(headers:&index::Headers, table:&Table,
        candidates:spec_fn(u64)->Option<Seq<u8>>, paths:Seq<Loan>, ok:bool) -> bool {
        let entries = headers@;
        if ok { delivered::<P>(headers,entries.len() as int,table,candidates,paths) }
        else {
            exists|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).visit
                && (resolution(entries[i],table.bytes@,candidates) is None)
                && delivered::<P>(headers,i,table,candidates,paths)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires accepts_paths::<V>(), index::ordered(headers@),
    ensures exists|paths:Seq<Loan>| #[trigger] path_calls::<V>(*old(visitor),paths,*final(visitor)) &&
            delivery::<S::Placement>(headers,table,obj.candidates(),paths,r),
        r == paths_valid(headers@,table.bytes@,obj.candidates()),
))]
fn dispatch<O: Members, V: FnMut(Name<'_>), #[cfg(verus_keep_ghost)] S: index::TableIo>(
    obj: &O,
    headers: &index::Headers,
    table: &Table,
    visitor: &mut V,
    #[cfg(verus_keep_ghost)] source: Ghost<&S>,
) -> bool {
    let mut i = 0;
    proof_decl! { let ghost mut paths = Seq::<Loan>::empty(); }
    proof! {
        reveal(Seq::filter_map);
        assert(paths =~= headers@.take(0).filter_map(selected_name::<S::Placement>(headers,table,obj.candidates())));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= headers.len(), index::ordered(headers@), delivered::<S::Placement>(headers,i as int,table,obj.candidates(),paths),
            path_calls::<V>(*old(visitor),paths,*visitor),
            accepts_paths::<V>(),
        decreases headers.len()-i,
    ))]
    while i < headers.len() {
        let header = &headers[i];
        proof! { headers@.lemma_filter_map_take_succ(selected_name::<S::Placement>(headers,table,obj.candidates()),i as int); }
        if header.visit {
            let resolved = if let Some(at) = index::nested(header::name(&header.raw)) {
                index::table_path(
                    table,
                    at,
                    #[cfg(verus_keep_ghost)]
                    source,
                )
            } else {
                let Some(candidate) = obj.candidate(header.offset) else {
                    return false;
                };
                index::path(
                    headers,
                    i,
                    table,
                    candidate,
                    #[cfg(verus_keep_ghost)]
                    source,
                )
            };
            let Some(name) = resolved else { return false };
            proof_decl! { let ghost previous = *visitor; }
            let active = &mut *visitor;
            visit_path(active, name);
            proof! {
                let loan = (name@,index::origin::<S::Placement>(headers,header,table));
                assert(path_call::<V>(previous,*visitor,loan));
                assert(paths.push(loan) =~= paths + seq![loan]);
                assert(paths.push(loan).drop_last() =~= paths);
                assert(paths.push(loan).last() == loan);
                assert(path_calls::<V>(*old(visitor),paths,previous));
                reveal_with_fuel(path_calls,2);
                assert(path_calls::<V>(*old(visitor),paths.push(loan),*visitor));
                paths = paths.push(loan);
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
    // None rejects before delivery. Some(false) stops at the first unusable name.
    pub(super) open spec fn dispatch_result<S:Source>(image:Seq<u8>, first:u64, size:u64) -> Option<bool> {
        let log = modeled(image,first,size);
        let plan = project(log,image);
        let (start, len) = match plan.table { Some(r) => (r.start, r.size), None => (0u64,0u64) };
        let bytes = image.subrange(start as int,start as int + len);
        if !wire(log,image,first,size) { None }
        else if !(exists|i:int| 0 <= i < plan.entries.len() && (#[trigger] plan.entries[i]).visit) { Some(true) }
        else if len <= usize::MAX && start as int + len <= image.len()
            && S::object_accepts(image,size,plan.entries,start,bytes) {
            Some(paths_valid(plan.entries,bytes,S::candidates(image,size,plan.entries,start,bytes)))
        } else { None }
    }
    pub(super) open spec fn visited<S:Source>(reads:Seq<index::Read<S::Error>>,image:Seq<u8>,
        first:u64, size:u64, entries:Seq<Indexed>, range:Option<TableRange>, paths:Seq<Loan>, ok:bool) -> bool {
        &&& scanned(image,first,size,entries,range)
        &&& if exists|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).visit {
            exists|held:index::Headers,table:Table| held@ == entries && index::from_range(image,range,&table)
                && index::received(reads,&table)
                && #[trigger] delivery::<S::Placement>(&held,&table,S::candidates(image,size,entries,table.start,table.bytes@),paths,ok)
        } else { ok && paths.len() == 0 }
    }
    // Complete dispatch depends on the outcomes actually observed in this
    // visit, even if the reader or allocator could have failed elsewhere.
    pub(super) open spec fn finished<S:Source>(reads:Seq<index::Read<S::Error>>,image:Seq<u8>,first:u64,size:u64,
        paths:Seq<Loan>,ok:bool,inputs_ok:bool) -> bool {
        let plan = project(modeled(image,first,size),image);
        let expected = dispatch_result::<S>(image,first,size);
        if inputs_ok && expected is Some {
            expected == Some(ok) && visited::<S>(reads,image,first,size,plan.entries,plan.table,paths,ok)
        } else { !ok && paths.len() == 0 }
    }

    #[verifier::prophetic]
    pub(super) open spec fn outcome<S:Source,V:FnMut(Name<'_>)>(
        before:&S, after:&S, first:u64, size:u64, thin:bool,
        initial:V, last:V, reply:Result<(),S::Error>,
    ) -> bool {
        let image = before.image();
        let complete = before.faults() == after.faults();
        if !thin { after == before && last == initial && reply is Ok }
        else {
            &&& index::retained(before,after)
            &&& visit_reads(image,first,size,before.history(),after.history())
            &&& before.resources_available() && size <= usize::MAX ==> complete
            &&& complete && reply is Err ==> reply == Err(S::malformed_error())
            &&& complete && wire(modeled(image,first,size),image,first,size)
                ==> (required_table(image,first,size) matches Some(region) ==>
                    (after.history().last() matches index::Read::Table(at,n,Ok(bytes)) &&
                        at == region.start && n == region.size && bytes.len() == n && index::located(image,at as int,bytes@)))
            &&& index::propagated(before.faults(),after.faults(),reply)
            &&& exists|paths:Seq<Loan>| #[trigger] path_calls::<V>(initial,paths,last) &&
                finished::<S>(after.history(),image,first,size,paths,reply is Ok,complete)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= size, thin ==> accepts_paths::<V>(),
        thin ==> old(io).ready() && first == 8 && old(io).image().len() == size && old(io).image().take(8) == S::thin_magic(),
    ensures outcome(old(io),final(io),first,size,thin,*old(visitor),*final(visitor),r),
))]
pub(super) fn visit<S: Source, V: FnMut(Name<'_>)>(
    io: &mut S,
    first: u64,
    size: u64,
    thin: bool,
    visitor: &mut V,
) -> Result<(), S::Error> {
    proof! { reveal(visit_reads); assert(path_calls::<V>(*old(visitor),Seq::empty(),*visitor)); }
    if !thin {
        return Ok(());
    }
    let (headers, range) = collect(io, first, size)?;
    proof! { reveal(scanned); }
    if !headers.iter().any({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == h.visit,))]
        |h: &Indexed| h.visit
    }) {
        proof! { assert(visited::<S>(io.history(),io.image(),first,size,headers@,range,Seq::empty(),true)); }
        return Ok(());
    }
    proof_decl! { let ghost image = io.image(); }
    proof_decl! { let ghost before_table = io.history(); }
    let loaded = index::load_table(io, range);
    proof! {
        if before_table != io.history() {
            assert(io.history().drop_last() =~= before_table);
            assert(range is Some);
            assert(exists|i:int| 0 <= i < headers@.len() && (#[trigger] headers@[i]).visit);
            assert(visit_reads(image,first,size,old(io).history(),io.history()));
        }
    }
    proof! {
        if let (Ok(table),Some(region)) = (&loaded,required_table(image,first,size)) {
            assert(range == Some(region));
            assert(io.history().last() == index::Read::Table(region.start,region.size,Ok(table.bytes)));
        }
    }
    let table = loaded?;
    let Some(archive) = io.parse(size, &headers, &table) else {
        return Err(io.malformed());
    };
    let ok = dispatch(
        &archive,
        &headers,
        &table,
        visitor,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost::<&S>(&*io)),
    );
    proof! {
        let paths = choose|paths:Seq<Loan>| #[trigger] path_calls::<V>(*old(visitor),paths,*visitor) &&
            delivery::<S::Placement>(&headers,&table,archive.candidates(),paths,ok);
        assert(visited::<S>(io.history(),image,first,size,headers@,range,paths,ok));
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
