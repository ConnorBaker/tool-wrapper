//! Selection of GNU thin archive members and ordered delivery of validated paths.

use super::header::{self, Raw};
#[cfg(verus_keep_ghost)]
use super::index::Request;
use super::index::{self, Indexed, Members, Name, NameMode, Table, TableRange};
use super::layout;
use std::collections::HashSet;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Pinned object probes these leading physical headers to determine the archive variant.
pub(super) const PROBE_HEADERS: usize = 4;

pub(super) enum Kind {
    Symbol,
    Names,
    Path(NameMode),
    Invalid,
}

verus! {
    pub(super) open spec fn kind(field: Seq<u8>) -> Kind {
        let raw = field.take(header::trim_end(field));
        if raw == header::SYMBOL32@ || raw == header::SYMBOL64@ { Kind::Symbol }
        else if raw == header::NAMES@ { Kind::Names }
        else if raw.len() >= 3 && raw[0] == 35 && raw[1] == 49 && raw[2] == 47 { Kind::Invalid }
        else if raw.len() > 0 && raw[0] == 47 {
            let end = crate::bytes::position(raw,b':');
            if end < 2 || !crate::decimal::digits(raw.subrange(1,end)) { Kind::Invalid }
            else if end == raw.len() { Kind::Path(NameMode::Table(end as u8)) }
            else if end + 1 < raw.len() && crate::decimal::digits(raw.skip(end+1)) {
                Kind::Path(NameMode::Nested(end as u8))
            } else { Kind::Invalid }
        } else { Kind::Path(NameMode::Inline) }
    }

    pub(super) open spec fn mode(kind:Kind) -> Option<NameMode> {
        match kind { Kind::Path(mode) => Some(mode), _ => None }
    }

    pub(super) open spec fn uses_table(kind:Kind) -> bool {
        match kind { Kind::Path(mode) => !(mode is Inline), _ => false }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires field.len() == 16, ensures r == kind(field@),))]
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
        return Kind::Path(NameMode::Inline);
    }
    // Each decimal token has at most fifteen digits in a fixed name field.
    // Admission checks syntax. Delivery converts the selected table index.
    let end = crate::bytes::first(raw, b':');
    if end < 2 || !raw[1..end].iter().all(crate::decimal::is_digit) {
        return Kind::Invalid;
    }
    if end == raw.len() {
        Kind::Path(NameMode::Table(end as u8))
    } else if end + 1 < raw.len() && raw[end + 1..].iter().all(crate::decimal::is_digit) {
        Kind::Path(NameMode::Nested(end as u8))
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
        ensures raw_at(image,at) == raw, name_field_at(image,at) == raw@.take(16),
    {
        assert(exists|r:Raw| r@ == image.subrange(at as int,at+header::LENGTH));
        assert(raw_at(image,at) =~= raw);
        assert(name_field_at(image,at) =~= raw@.take(16));
    }

    pub(super) open spec fn name_field_at(image:Seq<u8>, at:u64) -> Seq<u8> {
        image.subrange(at as int,at+16)
    }

    // Select by physical ordinal. Deduplication compares all sixteen wire
    // bytes, so distinct fields resolving to the same path are both visited.
    pub(super) open spec fn field_at(log:Seq<layout::Member>, image:Seq<u8>, i:int) -> Seq<u8> {
        name_field_at(image,log[i].offset)
    }

    pub(super) open spec fn earlier(log:Seq<layout::Member>, image:Seq<u8>, n:int, key:Seq<u8>) -> bool {
        exists|j:int| 0 <= j < n && #[trigger] field_at(log,image,j) == key
    }
    pub(super) open spec fn is_names(image:Seq<u8>) -> spec_fn(layout::Member) -> bool {
        |member:layout::Member| kind(name_field_at(image,member.offset)) is Names
    }

    pub(super) open spec fn stored_range(m:layout::Member) -> TableRange {
        TableRange {start:(m.offset+header::LENGTH) as u64, size:m.declared}
    }
    pub(super) open spec fn selected(log:Seq<layout::Member>, image:Seq<u8>, i:int) -> Option<NameMode> {
        let field = field_at(log,image,i);
        if earlier(log,image,i,field) { None } else { mode(kind(field)) }
    }

    pub(super) open spec fn retained(log:Seq<layout::Member>, image:Seq<u8>) -> spec_fn(int) -> Option<Indexed> {
        |i:int| {
            let m = log[i];
            let path = selected(log,image,i);
            if i < PROBE_HEADERS || path is Some {
                Some(Indexed {offset:m.offset,raw:raw_at(image,m.offset),path})
            }
            else { None }
        }
    }
    // All references follow the unique table. A malformed physical layout
    // invalidates the whole collection before callback dispatch begins.
    pub(super) open spec fn admitted(k:Kind, has_table:bool) -> bool {
        &&& !(k is Invalid)
        &&& (k is Names ==> !has_table)
        &&& (uses_table(k) ==> has_table)
    }

    pub(super) open spec fn valid_at(log:Seq<layout::Member>, image:Seq<u8>, i:int) -> bool {
        admitted(kind(field_at(log,image,i)),log.take(i).filter(is_names(image)).len() > 0)
    }

    pub(super) open spec fn positions(n:nat) -> Seq<int> {Seq::new(n,|i:int| i)}

    pub(super) open spec fn prefix_plan(log:Seq<layout::Member>, image:Seq<u8>, n:int) -> Plan {
        let tables = log.take(n).filter(is_names(image));
        Plan {
            valid: forall|i:int| 0 <= i < n ==> #[trigger] valid_at(log,image,i),
            entries: positions(log.len()).take(n).filter_map(retained(log,image)),
            table: if tables.len() == 0 { None } else { Some(stored_range(tables.last())) },
        }
    }

    pub(super) open spec fn project(log:Seq<layout::Member>, image:Seq<u8>) -> Plan {
        prefix_plan(log,image,log.len() as int)
    }

    proof fn advance_plan(log:Seq<layout::Member>, image:Seq<u8>, i:int)
        requires 0 <= i < log.len(),
        ensures ({
            let p = prefix_plan(log,image,i);
            let q = prefix_plan(log,image,i+1);
            let field = field_at(log,image,i);
            let k = kind(field);
            &&& valid_at(log,image,i) == admitted(k,p.table is Some)
            &&& q.valid == (p.valid && valid_at(log,image,i))
            &&& q.entries == match retained(log,image)(i) {
                Some(member) => p.entries.push(member), None => p.entries,
            }
            &&& q.table == if k is Names { Some(stored_range(log[i])) } else { p.table }
            &&& forall|key:Seq<u8>| #[trigger] earlier(log,image,i+1,key) == (earlier(log,image,i,key) || field == key)
        }),
    {
        let ids = positions(log.len());
        assert(ids[i] == i);
        ids.lemma_filter_map_take_succ(retained(log,image),i);
        assert(log.take(i+1) =~= log.take(i).push(log[i]));
        log.take(i).lemma_filter_push(log[i],is_names(image));
        assert forall|key:Seq<u8>| #[trigger] earlier(log,image,i+1,key) == (earlier(log,image,i,key) || field_at(log,image,i) == key) by {
            if earlier(log,image,i+1,key) {
                let prev=choose|j:int| 0 <= j < i+1 && #[trigger] field_at(log,image,j) == key;
                if prev < i { assert(earlier(log,image,i,key)); }
            }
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
        &&& layout::physical(image,first,size,true) == (log,size)
        &&& project(log,image).valid
    }

    pub(super) open spec fn modeled(image:Seq<u8>, first:u64, size:u64) -> Seq<layout::Member> {
        layout::physical(image,first,size,true).0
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
        type Object<'a>: Members<'a>;
        fn parse<'a>(&self, size:u64, headers:&'a index::Headers, table:&'a Table,
            #[cfg(verus_keep_ghost)] range:Ghost<Option<TableRange>>) -> (r:Option<Self::Object<'a>>) {
            requires self.image().len() == size, 8 <= size, self.image().take(8) == Self::thin_magic(),
                scanned(self.image(),8,size,headers@,range@), index::from_range(self.image(),range@,table),
            ensures r.is_some() == Self::object_accepts(self.image(),size,headers@,table.start,table.bytes@),
                r matches Some(obj) ==> obj.candidates() == Self::candidates(self.image(),size,headers@,table.start,table.bytes@)
                    && index::inline_loans::<Self::Placement,Self::Object<'a>>(headers,&obj),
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
                    Err(_) => final(seen)@ == old(seen)@,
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
    // A successful read prefix names exactly the admitted physical members
    // already examined. Thin name admission determines whether it can continue.
    pub(super) open spec fn read_prefix<E>(log:Seq<layout::Member>, prior:Seq<index::Read<E>>,
        trace:Seq<index::Read<E>>, n:int) -> bool {
        &&& 0 <= n <= log.len()
        &&& trace.len() == prior.len() + n
        &&& prior.is_prefix_of(trace)
        &&& forall|i:int| 0 <= i < n ==> #[trigger] trace[prior.len()+i] == index::Read::Header(log[i].offset,Ok(()))
    }

    pub(super) open spec fn request_at(log:Seq<layout::Member>, stop:u64, n:int) -> u64 {
        if n < log.len() { log[n].offset } else { stop }
    }

    proof fn append_read<E>(log:Seq<layout::Member>, prior:Seq<index::Read<E>>, trace:Seq<index::Read<E>>, n:int)
        requires read_prefix(log,prior,trace,n), n < log.len(),
        ensures read_prefix(log,prior,trace.push(index::Read::Header(log[n].offset,Ok(()))),n+1),
    {
        let next = trace.push(index::Read::Header(log[n].offset,Ok(())));
        assert(next.take(prior.len() as int) =~= prior);
    }

    pub(super) open spec fn required_table(image:Seq<u8>,first:u64,size:u64) -> Option<TableRange> {
        let (log,stop) = layout::physical(image,first,size,true);
        let plan = project(log,image);
        if plan.table matches Some(region) && stop == size && region.size > 0 &&
            (exists|i:int| 0 <= i < plan.entries.len() && (#[trigger] plan.entries[i]).path is Some)
        { plan.table } else { None }
    }

    pub(super) open spec fn reserves_at(request:Request, log:Seq<layout::Member>, image:Seq<u8>, i:int) -> bool {
        match request {
            Request::Key => mode(kind(field_at(log,image,i))) is Some,
            Request::Header => retained(log,image)(i) is Some,
            _ => false,
        }
    }

    #[verifier::opaque]
    pub(super) open spec fn scan_reads<E>(image:Seq<u8>,first:u64,size:u64,
        prior:Seq<index::Read<E>>,trace:Seq<index::Read<E>>) -> bool {
        let (log,stop) = layout::physical(image,first,size,true);
        let n = trace.len() - prior.len();
        ||| read_prefix(log,prior,trace,n) && prefix_plan(log,image,n).valid
            && n == log.len() && !layout::wants_header(stop,size)
        ||| n > 0 && read_prefix(log,prior,trace.drop_last(),n-1) && prefix_plan(log,image,n-1).valid
            && match trace.last() {
                index::Read::Header(at,reply) => at == request_at(log,stop,n-1) && layout::wants_header(at,size)
                    && (reply is Err || n-1 == log.len() || !valid_at(log,image,n-1)),
                index::Read::Unissued(request,_) => n > 1 && reserves_at(request,log,image,n-2),
                _ => false,
            }
    }

    #[verifier::opaque]
    pub(super) open spec fn visit_reads<E>(image:Seq<u8>,first:u64,size:u64,
        prior:Seq<index::Read<E>>,trace:Seq<index::Read<E>>) -> bool {
        ||| scan_reads(image,first,size,prior,trace)
        ||| {
            let headers = trace.drop_last();
            let log = modeled(image,first,size);
            let plan = project(log,image);
            &&& prior.len() < trace.len()
            &&& read_prefix(log,prior,headers,log.len() as int)
            &&& wire(log,image,first,size)
            &&& plan.table matches Some(region)
            &&& (exists|i:int| 0 <= i < plan.entries.len() && (#[trigger] plan.entries[i]).path is Some)
            &&& match trace.last() {
                index::Read::Table(at,len,_) => at == region.start && len == region.size && len > 0,
                index::Read::Unissued(Request::Table,_) => true,
                index::Read::Unissued(Request::Length(at,len),_) => at == region.start && len == region.size,
                _ => false,
            }
        }
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 8 <= first <= size, size == old(io).image().len(), old(io).ready(),
    ensures index::retained(old(io),final(io)),
        scan_reads(old(io).image(),first,size,old(io).history(),final(io).history()),
        r is Ok ==> {
            let log = modeled(old(io).image(),first,size);
            read_prefix(log,old(io).history(),final(io).history(),log.len() as int)
        },
        index::propagated(old(io).faults(),final(io).faults(),r),
        old(io).resources_available() ==> final(io).resources_available(),
        old(io).resources_available() ==> old(io).faults() == final(io).faults(),
        old(io).faults() == final(io).faults() && r is Err ==> r == Err(S::malformed_error()),
        old(io).faults() == final(io).faults() && wire(modeled(old(io).image(),first,size),
            old(io).image(),first,size) ==> r is Ok,
        r matches Ok((headers,range)) ==> scanned(old(io).image(),first,size,headers@,range),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(25))]
pub(super) fn collect<S: Source>(
    io: &mut S,
    first: u64,
    size: u64,
) -> Result<(Vec<Indexed>, Option<TableRange>), S::Error> {
    let mut seen = io.new_seen();
    let mut headers: Vec<Indexed> = Vec::new();
    let mut range: Option<TableRange> = None;
    let mut offset = first;
    proof_decl! {
        let ghost log = modeled(io.image(),first,size);
        let ghost stop = layout::physical(io.image(),first,size,true).1;
        let ghost mut ordinal = 0int;
    }
    proof! {
        reveal(Seq::filter_map);
        assert(log.skip(0) =~= log);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 8 <= first <= offset <= size, index::retained(old(io),io),
            range matches Some(region) ==> first <= region.start && region.start as int + region.size <= offset,
            size == old(io).image().len(),
            old(io).resources_available() ==> io.resources_available(),
            layout::physical(io.image(),first,size,true) == (log,stop),
            0 <= ordinal <= log.len() && layout::physical(io.image(),offset,size,true) == (log.skip(ordinal),stop),
            read_prefix(log,old(io).history(),io.history(),ordinal),
            io.faults() == old(io).faults(),
            ({
                let plan = prefix_plan(log,io.image(),ordinal);
                &&& plan.valid && plan.entries == headers@ && plan.table == range
                &&& forall|key:[u8;16]| #[trigger] seen@.contains(key) == (mode(kind(key@)) is Some && earlier(log,io.image(),ordinal,key@))
            }),
            io.keys_ready(&seen),
            first as int + seen@.len() * header::LENGTH <= offset,
            first as int + headers@.len() * header::LENGTH <= offset,
            (headers.len() < PROBE_HEADERS || ordinal < PROBE_HEADERS) ==> headers.len() == ordinal,
            index::ordered(headers@),
            headers.len() > 0 ==> headers@.last().offset < offset,
            index::headers_located(io.image(),headers@),
        decreases size-offset,
    ))]
    while offset < size {
        proof! {
            reveal(scan_reads);
            reveal(wire);
            let frontier = layout::physical(io.image(),offset,size,true);
            assert(if frontier.0.len() == 0 { frontier.1 == offset } else { frontier.0[0].offset == offset });
            assert(request_at(log,stop,ordinal) == offset);
            assert forall|reply:Result<(),S::Error>| layout::wants_header(offset,size)
                && (reply is Err || ordinal == log.len()) implies
                scan_reads(io.image(),first,size,old(io).history(),
                    #[trigger] io.history().push(index::Read::Header(offset,reply))) by {
                assert(io.history().push(index::Read::Header(offset,reply)).drop_last() =~= io.history());
            }
        }
        proof_decl! { let ghost before_read = io.history(); }
        let (raw, member, next) = layout::read_member!(io.read_header, offset, size, true)?;
        proof! {
            assert(layout::decoded_at(raw@,offset,size,true) == Some((member,next)));
            let tail = layout::physical(io.image(),next,size,true);
            assert(log.skip(ordinal) == seq![member] + tail.0);
            assert(log.skip(ordinal)[0] == log[ordinal]);
            assert(log.skip(ordinal).skip(1) =~= tail.0);
            vstd::seq_lib::lemma_seq_skip_of_skip(log,ordinal,1);
            append_read(log,old(io).history(),before_read,ordinal);
            assert(io.history().drop_last() =~= before_read);
            read_at(io.image(),offset,raw);
            assert(field_at(log,io.image(),ordinal) == raw@.take(16));
            advance_plan(log,io.image(),ordinal);
            if wire(log,io.image(),first,size) {
                assert(valid_at(log,io.image(),ordinal));
            }
            if !valid_at(log,io.image(),ordinal) {
                assert(scan_reads(io.image(),first,size,old(io).history(),io.history()));
            } else {
                assert forall|kind:Request,e:S::Error| reserves_at(kind,log,io.image(),ordinal) implies
                    scan_reads(io.image(),first,size,old(io).history(),
                    #[trigger] io.history().push(index::Read::Unissued(kind,e))) by {
                    assert(io.history().push(index::Read::Unissued(kind,e)).drop_last() =~= io.history());
                }
            }
        }
        let field = header::name(&raw);
        let path = match classify(field) {
            Kind::Symbol => None,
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
                None
            }
            Kind::Invalid => return Err(io.malformed()),
            Kind::Path(mode) => {
                if range.is_none() && !matches!(mode, NameMode::Inline) {
                    return Err(io.malformed());
                }
                let mut key = [0; 16];
                key.copy_from_slice(field);
                if io.remember(&mut seen, key)? {
                    Some(mode)
                } else {
                    None
                }
            }
        };
        if headers.len() < PROBE_HEADERS || path.is_some() {
            io.reserve(&mut headers)?;
            proof! { assert(io.header_room(&headers) >= 1); }
            proof_decl! { let ghost before = headers@; }
            headers.push(Indexed { offset, raw, path });
            proof! { index::retain(io.image(),before,headers@.last()); }
        }
        proof! { ordinal = ordinal + 1; }
        offset = next;
    }
    proof! {
        reveal(scan_reads);
        reveal(scanned);
        reveal(wire);
        assert(ordinal == log.len() && stop == size);
    }
    Ok((headers, range))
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
        index::resolution(entry,table,candidates(entry.offset))
    }

    pub(super) open spec fn paths_valid(entries:Seq<Indexed>, table:Seq<u8>,
        candidates:spec_fn(u64)->Option<Seq<u8>>) -> bool {
        forall|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).path is Some ==>
            resolution(entries[i],table,candidates) is Some
    }

    // Delivery reaches the first selected entry without a name, or exhausts the retained headers.
    pub(super) open spec fn selected_name<P:index::NameStorage>(headers:&index::Headers,table:&Table,
        candidates:spec_fn(u64)->Option<Seq<u8>>) -> spec_fn(int) -> Option<Loan> {
        |i:int| match resolution(headers@[i],table.bytes@,candidates) {
            Some(name) => Some((name,index::origin::<P>(headers,i,table))),
            None => None,
        }
    }

    pub(super) open spec fn delivered<P:index::NameStorage>(headers:&index::Headers, n:int, table:&Table,
        candidates:spec_fn(u64)->Option<Seq<u8>>, paths:Seq<Loan>) -> bool {
        let entries = headers@;
        &&& paths == positions(entries.len()).take(n).filter_map(selected_name::<P>(headers,table,candidates))
        &&& forall|i:int| 0 <= i < n && (#[trigger] entries[i]).path is Some ==>
            (resolution(entries[i],table.bytes@,candidates) matches Some(name) && index::grounded(entries[i],table,name))
    }

    pub(super) open spec fn delivery<P:index::NameStorage>(headers:&index::Headers, table:&Table,
        candidates:spec_fn(u64)->Option<Seq<u8>>, paths:Seq<Loan>, ok:bool) -> bool {
        let entries = headers@;
        if ok { delivered::<P>(headers,entries.len() as int,table,candidates,paths) }
        else {
            exists|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).path is Some
                && (resolution(entries[i],table.bytes@,candidates) is None)
                && delivered::<P>(headers,i,table,candidates,paths)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires accepts_paths::<V>(), index::inline_loans::<S::Placement,O>(headers,obj),
    ensures exists|paths:Seq<Loan>| #[trigger] path_calls::<V>(*old(visitor),paths,*final(visitor)) &&
            delivery::<S::Placement>(headers,table,obj.candidates(),paths,r is Some),
        (r is Some) == paths_valid(headers@,table.bytes@,obj.candidates()),
))]
fn dispatch<'a, O: Members<'a>, V: FnMut(Name<'_>), #[cfg(verus_keep_ghost)] S: index::TableIo>(
    obj: &O,
    headers: &'a index::Headers,
    table: &'a Table,
    visitor: &mut V,
    #[cfg(verus_keep_ghost)] source: Ghost<&S>,
) -> Option<()> {
    proof_decl! { let ghost mut paths = Seq::<Loan>::empty(); let ghost ordinals = positions(headers@.len()); }
    proof! {
        reveal(Seq::filter_map);
        assert(paths =~= ordinals.take(0).filter_map(selected_name::<S::Placement>(headers,table,obj.candidates())));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ordinals == positions(headers@.len()),
            index::inline_loans::<S::Placement,O>(headers,obj),
            delivered::<S::Placement>(headers,i as int,table,obj.candidates(),paths),
            path_calls::<V>(*old(visitor),paths,*visitor),
            accepts_paths::<V>(),
    ))]
    for i in 0..headers.len() {
        proof! {
            assert(ordinals[i as int] == i);
            ordinals.lemma_filter_map_take_succ(selected_name::<S::Placement>(headers,table,obj.candidates()),i as int);
        }
        if headers[i].path.is_some() {
            let name = index::path(
                headers,
                i,
                table,
                obj,
                #[cfg(verus_keep_ghost)]
                source,
            )?;
            proof_decl! { let ghost previous = *visitor; }
            let active = &mut *visitor;
            visit_path(active, name);
            proof! {
                let loan = (name@,index::origin::<S::Placement>(headers,i as int,table));
                assert(selected_name::<S::Placement>(headers,table,obj.candidates())(i as int) == Some(loan));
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
            assert forall|j:int| 0 <= j < i+1 && (#[trigger] headers@[j]).path is Some implies
                (resolution(headers@[j],table.bytes@,obj.candidates()) matches Some(name) && index::grounded(headers@[j],table,name)) by {}
        }
    }
    Some(())
}

verus! {
    // None rejects before delivery. Some(false) stops at the first unusable name.
    pub(super) open spec fn dispatch_result<S:Source>(image:Seq<u8>, first:u64, size:u64) -> Option<bool> {
        let log = modeled(image,first,size);
        let plan = project(log,image);
        let (start, len) = match plan.table { Some(r) => (r.start, r.size), None => (0u64,0u64) };
        let bytes = image.subrange(start as int,start as int + len);
        if !wire(log,image,first,size) { None }
        else if !(exists|i:int| 0 <= i < plan.entries.len() && (#[trigger] plan.entries[i]).path is Some) { Some(true) }
        else if len <= usize::MAX && start as int + len <= image.len()
            && S::object_accepts(image,size,plan.entries,start,bytes) {
            Some(paths_valid(plan.entries,bytes,S::candidates(image,size,plan.entries,start,bytes)))
        } else { None }
    }
    pub(super) open spec fn visited<S:Source>(reads:Seq<index::Read<S::Error>>,image:Seq<u8>,
        first:u64, size:u64, entries:Seq<Indexed>, range:Option<TableRange>, paths:Seq<Loan>, ok:bool) -> bool {
        &&& scanned(image,first,size,entries,range)
        &&& if exists|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).path is Some {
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
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == (h.path is Some),))]
        |h: &Indexed| h.path.is_some()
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
            assert(exists|i:int| 0 <= i < headers@.len() && (#[trigger] headers@[i]).path is Some);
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
    let Some(archive) = io.parse(
        size,
        &headers,
        &table,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(range)),
    ) else {
        return Err(io.malformed());
    };
    let delivered = dispatch(
        &archive,
        &headers,
        &table,
        visitor,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost::<&S>(&*io)),
    );
    proof! {
        let paths = choose|paths:Seq<Loan>| #[trigger] path_calls::<V>(*old(visitor),paths,*visitor) &&
            delivery::<S::Placement>(&headers,&table,archive.candidates(),paths,delivered is Some);
        assert(visited::<S>(io.history(),image,first,size,headers@,range,paths,delivered is Some));
    }
    if delivered.is_some() {
        Ok(())
    } else {
        Err(io.malformed())
    }
}
