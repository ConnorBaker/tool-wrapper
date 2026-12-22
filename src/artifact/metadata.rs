//! Validate physical archive metadata fields before applying positioned edits.

#[cfg(not(verus_keep_ghost))]
use crate::archive::{header, layout};
#[cfg(verus_keep_ghost)]
use crate::file_bytes::{overwrite, positioned_write};
#[cfg(verus_keep_ghost)]
use crate::{header, layout};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../proof/archive_normal_form.rs"]
mod normal_form;

verus! {
    // Plan entries are the absolute starts of the fields passed to the writer.
    pub(super) open spec fn normalized(bytes: Seq<u8>, offsets:Seq<u64>, value:Seq<u8>) -> Seq<u8>
        decreases offsets.len(),
    {
        if offsets.len() == 0 { bytes }
        else { overwrite(normalized(bytes,offsets.drop_last(),value),offsets.last() as int,value) }
    }

    pub(super) type Reservation<E> = (nat,Result<(),E>);

    pub(super) open spec fn reserved<E>(calls:Seq<Reservation<E>>, count:nat) -> bool {
        calls.len() == count && forall|i:int| 0 <= i < count ==> {
            let call = #[trigger] calls[i];
            call.0 == i && call.1 is Ok
        }
    }

    pub(super) open spec fn allocation_phase<E>(calls:Seq<Reservation<E>>, r:Result<(),E>) -> bool {
        reserved(calls,calls.len()) || (r matches Err(e) && calls.len() > 0
            && reserved(calls.drop_last(),(calls.len()-1) as nat)
            && calls.last() == ((calls.len()-1) as nat,Err(e)))
    }

    pub(super) type Write<E> = (u64,Seq<u8>,Result<(),E>);

    // Reads, mode checks and reservations leave this state unchanged.
    pub(super) struct Image<E> {
        pub bytes: Seq<u8>,
        pub descriptor: Option<(u32,int,int,bool)>,
        pub buffered: bool,
        pub ready: bool,
        pub writes: Seq<Write<E>>,
    }

    pub(super) open spec fn status<E>(fault:Option<E>) -> Result<(),E> {
        match fault {Some(e) => Err(e), None => Ok(())}
    }

    pub(super) open spec fn valid(offsets:Seq<u64>, limit:u64) -> bool {
        forall|j:int| 0 <= j < offsets.len() ==> (#[trigger] offsets[j]) + (header::MODE - header::DATE) <= limit
    }

    pub(super) open spec fn separated(offsets:Seq<u64>) -> bool {
        forall|a:int,b:int| 0 <= a < b < offsets.len() ==>
            (#[trigger] offsets[a]) + header::LENGTH <= (#[trigger] offsets[b])
    }

    pub(super) open spec fn success<E>(writes:Seq<Write<E>>, offsets:Seq<u64>, value:Seq<u8>) -> bool {
        writes.len() == offsets.len() &&
            forall|i:int| 0 <= i < offsets.len() ==> #[trigger] writes[i] == (offsets[i],value,Ok(()))
    }

    pub(super) open spec fn outside(p:int, offsets:Seq<u64>, count:int) -> bool {
        !(exists|j:int| 0 <= j < count && #[trigger] offsets[j] <= p < offsets[j] + (header::MODE - header::DATE))
    }

    pub(super) open spec fn finished<E>(before:Seq<u8>, offsets:Seq<u64>, value:Seq<u8>, limit:u64,
        writes:Seq<Write<E>>, after:Seq<u8>, buffered:bool, r:Result<(),E>) -> bool {
        &&& after.len() == before.len()
        &&& match r {
            Ok(()) => success(writes,offsets,value) && after == normalized(before,offsets,value),
            Err(e) => {
                let n = writes.len() - 1;
                &&& 0 <= n < offsets.len()
                &&& success(writes.drop_last(),offsets.take(n),value)
                &&& writes.last() == (offsets[n],value,Err(e))
                &&& positioned_write(normalized(before,offsets.take(n),value),
                    offsets[n],value,after,buffered,Err(e))
            }
        }
        &&& forall|p:int| 0 <= p < limit && outside(p,offsets,offsets.len() as int)
            ==> #[trigger] after[p] == before[p]
    }
}

proof_trait! {
    trait ArchiveEdit {
        spec {
            spec fn gate(&self, end:&Self, r:Result<(),Self::Error>) -> bool;
            spec fn capacity(offsets:&Vec<u64>) -> usize;
            spec fn frame(&self, end:&Self) -> bool;
            spec fn write_step(&self, end:&Self, at:u64, bytes:Seq<u8>, r:Result<(),Self::Error>) -> bool;
            spec fn read_step(&self, end:&Self, at:u64, len:nat, r:Result<(),Self::Error>) -> bool;
            spec fn reserve_step(&self, end:&Self, r:Result<(),Self::Error>) -> bool;
            spec fn image(&self) -> Image<Self::Error>;
            spec fn reserves(&self) -> Seq<Reservation<Self::Error>>;
            spec fn fault(&self) -> Option<Self::Error>;
            spec fn invalid() -> Self::Error;
        }
        type Error;
        fn check_mode(&mut self) -> (r:Result<(),Self::Error>) {
            ensures old(self).gate(final(self),r), old(self).frame(final(self)),
                forall|a:&Self| a.frame(old(self)) ==> #[trigger] a.frame(final(self)),
                final(self).image() == old(self).image(),
                final(self).fault() == old(self).fault(), final(self).reserves() == old(self).reserves(),
        }
        fn extent(&self) -> (r:u64) {
            requires self.image().ready,
            ensures r == self.image().bytes.len(),
        }
        fn read(&mut self, offset:u64, into:&mut [u8]) -> (r:Result<(),Self::Error>) {
            requires old(self).image().ready, old(self).fault() is None,
                offset + old(into).len() <= old(self).image().bytes.len(),
            ensures final(self).image() == old(self).image(),
                forall|a:&Self| a.frame(old(self)) ==> #[trigger] a.frame(final(self)),
                final(self).reserves() == old(self).reserves(), status(final(self).fault()) == r,
                r is Ok ==> final(into)@ == old(self).image().bytes.subrange(offset as int,offset+old(into).len()),
                old(self).read_step(final(self),offset,old(into).len() as nat,r),
        }
        fn reserve(&mut self, offsets:&mut Vec<u64>) -> (r:Result<(),Self::Error>) {
            requires old(self).fault() is None, old(self).reserves().len() == old(offsets).len(),
            ensures old(self).reserve_step(final(self),r),
                forall|a:&Self| a.frame(old(self)) ==> #[trigger] a.frame(final(self)),
                final(self).image() == old(self).image(), final(self).fault() == match r {Err(e) => Some(e), Ok(_) => None},
                final(offsets)@ == old(offsets)@,
                final(self).reserves() == old(self).reserves().push((old(offsets).len() as nat,r)),
                r is Ok ==> final(offsets).len() < Self::capacity(final(offsets)),
        }
        fn write(&mut self, offset:u64, value:&[u8]) -> (r:Result<(),Self::Error>) {
            requires old(self).image().ready, offset as int + value.len() <= old(self).image().bytes.len(),
            ensures old(self).write_step(final(self),offset,value@,r),
                forall|a:&Self| a.frame(old(self)) ==> #[trigger] a.frame(final(self)),
                final(self).image().ready, final(self).image().descriptor == old(self).image().descriptor,
                final(self).image().writes == old(self).image().writes.push((offset,value@,r)),
                final(self).image().buffered == old(self).image().buffered,
                final(self).reserves() == old(self).reserves(),
                final(self).fault() == old(self).fault(), old(self).image().descriptor is None ==> r is Ok,
                positioned_write(old(self).image().bytes,offset,value@,final(self).image().bytes,old(self).image().buffered,r),
        }
        fn malformed(&self) -> (error:Self::Error) { ensures error == Self::invalid(), }
    }
}

verus! {
    pub(super) open spec fn edit(raw:Seq<u8>, value:Seq<u8>) -> bool {
        let prior = raw.subrange(header::DATE as int,header::MODE as int);
        prior != value && !(header::name_field(raw) == header::NAMES@ &&
            forall|i:int| 0 <= i < prior.len() ==> #[trigger] prior[i] == b' ')
    }

    pub(super) open spec fn members(image:Seq<u8>, at:u64, limit:u64, thin:bool, value:Seq<u8>) -> Option<Seq<u64>> {
        layout::projected(image,at,limit,thin,|m:layout::Member,raw:Seq<u8>|
            if edit(raw,value) {Some((m.offset+header::DATE) as u64)} else {None})
    }

    // Unknown magic is a no-op. Recognized archives must parse through EOF
    // before the first write, including the physically stored thin symbol tables.
    pub(super) open spec fn plan(image:Seq<u8>) -> Option<Seq<u64>> {
        let limit = image.len() as u64;
        match header::format(image.take(8)) {
            Some(thin) if limit >= 8 => members(image,8,limit,thin,ZERO_FIELDS@),
            _ => Some(Seq::empty()),
        }
    }

    pub(super) open spec fn planned<E>(wanted:Option<Seq<u64>>, fault:Option<E>, invalid:E, result:Result<Vec<u64>,E>) -> bool {
        match fault {
            Some(e) => result == Err(e),
            None => match wanted {
                Some(offsets) => result matches Ok(edits) && edits@ == offsets,
                None => result == Err(invalid),
            }
        }
    }

    pub(super) open spec fn keeps<A:ArchiveEdit>(start:&A, end:&A) -> bool {
        forall|entry:&A| entry.frame(start) ==> #[trigger] entry.frame(end)
    }

    // A complete member consumes one header and reserves one slot iff edited.
    // None is a terminal observation, including EOF or a malformed short tail.
    pub(super) open spec fn member<A:ArchiveEdit>(begin:&A, end:&A, at:u64, next:Option<u64>, thin:bool, value:Seq<u8>) -> bool {
        let limit = begin.image().bytes.len() as u64;
        let n = header::LENGTH as nat;
        let r = status(end.fault());
        if !layout::wants_header(at,limit) { next is None && begin == end }
        else {
            let raw = begin.image().bytes.subrange(at as int,at + n);
            ||| next is None && r is Err && begin.read_step(end,at,n,r)
            ||| match layout::decoded_at(raw,at,limit,thin) {
                None => next is None && r is Ok && begin.read_step(end,at,n,Ok(())),
                Some((_,pos)) if edit(raw,value) =>
                    next == (if r is Ok {Some(pos)} else {None}) && exists|mid:&A|
                        #[trigger] begin.read_step(mid,at,n,Ok(())) && mid.fault() is None && mid.reserve_step(end,r),
                Some((_,pos)) => next == Some(pos) && r is Ok && begin.read_step(end,at,n,Ok(())),
            }
        }
    }

    pub(super) open spec fn through<A:ArchiveEdit>(begin:&A, end:&A, at:u64, thin:bool, value:Seq<u8>) -> bool
        decreases at,
    {
        &&& keeps(begin,end)
        &&& end.fault() is None
        &&& if at == 8 { begin.read_step(end,0,8,Ok(())) }
        else { exists|prev:&A,pos:u64| pos < at && #[trigger] member(prev,end,pos,Some(at),thin,value)
            && through(begin,prev,pos,thin,value) }
    }

    pub(super) open spec fn scanned<A:ArchiveEdit>(begin:&A, end:&A) -> bool {
        let format = header::format(begin.image().bytes.take(8));
        &&& keeps(begin,end)
        &&& if begin.image().bytes.len() < 8 { begin == end }
        else {
            ||| (status(end.fault()) is Err || format is None) && begin.read_step(end,0,8,status(end.fault()))
            ||| format matches Some(thin) && exists|prev:&A,at:u64|
                #[trigger] through(begin,prev,at,thin,ZERO_FIELDS@)
                && member(prev,end,at,None,thin,ZERO_FIELDS@)
        }
    }

    pub(super) open spec fn edits<A:ArchiveEdit>(begin:&A, end:&A) -> bool
        decreases end.image().writes.len(),
    {
        &&& keeps(begin,end)
        &&& if end.image().writes.len() == 0 { begin == end }
        else {
            let op = end.image().writes.last();
            exists|prev:&A| #[trigger] prev.write_step(end,op.0,op.1,op.2)
                && end.image().writes == prev.image().writes.push(op)
                && positioned_write(prev.image().bytes,op.0,op.1,end.image().bytes,prev.image().buffered,op.2)
                && edits(begin,prev)
        }
    }

    // The actual descriptor and allocator endpoints of adjacent calls coincide.
    // One scan ends before the first edit. Either phase can end on a failure.
    pub(super) open spec fn effects<A:ArchiveEdit>(begin:&A, end:&A) -> bool {
        exists|scan:&A| #[trigger] scanned(begin,scan) && edits(scan,end)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).image().ready, old(io).fault() is None, old(io).image().bytes.len() == limit, old(io).reserves().len() == 0,
    ensures scanned(old(io),final(io)),
        final(io).image() == old(io).image(), allocation_phase(final(io).reserves(),match r { Ok(_) => Ok(()), Err(e) => Err(e) }),
        planned(plan(old(io).image().bytes),final(io).fault(),A::invalid(),r),
        plan(old(io).image().bytes) matches Some(edits)
            ==> final(io).reserves().len() <= edits.len(),
        r matches Ok(fields) ==> valid(fields@,limit) && separated(fields@) && reserved(final(io).reserves(),fields@.len()),
))]
fn collect<A: ArchiveEdit>(io: &mut A, limit: u64) -> Result<Vec<u64>, A::Error> {
    let mut offsets = Vec::new();
    if limit < 8 {
        return Ok(offsets);
    }
    let mut magic = [0; 8];
    io.read(0, &mut magic)?;
    proof! { assert(magic@ =~= io.image().bytes.take(8)); }
    let Some(thin) = header::format_of(&magic) else {
        return Ok(offsets);
    };
    let mut at = 8u64;
    proof_decl! { let ghost wanted = plan(io.image().bytes); }
    proof! { assert(wanted == members(io.image().bytes,at,limit,thin,ZERO_FIELDS@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 8 <= at <= limit, io.image().ready, io.image().bytes.len() == limit, io.fault() is None, io.image() == old(io).image(),
            header::format(old(io).image().bytes.take(8)) == Some(thin),
            through(old(io),io,at,thin,ZERO_FIELDS@),
            wanted == plan(old(io).image().bytes),
            wanted == layout::prepend(offsets@,members(io.image().bytes,at,limit,thin,ZERO_FIELDS@)),
            separated(offsets@), reserved(io.reserves(),offsets@.len()),
            forall|j:int| 0 <= j < offsets.len() ==> (#[trigger] offsets@[j]) + header::LENGTH <= at + header::DATE,
        decreases limit-at,
    ))]
    while at < limit {
        proof_decl! { let ghost start = *io; }
        if limit - at < header::LENGTH as u64 {
            return Err(io.malformed());
        }
        let mut raw = [0; header::LENGTH];
        io.read(at, &mut raw)?;
        let Some((_, next)) = layout::decode_at(&raw, at, limit, thin) else {
            return Err(io.malformed());
        };
        let prior_bytes = header::metadata(&raw);
        let blank = [b' '; 24];
        // GNU name tables may leave all three metadata fields blank.
        let change = !crate::bytes::equal(prior_bytes, ZERO_FIELDS)
            && !(crate::bytes::equal(header::unpad(header::name(&raw)), header::NAMES)
                && crate::bytes::equal(prior_bytes, &blank));
        proof_decl! { let ghost prior = offsets@; let ghost rest = members(io.image().bytes,next,limit,thin,ZERO_FIELDS@); }
        let position = at + header::DATE as u64;
        proof! {
            if forall|i:int| 0 <= i < 24 ==> #[trigger] prior_bytes@[i] == b' ' {
                assert(prior_bytes@ =~= blank@);
            }
            assert(change == edit(raw@,ZERO_FIELDS@));
        }
        if change {
            proof_decl! { let ghost earlier = io.reserves(); }
            let reservation = io.reserve(&mut offsets);
            proof! {
                assert(io.reserves().drop_last() =~= earlier);
                assert(io.reserves().len() == earlier.len() + 1);
                assert(io.reserves().last() == (offsets@.len(),reservation));
                assert(reserved(earlier,offsets@.len()));
                if reservation is Ok {
                    assert forall|j:int| 0 <= j < io.reserves().len() implies {
                        let call = #[trigger] io.reserves()[j];
                        call.0 == j && call.1 is Ok
                    } by {
                        if j < earlier.len() { assert(io.reserves()[j] == earlier[j]); }
                        else { assert(io.reserves()[j] == io.reserves().last()); }
                    }
                }
            }
            reservation?;
            proof! { assert(offsets.len() < A::capacity(&offsets)); }
            offsets.push(position);
        }
        proof! {
            assert(member(&start,io,at,Some(next),thin,ZERO_FIELDS@));
            if let Some(tail) = rest {
                if change {assert(prior+(seq![position]+tail) =~= offsets@+tail);}
            }
            assert forall|a:int,b:int| 0 <= a < b < offsets.len() implies
                (#[trigger] offsets@[a]) + header::LENGTH <= (#[trigger] offsets@[b]) by {
                assert(offsets@[a] == prior[a]);
                if b < prior.len() { assert(offsets@[b] == prior[b]); }
            }
            assert forall|j:int| 0 <= j < offsets.len() implies (#[trigger] offsets@[j]) + header::LENGTH <= next + header::DATE by {
                if j < prior.len() { assert(offsets@[j] == prior[j]); }
            }
        }
        at = next;
    }
    proof! { assert(offsets@ + Seq::<u64>::empty() =~= offsets@); }
    Ok(offsets)
}

verus! {
    // The first failed scan observation prevents every write. Otherwise
    // the original bytes determine all reservations and the ordered edits.
    pub(super) open spec fn applied<A:ArchiveEdit>(begin:&A,end:&A,r:Result<(),A::Error>) -> bool {
        let a = begin.image();
        let b = end.image();
        let limit = a.bytes.len() as u64;
        let edits = plan(a.bytes);
        &&& allocation_phase(end.reserves(),r)
        &&& edits matches Some(fields) ==> end.reserves().len() <= fields.len()
        &&& r is Ok ==> plan(b.bytes) == Some(Seq::empty())
        &&& match (end.fault(),edits) {
            (Some(e),_) => r == Err(e) && b.writes.len() == 0 && a.bytes == b.bytes,
            (None,None) => r == Err(A::invalid()) && b.writes.len() == 0 && a.bytes == b.bytes,
            (None,Some(offsets)) => {
                &&& reserved(end.reserves(),offsets.len()) && valid(offsets,limit) && separated(offsets)
                &&& finished(a.bytes,offsets,ZERO_FIELDS@,limit,b.writes,b.bytes,a.buffered,r)
                &&& a.descriptor is None ==> r is Ok
            }
        }
    }

    pub(super) open spec fn normalization<A:ArchiveEdit>(begin:&A,end:&A,r:Result<(),A::Error>) -> bool {
        &&& begin.image().bytes.len() <= u64::MAX && end.image().bytes.len() == begin.image().bytes.len()
        &&& end.image().ready && begin.image().descriptor == end.image().descriptor
        &&& begin.frame(end)
        &&& (r is Err && begin.gate(end,r)) || (applied(begin,end,r) &&
            exists|checked:&A| begin.gate(checked,Ok(())) && #[trigger] effects(checked,end))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).image().ready, old(io).fault() is None, old(io).image().writes.len() == 0,
        old(io).image().bytes.len() == limit, old(io).reserves().len() == 0,
    ensures effects(old(io),final(io)), applied(old(io),final(io),r), keeps(old(io),final(io)),
        final(io).image().ready, final(io).image().descriptor == old(io).image().descriptor,
))]
fn normalize<A: ArchiveEdit>(io: &mut A, limit: u64) -> Result<(), A::Error> {
    let offsets = collect(io, limit)?;
    proof_decl! { let ghost scan = *io; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant io.image().ready, io.image().descriptor == old(io).image().descriptor, io.fault() is None, separated(offsets@),
            scanned(old(io),&scan), edits(&scan,io),
            plan(old(io).image().bytes) == Some(offsets@), io.image().bytes.len() == limit,
            io.image().buffered == old(io).image().buffered,
            valid(offsets@,limit), old(io).image().bytes.len() == limit, reserved(io.reserves(),offsets@.len()),
            plan(io.image().bytes) == Some(offsets@.skip(iter.index())),
            success(io.image().writes,offsets@.take(iter.index()),ZERO_FIELDS@),
            io.image().bytes == normalized(old(io).image().bytes,offsets@.take(iter.index()),ZERO_FIELDS@),
            forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index())
                ==> #[trigger] io.image().bytes[p] == old(io).image().bytes[p],
    ))]
    for &pos in &offsets {
        proof_decl! { let ghost prior = *io; let ghost earlier = io.image().writes; }
        proof_decl! { let ghost input = io.image().bytes; }
        let result = io.write(pos, ZERO_FIELDS);
        proof! {
            if result is Ok {
                let pending = offsets@.skip(iter.index());
                normal_form::first_edit(input,8,limit,input.take(8) != header::MAGIC@,ZERO_FIELDS@,pending);
                assert(io.image().bytes.take(8) =~= input.take(8));
                assert(pending.drop_first() =~= offsets@.skip(iter.index()+1));
            }
            assert(io.image().writes.drop_last() =~= earlier);
            let op = io.image().writes.last();
            assert(prior.write_step(io,op.0,op.1,op.2));
            assert(offsets@.take(iter.index()+1).drop_last() =~= offsets@.take(iter.index()));
            assert forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index()+1)
                implies #[trigger] io.image().bytes[p] == old(io).image().bytes[p] by {
                assert(p < pos || p >= pos + ZERO_FIELDS.len());
            }
            assert(offsets@.take(iter.index()+1).last() == pos);
        }
        result?;
    }
    proof! {
        assert(offsets@.take(offsets.len() as int) =~= offsets@);
        assert(offsets@.skip(offsets.len() as int) =~= Seq::<u64>::empty());
        assert(plan(io.image().bytes) == Some(Seq::empty()));
        assert(applied(old(io),io,Ok(())));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const ZERO_FIELDS: &[u8; 24] = b"0           0     0     ";

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).image().ready, old(io).fault() is None, old(io).reserves().len() == 0,
        old(io).image().writes.len() == 0,
    ensures normalization(old(io),final(io),r),
))]
pub(super) fn normalize_checked<A: ArchiveEdit>(io: &mut A) -> Result<(), A::Error> {
    let limit = io.extent();
    io.check_mode()?;
    proof_decl! { let ghost admitted = *io; }
    let result = normalize(io, limit);
    proof! { assert(effects(&admitted,io)); }
    result
}

const _: () = {
    assert!(header::DATE + ZERO_FIELDS.len() == header::MODE);
};

#[test]
fn normalization_stops_at_the_first_scan_or_write_error() {
    const MEMBER: &[u8; 60] = b"member/         123         12    12    100644  0         `\n";
    struct Output {
        bytes: Vec<u8>,
        fail_read: Option<u64>,
        fail_reserve: Option<usize>,
        attempts: Vec<u64>,
    }
    impl ArchiveEdit for Output {
        type Error = &'static str;
        fn extent(&self) -> u64 {
            self.bytes.len() as u64
        }
        fn check_mode(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }
        fn read(&mut self, at: u64, into: &mut [u8]) -> Result<(), Self::Error> {
            if self.fail_read == Some(at) {
                return Err("reader");
            }
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&self.bytes[at..at + into.len()]);
            Ok(())
        }
        fn reserve(&mut self, offsets: &mut Vec<u64>) -> Result<(), Self::Error> {
            if self.fail_reserve == Some(offsets.len()) {
                return Err("reserve");
            }
            offsets.reserve(1);
            Ok(())
        }
        fn write(&mut self, offset: u64, value: &[u8]) -> Result<(), Self::Error> {
            self.attempts.push(offset);
            let at = usize::try_from(offset).unwrap();
            if self.attempts.len() == 2 {
                self.bytes[at] = value[0];
                return Err("partial write");
            }
            self.bytes[at..at + value.len()].copy_from_slice(value);
            Ok(())
        }
        fn malformed(&self) -> Self::Error {
            "bounds"
        }
    }

    let bytes = [b"!<arch>\n".as_slice(), MEMBER, MEMBER, MEMBER].concat();
    let mut expected = bytes.clone();
    let mut out = Output {
        bytes,
        fail_read: Some(128),
        fail_reserve: Some(1),
        attempts: Vec::new(),
    };
    assert_eq!(normalize_checked(&mut out), Err("reserve"));
    assert!(out.attempts.is_empty());
    assert_eq!(out.bytes, expected);
    out.fail_reserve = None;
    assert_eq!(normalize_checked(&mut out), Err("reader"));
    assert!(out.attempts.is_empty());
    assert_eq!(out.bytes, expected);
    out.fail_read = None;
    let last = out.bytes.pop().unwrap();
    assert_eq!(normalize_checked(&mut out), Err("bounds"));
    assert!(out.attempts.is_empty());
    assert_eq!(out.bytes, expected[..expected.len() - 1]);
    out.bytes.push(last);
    assert_eq!(normalize_checked(&mut out), Err("partial write"));
    expected[24..48].copy_from_slice(ZERO_FIELDS);
    expected[84] = ZERO_FIELDS[0];
    assert_eq!(out.bytes, expected);
    assert_eq!(out.attempts, [24, 84]);
}
