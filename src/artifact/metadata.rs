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
    trait ArchiveWrites {
        spec {
            spec fn frame(&self, end:&Self) -> bool;
            spec fn write_step(&self, end:&Self, at:u64, bytes:Seq<u8>, r:Result<(),Self::Error>) -> bool;
            spec fn read_step(&self, end:&Self, at:u64, len:nat, r:Result<(),Self::Error>) -> bool;
            spec fn reserve_step(&self, end:&Self, r:Result<(),Self::Error>) -> bool;
            spec fn ready(&self) -> bool;
            spec fn descriptor(&self) -> Option<(u32,int,int,bool)>;
            spec fn bytes(&self) -> Seq<u8>;
            spec fn reserves(&self) -> Seq<Reservation<Self::Error>>;
            spec fn writes(&self) -> Seq<Write<Self::Error>>;
            spec fn buffered(&self) -> bool;
            spec fn memory(&self) -> bool;
            spec fn fault(&self) -> Option<Self::Error>;
            spec fn invalid() -> Self::Error;
        }
        type Error;
        fn write(&mut self, offset:u64, value:&[u8]) -> (r:Result<(),Self::Error>) {
            requires old(self).ready(), offset as int + value.len() <= old(self).bytes().len(),
            ensures old(self).write_step(final(self),offset,value@,r),
                forall|begin:&Self| begin.frame(old(self)) ==> #[trigger] begin.frame(final(self)),
                final(self).ready(), final(self).descriptor() == old(self).descriptor(), final(self).writes() == old(self).writes().push((offset,value@,r)),
                final(self).buffered() == old(self).buffered(), final(self).memory() == old(self).memory(),
                final(self).reserves() == old(self).reserves(),
                final(self).fault() == old(self).fault(), old(self).memory() ==> r is Ok,
                positioned_write(old(self).bytes(),offset,value@,final(self).bytes(),old(self).buffered(),r),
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
    pub(super) open spec fn plan(image:Seq<u8>, limit:u64, regular:Seq<u8>, thin:Seq<u8>, value:Seq<u8>) -> Option<Seq<u64>> {
        let magic = image.take(8);
        if limit < 8 || (magic != regular && magic != thin) {Some(Seq::empty())}
        else { members(image,8,limit,magic != regular,value) }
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

    // Extend the descriptor history of every earlier operation on this artifact.
    pub(super) open spec fn keeps<A:ArchiveWrites + ?Sized>(start:&A, end:&A) -> bool {
        forall|entry:&A| entry.frame(start) ==> #[trigger] entry.frame(end)
    }

    pub(super) open spec fn status<A:ArchiveWrites + ?Sized>(end:&A) -> Result<(),A::Error> {
        match end.fault() {Some(e) => Err(e), None => Ok(())}
    }

    // A complete member consumes one header and reserves one slot iff edited.
    // None is a terminal observation, including EOF or a malformed short tail.
    pub(super) open spec fn member<A:ArchiveWrites>(begin:&A, end:&A, at:u64, next:Option<u64>, thin:bool, value:Seq<u8>) -> bool {
        let limit = begin.bytes().len() as u64;
        let n = header::LENGTH as nat;
        let r = status(end);
        if !layout::wants_header(at,limit) { next is None && begin == end }
        else {
            let raw = begin.bytes().subrange(at as int,at + n);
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

    pub(super) open spec fn through<A:ArchiveWrites>(begin:&A, end:&A, at:u64, thin:bool, value:Seq<u8>) -> bool
        decreases at,
    {
        &&& keeps(begin,end)
        &&& end.fault() is None
        &&& if at == 8 { begin.read_step(end,0,8,Ok(())) }
        else { exists|prev:&A,pos:u64| pos < at && #[trigger] member(prev,end,pos,Some(at),thin,value)
            && through(begin,prev,pos,thin,value) }
    }

    pub(super) open spec fn scanned<A:ArchiveWrites>(begin:&A, end:&A, regular:Seq<u8>, thin:Seq<u8>, value:Seq<u8>) -> bool {
        let magic = begin.bytes().take(8);
        &&& keeps(begin,end)
        &&& if begin.bytes().len() < 8 { begin == end }
        else {
            ||| (status(end) is Err || (magic != regular && magic != thin)) && begin.read_step(end,0,8,status(end))
            ||| (magic == regular || magic == thin) && exists|prev:&A,at:u64,external:bool|
                #[trigger] through(begin,prev,at,external,value) && external == (magic != regular)
                && member(prev,end,at,None,external,value)
        }
    }

    pub(super) open spec fn edits<A:ArchiveWrites>(begin:&A, end:&A) -> bool
        decreases end.writes().len(),
    {
        &&& keeps(begin,end)
        &&& if end.writes().len() == 0 { begin == end }
        else {
            let op = end.writes().last();
            exists|prev:&A| #[trigger] prev.write_step(end,op.0,op.1,op.2)
                && end.writes() == prev.writes().push(op)
                && positioned_write(prev.bytes(),op.0,op.1,end.bytes(),prev.buffered(),op.2)
                && edits(begin,prev)
        }
    }

    // The actual descriptor and allocator endpoints of adjacent calls coincide.
    // One scan ends before the first edit. Either phase can end on a failure.
    pub(super) open spec fn effects<A:ArchiveWrites>(begin:&A, end:&A, regular:Seq<u8>, thin:Seq<u8>, value:Seq<u8>) -> bool {
        exists|scan:&A| #[trigger] scanned(begin,scan,regular,thin,value) && edits(scan,end)
    }

    pub(super) open spec fn unchanged<A:ArchiveWrites + ?Sized>(a:&A, b:&A) -> bool {
        a.bytes() == b.bytes() && a.writes() == b.writes() && a.buffered() == b.buffered() && a.memory() == b.memory()
            && a.ready() == b.ready() && a.descriptor() == b.descriptor()
    }
}

proof_trait! {
    trait ArchiveInput: ArchiveWrites {
        spec { spec fn capacity(offsets:&Vec<u64>) -> usize; }
        fn magic(&mut self) -> (r:Result<[u8;8],Self::Error>) {
            requires old(self).ready(), old(self).fault() is None, old(self).bytes().len() >= 8,
            ensures old(self).read_step(final(self),0,8,status(final(self))), keeps(old(self),final(self)),
                unchanged(old(self),final(self)), final(self).fault() == match r {Err(e) => Some(e), Ok(_) => None},
                final(self).reserves() == old(self).reserves(),
                r matches Ok(raw) ==> raw@ == old(self).bytes().take(8),
        }
        fn read_header(&mut self, offset:u64) -> (r:Result<header::Raw,Self::Error>) {
            requires old(self).ready(), old(self).fault() is None, offset as int + header::LENGTH <= old(self).bytes().len(),
            ensures old(self).read_step(final(self),offset,header::LENGTH as nat,status(final(self))), keeps(old(self),final(self)),
                unchanged(old(self),final(self)), final(self).fault() == match r {Err(e) => Some(e), Ok(_) => None},
                final(self).reserves() == old(self).reserves(),
                r matches Ok(raw) ==> raw@ == old(self).bytes().subrange(offset as int,offset+header::LENGTH),
        }
        fn reserve(&mut self, offsets:&mut Vec<u64>) -> (r:Result<(),Self::Error>) {
            requires old(self).fault() is None, old(self).reserves().len() == old(offsets).len(),
            ensures old(self).reserve_step(final(self),r), keeps(old(self),final(self)),
                unchanged(old(self),final(self)), final(self).fault() == match r {Err(e) => Some(e), Ok(_) => None},
                final(offsets)@ == old(offsets)@,
                final(self).reserves() == old(self).reserves().push((old(offsets).len() as nat,r)),
                r is Ok ==> final(offsets).len() < Self::capacity(final(offsets)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), old(io).fault() is None, old(io).bytes().len() == limit, old(io).reserves().len() == 0,
    ensures scanned(old(io),final(io),regular@,thin_magic@,value@),
        unchanged(old(io),final(io)), allocation_phase(final(io).reserves(),match r { Ok(_) => Ok(()), Err(e) => Err(e) }),
        planned(plan(old(io).bytes(),limit,regular@,thin_magic@,value@),final(io).fault(),A::invalid(),r),
        plan(old(io).bytes(),limit,regular@,thin_magic@,value@) matches Some(edits)
            ==> final(io).reserves().len() <= edits.len(),
        r matches Ok(fields) ==> valid(fields@,limit) && separated(fields@) && reserved(final(io).reserves(),fields@.len()),
))]
fn collect<A: ArchiveInput>(
    io: &mut A,
    limit: u64,
    regular: &[u8; 8],
    thin_magic: &[u8; 8],
    value: &[u8; 24],
) -> Result<Vec<u64>, A::Error> {
    let mut offsets = Vec::new();
    if limit < 8 {
        return Ok(offsets);
    }
    let magic = io.magic()?;
    let thin = if crate::bytes::equal(&magic, regular) {
        false
    } else if crate::bytes::equal(&magic, thin_magic) {
        true
    } else {
        return Ok(offsets);
    };
    let mut at = 8u64;
    proof_decl! { let ghost wanted = plan(io.bytes(),limit,regular@,thin_magic@,value@); }
    proof! { assert(wanted == members(io.bytes(),at,limit,thin,value@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 8 <= at <= limit, io.ready(), io.bytes().len() == limit, io.fault() is None, unchanged(io,old(io)),
            thin == (old(io).bytes().take(8) != regular@), thin ==> old(io).bytes().take(8) == thin_magic@,
            through(old(io),io,at,thin,value@),
            wanted == plan(old(io).bytes(),limit,regular@,thin_magic@,value@),
            wanted == layout::prepend(offsets@,members(io.bytes(),at,limit,thin,value@)),
            separated(offsets@), reserved(io.reserves(),offsets@.len()),
            forall|j:int| 0 <= j < offsets.len() ==> (#[trigger] offsets@[j]) + header::LENGTH <= at + header::DATE,
        decreases limit-at,
    ))]
    while at < limit {
        proof_decl! { let ghost start = *io; }
        let (raw, _physical, next) = layout::read_member!(io.read_header, at, limit, thin)?;
        let prior_bytes = header::metadata(&raw);
        let blank = [b' '; 24];
        // GNU name tables may leave all three metadata fields blank.
        let change = !crate::bytes::equal(prior_bytes, value)
            && !(crate::bytes::equal(header::unpad(header::name(&raw)), header::NAMES)
                && crate::bytes::equal(prior_bytes, &blank));
        proof_decl! { let ghost prior = offsets@; let ghost rest = members(io.bytes(),next,limit,thin,value@); }
        let position = at + header::DATE as u64;
        proof! {
            if forall|i:int| 0 <= i < 24 ==> #[trigger] prior_bytes@[i] == b' ' {
                assert(prior_bytes@ =~= blank@);
            }
            assert(change == edit(raw@,value@));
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
            assert(member(&start,io,at,Some(next),thin,value@));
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
    pub(super) open spec fn applied<E>(before:Seq<u8>, limit:u64, regular:Seq<u8>, thin:Seq<u8>, value:Seq<u8>,
        fault:Option<E>, writes:Seq<Write<E>>, after:Seq<u8>, buffered:bool, memory:bool, invalid:E, r:Result<(),E>) -> bool {
        match fault {
            Some(e) => r == Err(e) && writes.len() == 0 && after == before,
            None => match plan(before,limit,regular,thin,value) {
                None => r == Err(invalid) && writes.len() == 0 && after == before,
                Some(offsets) => valid(offsets,limit) && separated(offsets)
                    && finished(before,offsets,value,limit,writes,after,buffered,r)
                    && (memory ==> r is Ok),
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), old(io).fault() is None, old(io).writes().len() == 0, old(io).bytes().len() == limit,
        old(io).reserves().len() == 0,
    ensures effects(old(io),final(io),regular@,thin@,value@),
        keeps(old(io),final(io)),
        final(io).ready(), final(io).descriptor() == old(io).descriptor(),
        allocation_phase(final(io).reserves(),r),
        match plan(old(io).bytes(),limit,regular@,thin@,value@) {
            Some(edits) => final(io).reserves().len() <= edits.len()
                && (final(io).fault() is None ==> reserved(final(io).reserves(),edits.len())),
            None => true,
        },
        applied(old(io).bytes(),limit,regular@,thin@,value@,final(io).fault(),final(io).writes(),final(io).bytes(),
        old(io).buffered(),old(io).memory(),A::invalid(),r),
        r is Ok ==> plan(final(io).bytes(),limit,regular@,thin@,value@) == Some(Seq::empty()),
))]
pub(super) fn normalize<A: ArchiveInput>(
    io: &mut A,
    limit: u64,
    regular: &[u8; 8],
    thin: &[u8; 8],
    value: &[u8; 24],
) -> Result<(), A::Error> {
    let offsets = collect(io, limit, regular, thin, value)?;
    proof_decl! { let ghost scan = *io; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant io.ready(), io.descriptor() == old(io).descriptor(), io.fault() is None, separated(offsets@),
            scanned(old(io),&scan,regular@,thin@,value@), edits(&scan,io),
            plan(old(io).bytes(),limit,regular@,thin@,value@) == Some(offsets@), io.bytes().len() == limit,
            io.buffered() == old(io).buffered(), io.memory() == old(io).memory(),
            valid(offsets@,limit), old(io).bytes().len() == limit, reserved(io.reserves(),offsets@.len()),
            plan(io.bytes(),limit,regular@,thin@,value@) == Some(offsets@.skip(iter.index())),
            success(io.writes(),offsets@.take(iter.index()),value@),
            io.bytes() == normalized(old(io).bytes(),offsets@.take(iter.index()),value@),
            forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index())
                ==> #[trigger] io.bytes()[p] == old(io).bytes()[p],
    ))]
    for &pos in &offsets {
        proof_decl! { let ghost prior = *io; let ghost earlier = io.writes(); }
        proof_decl! { let ghost input = io.bytes(); }
        let result = io.write(pos, value);
        proof! {
            if result is Ok {
                let pending = offsets@.skip(iter.index());
                normal_form::first_edit(input,8,limit,input.take(8) != regular@,value@,pending);
                assert(io.bytes().take(8) =~= input.take(8));
                assert(pending.drop_first() =~= offsets@.skip(iter.index()+1));
            }
            assert(io.writes().drop_last() =~= earlier);
            let op = io.writes().last();
            assert(prior.write_step(io,op.0,op.1,op.2));
            assert(offsets@.take(iter.index()+1).drop_last() =~= offsets@.take(iter.index()));
            assert forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index()+1)
                implies #[trigger] io.bytes()[p] == old(io).bytes()[p] by {
                assert(p < pos || p >= pos + value.len());
            }
            assert(offsets@.take(iter.index()+1).last() == pos);
        }
        result?;
    }
    proof! { assert(offsets@.take(offsets.len() as int) =~= offsets@); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const ZERO_FIELDS: &[u8; 24] = b"0           0     0     ";

proof_trait! {
    trait ArchiveEdit: ArchiveInput {
        spec { spec fn gate(&self, end:&Self, r:Result<(),Self::Error>) -> bool; }

        fn check_mode(&mut self) -> (r:Result<(),Self::Error>) {
            ensures old(self).gate(final(self),r), old(self).frame(final(self)),
                keeps(old(self),final(self)),
                unchanged(old(self),final(self)), final(self).ready() == old(self).ready(),
                final(self).fault() == old(self).fault(), final(self).reserves() == old(self).reserves(),
        }
        fn extent(&self) -> (r:u64) {
            requires self.ready(),
            ensures r == self.bytes().len(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), old(io).fault() is None, old(io).reserves().len() == 0,
        old(io).writes().len() == 0,
    ensures final(io).ready(), final(io).descriptor() == old(io).descriptor(),
        old(io).bytes().len() <= u64::MAX, final(io).bytes().len() == old(io).bytes().len(),
        old(io).frame(final(io)),
        (r is Err && old(io).gate(final(io),r)) ||
            (exists|checked:&A| old(io).gate(checked,Ok(())) &&
                #[trigger] effects(checked,final(io),header::MAGIC@,header::THIN_MAGIC@,ZERO_FIELDS@)) &&
            allocation_phase(final(io).reserves(),r) &&
            (match plan(old(io).bytes(),old(io).bytes().len() as u64,header::MAGIC@,header::THIN_MAGIC@,ZERO_FIELDS@) {
                Some(edits) => final(io).reserves().len() <= edits.len()
                    && (final(io).fault() is None ==> reserved(final(io).reserves(),edits.len())),
                None => true,
            }) &&
            applied(old(io).bytes(),old(io).bytes().len() as u64,header::MAGIC@,header::THIN_MAGIC@,ZERO_FIELDS@,
                final(io).fault(),final(io).writes(),final(io).bytes(),old(io).buffered(),old(io).memory(),A::invalid(),r) &&
            (r is Ok ==> plan(final(io).bytes(),old(io).bytes().len() as u64,header::MAGIC@,header::THIN_MAGIC@,ZERO_FIELDS@)
                == Some(Seq::empty())),
))]
pub(super) fn normalize_checked<A: ArchiveEdit>(io: &mut A) -> Result<(), A::Error> {
    let limit = io.extent();
    io.check_mode()?;
    proof_decl! { let ghost admitted = *io; }
    let result = normalize(io, limit, &header::MAGIC, &header::THIN_MAGIC, ZERO_FIELDS);
    proof! { assert(effects(&admitted,io,header::MAGIC@,header::THIN_MAGIC@,ZERO_FIELDS@)); }
    result
}

const _: () = {
    assert!(header::DATE + ZERO_FIELDS.len() == header::MODE);
};

#[test]
fn malformed_tail_prevents_writes_and_a_partial_write_stops_the_plan() {
    const FIELD: &[u8; 24] = b"0           0     0     ";
    const MEMBER: &[u8; 60] = b"member/         123         12    12    100644  0         `\n";
    struct Output {
        bytes: Vec<u8>,
        attempts: Vec<u64>,
    }
    impl ArchiveInput for Output {
        fn magic(&mut self) -> Result<[u8; 8], Self::Error> {
            Ok(self.bytes[..8].try_into().unwrap())
        }
        fn read_header(&mut self, at: u64) -> Result<header::Raw, Self::Error> {
            let at = usize::try_from(at).unwrap();
            Ok(self.bytes[at..at + header::LENGTH].try_into().unwrap())
        }
        fn reserve(&mut self, offsets: &mut Vec<u64>) -> Result<(), Self::Error> {
            offsets.reserve(1);
            Ok(())
        }
    }
    impl ArchiveWrites for Output {
        type Error = &'static str;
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
        attempts: Vec::new(),
    };
    let limit = out.bytes.len() as u64;
    let last = out.bytes.pop().unwrap();
    assert_eq!(
        normalize(&mut out, limit - 1, b"!<arch>\n", b"!<thin>\n", FIELD),
        Err("bounds")
    );
    assert!(out.attempts.is_empty());
    assert_eq!(out.bytes, expected[..expected.len() - 1]);
    out.bytes.push(last);
    assert_eq!(
        normalize(&mut out, limit, b"!<arch>\n", b"!<thin>\n", FIELD),
        Err("partial write")
    );
    expected[24..48].copy_from_slice(FIELD);
    expected[84] = FIELD[0];
    assert_eq!(out.bytes, expected);
    assert_eq!(out.attempts, [24, 84]);
}
