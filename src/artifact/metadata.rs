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
    pub(super) open spec fn normalized(bytes: Seq<u8>, offsets:Seq<u64>, value:Seq<u8>) -> Seq<u8>
        decreases offsets.len(),
    {
        if offsets.len() == 0 { bytes }
        else { overwrite(normalized(bytes,offsets.drop_last(),value),offsets.last() as int + header::DATE,value) }
    }

    pub(super) type Write<E> = (u64,Seq<u8>,Result<(),E>);

    pub(super) open spec fn valid(offsets:Seq<u64>, limit:u64) -> bool {
        forall|j:int| 0 <= j < offsets.len() ==> (#[trigger] offsets[j]) + header::MODE <= limit
    }

    pub(super) open spec fn separated(offsets:Seq<u64>) -> bool {
        forall|a:int,b:int| 0 <= a < b < offsets.len() ==>
            (#[trigger] offsets[a]) + header::LENGTH <= (#[trigger] offsets[b])
    }

    pub(super) open spec fn success<E>(writes:Seq<Write<E>>, offsets:Seq<u64>, value:Seq<u8>) -> bool
        decreases offsets.len(),
    {
        &&& writes.len() == offsets.len()
        &&& offsets.len() > 0 ==> writes.last() == ((offsets.last()+header::DATE) as u64,value,Ok(()))
            && success(writes.drop_last(),offsets.drop_last(),value)
    }

    pub(super) open spec fn outside(p:int, offsets:Seq<u64>, count:int) -> bool {
        !(exists|j:int| 0 <= j < count && #[trigger] offsets[j] + header::DATE <= p < offsets[j] + header::MODE)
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
                &&& writes.last() == ((offsets[n]+header::DATE) as u64,value,Err(e))
                &&& positioned_write(normalized(before,offsets.take(n),value),
                    (offsets[n]+header::DATE) as u64,value,after,buffered,Err(e))
            }
        }
        &&& forall|p:int| 0 <= p < limit && outside(p,offsets,offsets.len() as int)
            ==> #[trigger] after[p] == before[p]
    }
}

proof_trait! {
    trait ArchiveWrites {
        spec {
            spec fn bytes(&self) -> Seq<u8>;
            spec fn writes(&self) -> Seq<Write<Self::Error>>;
            spec fn buffered(&self) -> bool;
            spec fn memory(&self) -> bool;
            spec fn fault(&self) -> Option<Self::Error>;
            spec fn invalid() -> Self::Error;
        }
        type Error;
        fn write(&mut self, offset:u64, value:&[u8]) -> (r:Result<(),Self::Error>) {
            requires offset as int + value.len() <= old(self).bytes().len(),
            ensures final(self).writes() == old(self).writes().push((offset,value@,r)),
                final(self).buffered() == old(self).buffered(), final(self).memory() == old(self).memory(),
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

    pub(super) open spec fn edits_of(physical:Seq<layout::Member>, image:Seq<u8>, value:Seq<u8>) -> Seq<u64>
        decreases physical.len(),
    {
        if physical.len() == 0 { Seq::empty() } else {
            let at = physical.first().offset;
            let rest = edits_of(physical.drop_first(),image,value);
            if edit(image.subrange(at as int,at+header::LENGTH),value) {seq![at]+rest} else {rest}
        }
    }

    pub(super) open spec fn members(image:Seq<u8>, at:u64, limit:u64, thin:bool, value:Seq<u8>) -> Option<Seq<u64>> {
        match layout::members(image,at,limit,thin) {
            None => None, Some(log) => Some(edits_of(log,image,value)),
        }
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

    pub(super) open spec fn unchanged<A:ArchiveWrites + ?Sized>(a:&A, b:&A) -> bool {
        a.bytes() == b.bytes() && a.writes() == b.writes() && a.buffered() == b.buffered() && a.memory() == b.memory()
    }
}

proof_trait! {
    trait ArchiveInput: ArchiveWrites {
        spec {}
        fn magic(&mut self) -> (r:Result<[u8;8],Self::Error>) {
            requires old(self).fault() is None, old(self).bytes().len() >= 8,
            ensures unchanged(old(self),final(self)), final(self).fault() == match r {Err(e) => Some(e), Ok(_) => None},
                r matches Ok(raw) ==> raw@ == old(self).bytes().take(8),
        }
        fn read_header(&mut self, offset:u64) -> (r:Result<header::Raw,Self::Error>) {
            requires old(self).fault() is None, offset as int + header::LENGTH <= old(self).bytes().len(),
            ensures unchanged(old(self),final(self)), final(self).fault() == match r {Err(e) => Some(e), Ok(_) => None},
                r matches Ok(raw) ==> raw@ == old(self).bytes().subrange(offset as int,offset+header::LENGTH),
        }
        fn reserve(&mut self, offsets:&mut Vec<u64>) -> (r:Result<(),Self::Error>) {
            requires old(self).fault() is None,
            ensures unchanged(old(self),final(self)), final(self).fault() == match r {Err(e) => Some(e), Ok(_) => None},
                final(offsets)@ == old(offsets)@,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).fault() is None, old(io).bytes().len() == limit,
    ensures unchanged(old(io),final(io)), planned(plan(old(io).bytes(),limit,regular@,thin_magic@,value@),final(io).fault(),A::invalid(),r),
        r matches Ok(fields) ==> valid(fields@,limit) && separated(fields@),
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
        invariant 8 <= at <= limit, io.bytes().len() == limit, io.fault() is None, unchanged(io,old(io)),
            wanted == plan(old(io).bytes(),limit,regular@,thin_magic@,value@),
            wanted == layout::prepend(offsets@,members(io.bytes(),at,limit,thin,value@)),
            separated(offsets@),
            forall|j:int| 0 <= j < offsets.len() ==> (#[trigger] offsets@[j]) + header::LENGTH <= at,
        decreases limit-at,
    ))]
    while at < limit {
        let (raw, _physical, next) = layout::read_member!(io.read_header, at, limit, thin)?;
        let prior_bytes = header::metadata(&raw);
        let blank = [b' '; 24];
        // GNU name tables may leave all three metadata fields blank.
        let change = !crate::bytes::equal(prior_bytes, value)
            && !(crate::bytes::equal(header::unpad(header::name(&raw)), header::NAMES)
                && crate::bytes::equal(prior_bytes, &blank));
        proof_decl! { let ghost prior = offsets@; let ghost rest = members(io.bytes(),next,limit,thin,value@); }
        if change {
            io.reserve(&mut offsets)?;
            offsets.push(at);
        }
        proof! {
            normal_form::step(io.bytes(),at,limit,thin,value@,_physical.declared,_physical.table,next);
            if forall|i:int| 0 <= i < 24 ==> #[trigger] prior_bytes@[i] == b' ' {
                assert(prior_bytes@ =~= blank@);
            }
            assert(change == edit(raw@,value@));
            if let Some(tail) = rest {
                if change {assert(prior+(seq![at]+tail) =~= offsets@+tail);}
            }
            assert forall|a:int,b:int| 0 <= a < b < offsets.len() implies
                (#[trigger] offsets@[a]) + header::LENGTH <= (#[trigger] offsets@[b]) by {
                assert(offsets@[a] == prior[a]);
                if b < prior.len() { assert(offsets@[b] == prior[b]); }
            }
            assert forall|j:int| 0 <= j < offsets.len() implies (#[trigger] offsets@[j]) + header::LENGTH <= next by {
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
    requires old(io).fault() is None, old(io).writes().len() == 0, old(io).bytes().len() == limit,
    ensures applied(old(io).bytes(),limit,regular@,thin@,value@,final(io).fault(),final(io).writes(),final(io).bytes(),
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
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant io.fault() is None, separated(offsets@),
            plan(old(io).bytes(),limit,regular@,thin@,value@) == Some(offsets@), io.bytes().len() == limit,
            io.buffered() == old(io).buffered(), io.memory() == old(io).memory(),
            valid(offsets@,limit), old(io).bytes().len() == limit,
            plan(io.bytes(),limit,regular@,thin@,value@) == Some(offsets@.skip(iter.index())),
            success(io.writes(),offsets@.take(iter.index()),value@),
            io.bytes() == normalized(old(io).bytes(),offsets@.take(iter.index()),value@),
            forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index())
                ==> #[trigger] io.bytes()[p] == old(io).bytes()[p],
    ))]
    for &offset in &offsets {
        let pos = offset + header::DATE as u64;
        proof_decl! { let ghost earlier = io.writes(); }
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
            assert(offsets@.take(iter.index()+1).drop_last() =~= offsets@.take(iter.index()));
            assert forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index()+1)
                implies #[trigger] io.bytes()[p] == old(io).bytes()[p] by {
                assert(p < pos || p >= pos + value.len());
            }
            assert(offsets@.take(iter.index()+1).last() == offset);
        }
        result?;
    }
    proof! { assert(offsets@.take(offsets.len() as int) =~= offsets@); }
    Ok(())
}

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
