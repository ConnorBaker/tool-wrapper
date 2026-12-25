//! Validate physical archive metadata fields before applying positioned edits.

#[cfg(not(verus_keep_ghost))]
use crate::archive::{header, layout};
#[cfg(verus_keep_ghost)]
use crate::{
    archive_metadata::{Reservation, Slots, malformed, reservation_error},
    elf_exact_read::Allocator,
    file_bytes::overwrite,
    header, layout,
    native_artifact::{self as native, Artifact, Error, Kernel},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use {
    super::Artifact,
    std::{io::Error, vec::Vec as Slots},
};

#[cfg(verus_keep_ghost)]
#[path = "../../proof/archive/archive_normal_form.rs"]
mod normal_form;

verus! {
    // Plan entries are the absolute starts of the fields passed to the writer.
    pub(super) open spec fn normalized(bytes: Seq<u8>, offsets:Seq<u64>, value:Seq<u8>) -> Seq<u8>
        decreases offsets.len(),
    {
        if offsets.len() == 0 { bytes }
        else { overwrite(normalized(bytes,offsets.drop_last(),value),offsets.last() as int,value) }
    }

    pub(super) open spec fn valid(offsets:Seq<u64>, limit:u64) -> bool {
        forall|j:int| 0 <= j < offsets.len() ==> (#[trigger] offsets[j]) + (header::MODE - header::DATE) <= limit
    }

    pub(super) open spec fn separated(offsets:Seq<u64>) -> bool {
        forall|a:int,b:int| 0 <= a < b < offsets.len() ==>
            (#[trigger] offsets[a]) + header::LENGTH <= (#[trigger] offsets[b])
    }

    pub(super) open spec fn outside(p:int, offsets:Seq<u64>, count:int) -> bool {
        !(exists|j:int| 0 <= j < count && #[trigger] offsets[j] <= p < offsets[j] + (header::MODE - header::DATE))
    }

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

    pub(super) open spec fn reserved(n:nat) -> Seq<Reservation> {
        Seq::new(n,|i:int| (i as nat,1usize,Ok(())))
    }

    // Stack reads and fixed-width writes share this descriptor for the whole operation.
    pub(super) open spec fn frame<K:Kernel,A:Allocator>(begin:&Artifact<K,A>,end:&Artifact<K,A>) -> bool {
        &&& end.ready() && begin.size == end.size && begin.descriptor() == end.descriptor()
        &&& begin.buffered() == end.buffered() && begin.file.allocator == end.file.allocator && begin.file.retained(&end.file)
    }

    pub(super) open spec fn available<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>, calls:Seq<Reservation>) -> bool {
        &&& native::readable(begin.file.kernel,end.file.kernel)
        &&& native::writable(begin.file.kernel,end.file.kernel)
        &&& forall|i:int| 0 <= i < calls.len() ==> (#[trigger] calls[i]).2 is Ok
    }

    pub(super) open spec fn read<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>,
        at:u64, len:nat, r:Result<(),Error>) -> bool {
        begin.size == end.size && exists|bytes:Seq<u8>| bytes.len() == len &&
            #[trigger] begin.file.exact_read(&end.file,at,bytes,r)
    }

    // A complete member consumes one header and reserves one slot iff edited.
    // None terminates the scan at EOF, a malformed member or a failed operation.
    pub(super) open spec fn member<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>,
        at:u64, next:Option<u64>, thin:bool, n:nat, calls:Seq<Reservation>, r:Result<(),Error>) -> bool {
        let len = header::LENGTH as nat;
        if !layout::wants_header(at,begin.size) {
            next is None && begin == end && calls == reserved(n)
                && r == if at == begin.size { Ok(()) } else { Err(Error::Malformed) }
        } else {
            let raw = begin.image().subrange(at as int,at + len);
            ||| next is None && r is Err && calls == reserved(n) && read(begin,end,at,len,r)
            ||| read(begin,end,at,len,Ok(())) && match layout::decoded_at(raw,at,begin.size,thin) {
                None => next is None && r == Err(Error::Malformed) && calls == reserved(n),
                Some((_,pos)) if edit(raw,ZERO_FIELDS@) =>
                    next == (if r is Ok {Some(pos)} else {None}) && calls == reserved(n).push((n,1usize,r))
                    && (r matches Err(e) ==> e is ArchiveReservation),
                Some((_,pos)) => next == Some(pos) && r is Ok && calls == reserved(n),
            }
        }
    }

    pub(super) open spec fn through<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>, at:u64, thin:bool, n:nat) -> bool
        decreases at,
    {
        if at == 8 { n == 0 && read(begin,end,0,8,Ok(())) }
        else { exists|prev:&Artifact<K,A>,pos:u64,m:nat| pos < at &&
            #[trigger] member(prev,end,pos,Some(at),thin,m,reserved(n),Ok(())) && through(begin,prev,pos,thin,m) }
    }

    pub(super) open spec fn scanned<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>, calls:Seq<Reservation>, r:Result<(),Error>) -> bool {
        let format = header::format(begin.image().take(8));
        if begin.size < 8 { begin == end && calls.len() == 0 && r is Ok }
        else {
            ||| (r is Err || format is None) && calls.len() == 0 && read(begin,end,0,8,r)
            ||| format matches Some(thin) && exists|prev:&Artifact<K,A>,at:u64,n:nat|
                #[trigger] through(begin,prev,at,thin,n) && member(prev,end,at,None,thin,n,calls,r)
        }
    }

    pub(super) open spec fn scan_result<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>, calls:Seq<Reservation>, r:Result<(),Error>) -> bool {
        let wanted = plan(begin.image());
        &&& begin.image() == end.image() && scanned(begin,end,calls,r)
        &&& r == Err(Error::Malformed) ==> wanted is None
        &&& available(begin,end,calls) ==> r == if wanted is Some { Ok(()) } else { Err(Error::Malformed) }
        &&& wanted matches Some(fields) ==> calls.len() <= fields.len()
        &&& if r matches Err(Error::ArchiveReservation(_)) {
            calls.len() > 0 && calls == reserved((calls.len()-1) as nat).push(((calls.len()-1) as nat,1usize,r))
        } else { calls == reserved(calls.len()) }
    }
}

#[cfg(not(verus_keep_ghost))]
fn malformed() -> Error {
    Error::other("the output is a malformed ar archive")
}

#[cfg(not(verus_keep_ghost))]
fn reservation_error(e: std::collections::TryReserveError) -> Error {
    Error::other(e)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), old(io).size == limit, old(alloc).calls().len() == 0,
    ensures scan_result(old(io),final(io),final(alloc).calls(),match r { Ok(_) => Ok(()), Err(e) => Err(e) }),
        frame(old(io),final(io)),
        r matches Ok(fields) ==> plan(old(io).image()) == Some(fields@) &&
            valid(fields@,limit) && separated(fields@) && final(alloc).calls() == reserved(fields@.len()),
))]
fn collect<
    #[cfg(verus_keep_ghost)] K: Kernel,
    #[cfg(verus_keep_ghost)] A: Allocator,
    #[cfg(verus_keep_ghost)] B: Slots,
>(
    #[cfg(verus_keep_ghost)] alloc: &mut B,
    io: &mut artifact!(),
    limit: u64,
) -> Result<Vec<u64>, Error> {
    let mut offsets = Vec::new();
    proof! { assert(alloc.calls() =~= reserved(0)); }
    if limit < 8 {
        return Ok(offsets);
    }
    let mut magic = [0; 8];
    io.read_exact(0, &mut magic)?;
    proof! { assert(magic@ =~= io.image().take(8)); }
    let Some(thin) = header::format_of(&magic) else {
        return Ok(offsets);
    };
    let mut at = 8u64;
    proof_decl! { let ghost wanted = plan(io.image()); }
    proof! { assert(wanted == members(io.image(),at,limit,thin,ZERO_FIELDS@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 8 <= at <= limit == old(io).size, frame(old(io),io), io.image() == old(io).image(),
            header::format(old(io).image().take(8)) == Some(thin),
            through(old(io),io,at,thin,offsets@.len()),
            wanted == plan(old(io).image()),
            wanted == layout::prepend(offsets@,members(io.image(),at,limit,thin,ZERO_FIELDS@)),
            separated(offsets@), alloc.calls() == reserved(offsets@.len()),
            forall|j:int| 0 <= j < offsets.len() ==> (#[trigger] offsets@[j]) + header::LENGTH <= at + header::DATE,
        decreases limit-at,
    ))]
    while at < limit {
        proof_decl! { let ghost start = *io; }
        if limit - at < header::LENGTH as u64 {
            return Err(malformed());
        }
        let mut raw = [0; header::LENGTH];
        io.read_exact(at, &mut raw)?;
        let Some((_, next)) = layout::decode_at(&raw, at, limit, thin) else {
            return Err(malformed());
        };
        let prior_bytes = header::metadata(&raw);
        let blank = [b' '; 24];
        // GNU name tables may leave all three metadata fields blank.
        let change = !crate::bytes::equal(prior_bytes, ZERO_FIELDS)
            && !(crate::bytes::equal(header::unpad(header::name(&raw)), header::NAMES)
                && crate::bytes::equal(prior_bytes, &blank));
        proof_decl! { let ghost prior = offsets@; let ghost rest = members(io.image(),next,limit,thin,ZERO_FIELDS@); }
        let position = at + header::DATE as u64;
        proof! {
            if forall|i:int| 0 <= i < 24 ==> #[trigger] prior_bytes@[i] == b' ' {
                assert(prior_bytes@ =~= blank@);
            }
            assert(change == edit(raw@,ZERO_FIELDS@));
        }
        if change {
            let result =
                with_actor!(alloc, Slots::try_reserve(&mut offsets, 1)).map_err(reservation_error);
            proof! { assert(alloc.calls()[prior.len() as int] == (prior.len(),1usize,result)); }
            result?;
            proof! {
                let n = prior.len();
                assert(reserved(n+1) =~= reserved(n).push((n,1usize,Ok(()))));
                assert(offsets.len() < B::capacity(&offsets));
            }
            offsets.push(position);
        }
        proof! {
            assert(member(&start,io,at,Some(next),thin,prior.len(),reserved(offsets@.len()),Ok(())));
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const ZERO_FIELDS: &[u8; 24] = b"0           0     0     ";

verus! {
    // Match successful writes directly against the plan. A failed write has
    // exactly one additional attempt, with the normal positioned-write law.
    pub(super) open spec fn applied<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>, fields:Seq<u64>) -> bool
        decreases fields.len(),
    {
        &&& end.image() == normalized(begin.image(),fields,ZERO_FIELDS@)
        &&& if fields.len() == 0 { begin == end } else {
            exists|prev:&Artifact<K,A>| #[trigger] prev.written(end,fields.last(),ZERO_FIELDS@,Ok(()))
                && applied(begin,prev,fields.drop_last())
        }
    }

    pub(super) open spec fn finished<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>, fields:Seq<u64>, r:Result<(),Error>) -> bool {
        &&& valid(fields,begin.size) && separated(fields)
        &&& if r is Ok {
            applied(begin,end,fields) && plan(end.image()) == Some(Seq::empty())
        } else {
            exists|i:int,prev:&Artifact<K,A>| 0 <= i < fields.len() &&
                #[trigger] prev.written(end,fields[i],ZERO_FIELDS@,r) && applied(begin,prev,fields.take(i))
        }
        &&& forall|p:int| 0 <= p < begin.size && outside(p,fields,fields.len() as int)
            ==> #[trigger] end.image()[p] == begin.image()[p]
    }

    pub open(crate) spec fn normalization<K:Kernel,A:Allocator>(begin:&Artifact<K,A>, end:&Artifact<K,A>, calls:Seq<Reservation>, r:Result<(),Error>) -> bool {
        let wanted = plan(begin.image());
        &&& frame(begin,end)
        &&& available(begin,end,calls) ==> r == if wanted is Some { Ok(()) } else { Err(Error::Malformed) }
        &&& r == Err(Error::Malformed) ==> wanted is None
        &&& r matches Err(Error::ArchiveReservation(_)) ==> calls.len() > 0 && calls.last().2 == r
        &&& (r is Err && calls.len() == 0 && begin.file.mode_checked(&end.file,r) && begin.image() == end.image())
            || exists|checked:&Artifact<K,A>| #[trigger] begin.file.mode_checked(&checked.file,Ok(())) &&
                checked.image() == begin.image() && checked.size == begin.size && (
                    (r is Err && scan_result(checked,end,calls,r)) ||
                    (wanted matches Some(fields) && calls == reserved(fields.len()) && exists|scan:&Artifact<K,A>|
                        #[trigger] scan_result(checked,scan,calls,Ok(())) && finished(scan,end,fields,r)))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), plan(old(io).image()) == Some(offsets@),
        valid(offsets@,old(io).size), separated(offsets@),
    ensures finished(old(io),final(io),offsets@,r), frame(old(io),final(io)),
        native::writable(old(io).file.kernel,final(io).file.kernel) ==> r is Ok,
        r matches Err(e) ==> e is Os || e is Append || e is WriteZero,
))]
fn apply<#[cfg(verus_keep_ghost)] K: Kernel, #[cfg(verus_keep_ghost)] A: Allocator>(
    io: &mut artifact!(),
    offsets: Vec<u64>,
) -> Result<(), Error> {
    proof_decl! { let ghost limit = io.size; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant frame(old(io),io), limit == old(io).size,
            old(io).ready(), valid(offsets@,limit), separated(offsets@), plan(old(io).image()) == Some(offsets@),
            plan(io.image()) == Some(offsets@.skip(iter.index())),
            applied(old(io),io,offsets@.take(iter.index())),
            forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index())
                ==> #[trigger] io.image()[p] == old(io).image()[p],
    ))]
    for &pos in &offsets {
        proof_decl! { let ghost prior = *io; let ghost input = io.image(); }
        let result = io.write(pos, ZERO_FIELDS);
        proof! {
            if result is Ok {
                let pending = offsets@.skip(iter.index());
                normal_form::first_edit(input,8,limit,input.take(8) != header::MAGIC@,ZERO_FIELDS@,pending);
                assert(io.image().take(8) =~= input.take(8));
                assert(pending.drop_first() =~= offsets@.skip(iter.index()+1));
            }
            assert(prior.written(io,offsets@[iter.index()],ZERO_FIELDS@,result));
            assert(offsets@.take(iter.index()+1).drop_last() =~= offsets@.take(iter.index()));
            assert forall|p:int| 0 <= p < limit && outside(p,offsets@,iter.index()+1)
                implies #[trigger] io.image()[p] == old(io).image()[p] by {
                assert(p < pos || p >= pos + ZERO_FIELDS.len());
            }
            assert(offsets@.take(iter.index()+1).last() == pos);
        }
        result?;
    }
    proof! {
        assert(offsets@.take(offsets.len() as int) =~= offsets@);
        assert(offsets@.skip(offsets.len() as int) =~= Seq::<u64>::empty());
        assert(plan(io.image()) == Some(Seq::empty()));
    }
    Ok(())
}

/// Set each regular or GNU thin archive member's date, UID, and GID to zero.
/// A GNU name table with blank metadata retains its padding. Inputs without
/// archive magic are left untouched. After success, normalizing the same
/// bytes again requires no writes.
///
/// # Errors
///
/// Layout, read, and allocation failures occur before editing. Fields are
/// written in physical order. A file write error leaves earlier fields applied
/// and can partially change the attempted field. Direct I/O can leave that
/// field inconsistent. These guarantees require a stable file of the declared
/// length with append mode disabled.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(), old(alloc).calls().len() == 0,
    ensures normalization(old(io),final(io),final(alloc).calls(),r),
))]
pub fn normalize_archive_metadata<
    #[cfg(verus_keep_ghost)] K: Kernel,
    #[cfg(verus_keep_ghost)] A: Allocator,
    #[cfg(verus_keep_ghost)] B: Slots,
>(
    #[cfg(verus_keep_ghost)] alloc: &mut B,
    io: &mut artifact!(),
) -> Result<(), Error> {
    let limit = io.size();
    proof! { broadcast use native::mode_progress; }
    io.check_edit_mode()?;
    proof_decl! { let ghost checked = *io; }
    let offsets = with_actor!(alloc, collect(io, limit))?;
    proof_decl! { let ghost scan = *io; }
    let result = apply(io, offsets);
    proof! {
        assert(scan_result(&checked,&scan,alloc.calls(),Ok(())));
        if let Ok(unit) = result { assert(unit == ()); }
        if available(old(io),io,alloc.calls()) { assert(native::writable(scan.file.kernel,io.file.kernel)); }
    }
    result
}

const _: () = {
    assert!(header::DATE + ZERO_FIELDS.len() == header::MODE);
};
