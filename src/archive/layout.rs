//! Physical layout of a regular or GNU thin archive member.

use super::header::{self, MemberHeader, Raw};
use super::layout;
use std::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) open spec fn extent(declared: u64, thin: bool, table: bool) -> int {
        if thin && !table { 0 } else { declared as int + declared as int % 2 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        Some(next) => next as int == offset as int + header as int + extent(declared, thin, table)
            && next <= limit && (header > 0 ==> offset < next),
        None => offset as int + header as int + extent(declared, thin, table) > limit,
    },
))]
pub(super) fn member_end(
    offset: u64,
    header: u64,
    declared: u64,
    thin: bool,
    table: bool,
    limit: u64,
) -> Option<u64> {
    let payload = offset.checked_add(header)?;
    let stored = if thin && !table {
        0
    } else {
        declared.checked_add(declared % 2)?
    };
    let next = payload.checked_add(stored)?;
    if next <= limit { Some(next) } else { None }
}

verus! {
    pub(super) open spec fn decoded_at(raw:Seq<u8>, offset:u64, limit:u64, thin:bool) -> Option<(u64,bool,u64)> {
        match header::decoded(raw) {
            None => None,
            Some((declared,table)) => {
                let next = offset as int + header::LENGTH + extent(declared,thin,table);
                if next > limit { None } else { Some((declared,table,next as u64)) }
            }
        }
    }
}

pub(crate) struct Member {
    pub(crate) offset: u64,
    pub(crate) declared: u64,
    pub(crate) table: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match (decoded_at(raw@,offset,limit,thin),r) {
        (None,None) => true,
        (Some((size,table,next)),Some((m,end))) =>
            m.offset == offset && m.declared == size && m.table == table && end == next
            && header::describes(raw@,size,table)
            && end as int == follows(m,header::LENGTH as u64,thin)
            && offset as int + header::LENGTH <= end <= limit,
        _ => false,
    },
))]
pub(crate) fn decode_at(raw: &Raw, offset: u64, limit: u64, thin: bool) -> Option<(Member, u64)> {
    let (declared, table) = header::decode(raw)?;
    let member = Member {
        offset,
        declared,
        table,
    };
    let next = member_end(
        member.offset,
        header::LENGTH as u64,
        member.declared,
        thin,
        member.table,
        limit,
    )?;
    Some((member, next))
}

// Keep positioned read failures in the caller's effect contract. Validate the
// request before the read, then distinguish a malformed record from an I/O error.
macro_rules! read_member {
    ($io:ident.$read:ident, $at:ident, $limit:ident, $thin:expr) => {{
        if $limit - $at < header::LENGTH as u64 {
            Err($io.malformed())
        } else {
            let raw = $io.$read($at)?;
            match layout::decode_at(&raw, $at, $limit, $thin) {
                Some((member, next)) => Ok((raw, member, next)),
                None => Err($io.malformed()),
            }
        }
    }};
}
pub(crate) use read_member;

verus! {
    pub(crate) open spec fn prepend<T>(prefix:Seq<T>, tail:Option<Seq<T>>) -> Option<Seq<T>> {
        match tail {Some(rest) => Some(prefix + rest), None => None}
    }

    /// Physical headers of a stable image. Short final headers and invalid
    /// sizes reject the remainder without requesting data outside the limit.
    pub(crate) open spec fn members(image:Seq<u8>, at:u64, limit:u64, thin:bool) -> Option<Seq<Member>>
        decreases (limit-at) as nat,
    {
        if at == limit { Some(Seq::empty()) } else if at > limit || at as int + header::LENGTH > image.len() || limit-at < header::LENGTH { None }
        else {
            let raw = image.subrange(at as int,at+header::LENGTH);
            match decoded_at(raw,at,limit,thin) {
                Some((declared,table,next)) if at < next <= limit =>
                    prepend(seq![Member {offset:at,declared,table}], members(image,next,limit,thin)),
                _ => None,
            }
        }
    }

    pub(super) open spec fn follows(m: Member, header: u64, thin: bool) -> int {
        m.offset as int + header as int + extent(m.declared,thin,m.table)
    }

    /// Each callback starts exactly where the preceding physical member ends.
    pub(super) open spec fn physical(log:Seq<Member>, first:u64, header:u64, thin:bool, end:int) -> bool
        decreases log.len(),
    {
        if log.len() == 0 { end == first } else {
            let last = log.last();
            end == follows(last,header,thin) && physical(log.drop_last(),first,header,thin,last.offset as int)
        }
    }

}

proof_trait! {
    trait HeaderIo {
        spec {
            spec fn visits(&self) -> Seq<Member>;
            // A visitor break or error closes the cursor to further reads and visits.
            spec fn halted(&self) -> bool;
            // The 60 bytes supplied by the positioned reader at this header.
            spec fn observed(&self) -> spec_fn(u64) -> Seq<u8>;
        }
        type Error;

        fn read(&mut self, offset:u64) -> (result: Result<Raw,Self::Error>) {
            requires !old(self).halted(),
            ensures !final(self).halted(), final(self).visits() == old(self).visits(), final(self).observed() == old(self).observed(),
                result matches Ok(bytes) ==> bytes@ == (old(self).observed())(offset),
        }
        fn visit(&mut self, h: &MemberHeader<'_>, member: Member) -> (result: Result<ControlFlow<()>,Self::Error>) {
            requires !old(self).halted(), h.fields@ == (old(self).observed())(member.offset),
                member.offset as int + header::LENGTH <= u64::MAX,
                header::describes(h.fields@, member.declared, member.table),
            ensures final(self).observed() == old(self).observed(),
                final(self).halted() == !(result matches Ok(ControlFlow::Continue(()))),
                final(self).visits() == old(self).visits().push(member),
        }
        fn malformed(&self) -> (error:Self::Error) {}
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires first <= limit, old(io).visits().len() == 0, !old(io).halted(),
    ensures {
        let log = final(io).visits();
        let end = if log.len() == 0 {first as int} else {follows(log.last(),header::LENGTH as u64,thin)};
        (result matches Ok(ControlFlow::Break(())) ==> final(io).halted()) &&
            physical(log,first,header::LENGTH as u64,thin,end) && end <= limit
            && (forall|i: int| 0 <= i < log.len() ==> {
                let member = #[trigger] log[i];
                header::describes((old(io).observed())(member.offset), member.declared, member.table)
            }) && (result matches Ok(ControlFlow::Continue(())) ==> end == limit)
    },
))]
pub(super) fn visit_headers<H: HeaderIo>(
    io: &mut H,
    first: u64,
    limit: u64,
    thin: bool,
) -> Result<ControlFlow<()>, H::Error> {
    let mut offset = first;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first <= offset <= limit, !io.halted(), io.observed() == old(io).observed(),
            forall|i: int| 0 <= i < io.visits().len() ==> {
                let member = #[trigger] io.visits()[i];
                header::describes((io.observed())(member.offset), member.declared, member.table)
            }, physical(io.visits(),first,header::LENGTH as u64,thin,offset as int),
        decreases limit-offset,
    ))]
    while offset < limit {
        let (fields, member, next) = read_member!(io.read, offset, limit, thin)?;
        proof_decl! { let ghost prev = io.visits(); }
        let decision = io.visit(&MemberHeader { fields: &fields }, member);
        proof! { assert(io.visits().drop_last() =~= prev); }
        if let ControlFlow::Break(()) = decision? {
            return Ok(ControlFlow::Break(()));
        }
        offset = next;
    }
    Ok(ControlFlow::Continue(()))
}
