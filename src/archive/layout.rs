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
    pub(super) open spec fn decoded_at(raw:Seq<u8>, offset:u64, limit:u64, thin:bool) -> Option<(Member,u64)> {
        match header::decoded(raw) {
            None => None,
            Some((declared,table)) => {
                let next = offset as int + header::LENGTH + extent(declared,thin,table);
                if next > limit { None } else { Some((Member {offset,declared,table},next as u64)) }
            }
        }
    }
}

pub(crate) struct Member {
    #[cfg(verus_keep_ghost)]
    pub(crate) offset: u64,
    pub(crate) declared: u64,
    #[cfg(verus_keep_ghost)]
    pub(crate) table: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == decoded_at(raw@,offset,limit,thin),
        r matches Some((m,end)) ==> m.offset == offset
            && header::describes(raw@,m.declared,m.table)
            && end as int == follows(m,header::LENGTH as u64,thin)
            && offset as int + header::LENGTH <= end <= limit,
))]
pub(crate) fn decode_at(raw: &Raw, offset: u64, limit: u64, thin: bool) -> Option<(Member, u64)> {
    let (declared, table) = header::decode(raw)?;
    let next = member_end(offset, header::LENGTH as u64, declared, thin, table, limit)?;
    Some((
        Member {
            #[cfg(verus_keep_ghost)]
            offset,
            declared,
            #[cfg(verus_keep_ghost)]
            table,
        },
        next,
    ))
}

// Keep positioned read failures in the caller's effect contract. Validate the
// request before the read. The optional proof observes its reply before ?
// propagates an error.
macro_rules! read_member {
    ($io:ident.$read:ident, $at:ident, $limit:ident, $thin:expr $(, $reply:ident => $after:block)?) => {{
        if $limit - $at < header::LENGTH as u64 {
            Err($io.malformed())
        } else {
            let response = $io.$read($at);
            $(proof! { let $reply = response; $after })?
            let raw = response?;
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

    pub(crate) open spec fn wants_header(at:u64, limit:u64) -> bool {
        at as int + header::LENGTH <= limit
    }

    // A single physical traversal projects each admitted header into its caller's plan.
    pub(crate) open spec fn projected<T>(image:Seq<u8>, at:u64, limit:u64, thin:bool,
        emit: spec_fn(Member,Seq<u8>)->Option<T>) -> Option<Seq<T>>
        decreases (limit-at) as nat,
    {
        let end = at as int + header::LENGTH;
        if at == limit { Some(Seq::empty()) }
        else if wants_header(at,limit) && end <= image.len() {
            let raw = image.subrange(at as int,end);
            match decoded_at(raw,at,limit,thin) {
                Some((m,next)) if at < next <= limit => {
                    let tail = projected(image,next,limit,thin,emit);
                    match emit(m,raw) {Some(item) => prepend(seq![item],tail), None => tail}
                },
                _ => None,
            }
        } else { None }
    }

    pub(crate) open spec fn members(image:Seq<u8>, at:u64, limit:u64, thin:bool) -> Option<Seq<Member>> {
        projected(image,at,limit,thin,|m,_| Some(m))
    }

    pub(super) open spec fn follows(m: Member, header: u64, thin: bool) -> int {
        m.offset as int + header as int + extent(m.declared,thin,m.table)
    }

    pub(super) enum HeaderEvent<E> {
        Read(u64, Result<Raw,E>),
        Visit(Raw, Result<ControlFlow<()>,E>),
    }

    pub(super) enum Cursor<E> {
        Read(u64),
        Visit(Raw,u64),
        End(Result<ControlFlow<()>,E>),
    }

    spec fn at<E>(offset:u64, limit:u64, invalid:E) -> Cursor<E> {
        if offset == limit { Cursor::End(Ok(ControlFlow::Continue(()))) }
        else if !wants_header(offset,limit) { Cursor::End(Err(invalid)) }
        else { Cursor::Read(offset) }
    }

    spec fn advance<E>(cursor:Cursor<E>, event:HeaderEvent<E>, limit:u64, thin:bool, invalid:E)
        -> Option<Cursor<E>>
    {
        match (cursor,event) {
            (Cursor::Read(offset),HeaderEvent::Read(request,reply)) if request == offset => Some(match reply {
                Err(error) => Cursor::End(Err(error)),
                Ok(bytes) => match decoded_at(bytes@,offset,limit,thin) {
                    Some((_,next)) => Cursor::Visit(bytes,next),
                    None => Cursor::End(Err(invalid)),
                },
            }),
            (Cursor::Visit(bytes,next),HeaderEvent::Visit(delivered,reply)) if bytes == delivered => Some(match reply {
                Ok(ControlFlow::Continue(())) => at(next,limit,invalid),
                _ => Cursor::End(reply),
            }),
            _ => None,
        }
    }

    pub(super) closed spec fn cursor<E>(events:Seq<HeaderEvent<E>>, first:u64, limit:u64, thin:bool, invalid:E)
        -> Option<Cursor<E>>
    {
        events.fold_left(Some(at(first,limit,invalid)), |previous:Option<Cursor<E>>, event:HeaderEvent<E>|
            match previous { Some(state) => advance(state,event,limit,thin,invalid), None => None })
    }

    proof fn emitted<E>(events:Seq<HeaderEvent<E>>, event:HeaderEvent<E>, first:u64, limit:u64, thin:bool, invalid:E)
        ensures cursor(events.push(event),first,limit,thin,invalid)
            == match cursor(events,first,limit,thin,invalid) {
                Some(state) => advance(state,event,limit,thin,invalid),
                None => None,
            },
    {
        assert(events.push(event).drop_last() =~= events);
    }
}

proof_trait! {
    trait HeaderIo {
        spec {
            spec fn events(&self) -> Seq<HeaderEvent<Self::Error>>;
            spec fn invalid(&self) -> Self::Error;
        }
        type Error;

        fn read(&mut self, offset:u64) -> (result: Result<Raw,Self::Error>) {
            ensures final(self).invalid() == old(self).invalid(),
                final(self).events() == old(self).events().push(HeaderEvent::Read(offset,result)),
        }
        fn visit(&mut self, h: &MemberHeader<'_>, member: Member) -> (result: Result<ControlFlow<()>,Self::Error>) {
            ensures final(self).invalid() == old(self).invalid(),
                final(self).events() == old(self).events().push(HeaderEvent::Visit(*h.fields,result)),
        }
        fn malformed(&self) -> (error:Self::Error) {
            ensures error == self.invalid(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires first <= limit, old(io).events().len() == 0,
    ensures cursor(final(io).events(),first,limit,thin,old(io).invalid()) == Some(Cursor::End(result)),
))]
pub(super) fn visit_headers<H: HeaderIo>(
    io: &mut H,
    first: u64,
    limit: u64,
    thin: bool,
) -> Result<ControlFlow<()>, H::Error> {
    let mut offset = first;
    proof_decl! { let ghost invalid = io.invalid(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant offset <= limit, io.invalid() == invalid, invalid == old(io).invalid(),
            cursor(io.events(),first,limit,thin,invalid) == Some(at(offset,limit,invalid)),
        decreases limit-offset,
    ))]
    while offset < limit {
        proof_decl! { let ghost before = io.events(); }
        let (fields, member, next) = read_member!(io.read, offset, limit, thin, reply => {
            emitted(before,HeaderEvent::Read(offset,reply),first,limit,thin,invalid);
        })?;
        proof_decl! { let ghost read = io.events(); }
        let reply = io.visit(&MemberHeader { fields: &fields }, member);
        proof! { emitted(read,HeaderEvent::Visit(fields,reply),first,limit,thin,invalid); }
        match reply {
            Ok(ControlFlow::Continue(())) => offset = next,
            terminal => return terminal,
        }
    }
    Ok(ControlFlow::Continue(()))
}
