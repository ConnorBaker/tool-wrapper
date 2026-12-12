//! Physical layout of a regular or GNU thin archive member.

use super::header::{self, MemberHeader, Raw};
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
// request before the read and propagate its error unchanged.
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
        Malformed,
    }

    spec fn at<E>(offset:u64, limit:u64) -> Cursor<E> {
        if offset == limit { Cursor::End(Ok(ControlFlow::Continue(()))) }
        else if !wants_header(offset,limit) { Cursor::Malformed }
        else { Cursor::Read(offset) }
    }

    spec fn advance<E>(cursor:Cursor<E>, event:HeaderEvent<E>, limit:u64, thin:bool)
        -> Option<Cursor<E>>
    {
        match (cursor,event) {
            (Cursor::Read(offset),HeaderEvent::Read(request,reply)) if request == offset => Some(match reply {
                Err(error) => Cursor::End(Err(error)),
                Ok(bytes) => match decoded_at(bytes@,offset,limit,thin) {
                    Some((_,next)) => Cursor::Visit(bytes,next),
                    None => Cursor::Malformed,
                },
            }),
            (Cursor::Visit(bytes,next),HeaderEvent::Visit(delivered,reply)) if bytes == delivered => Some(match reply {
                Ok(ControlFlow::Continue(())) => at(next,limit),
                _ => Cursor::End(reply),
            }),
            _ => None,
        }
    }

    pub(super) closed spec fn cursor<E>(events:Seq<HeaderEvent<E>>, first:u64, limit:u64, thin:bool)
        -> Option<Cursor<E>>
    {
        events.fold_left(Some(at(first,limit)), |previous:Option<Cursor<E>>, event:HeaderEvent<E>|
            match previous { Some(state) => advance(state,event,limit,thin), None => None })
    }

    proof fn emitted<E>(events:Seq<HeaderEvent<E>>, event:HeaderEvent<E>, first:u64, limit:u64, thin:bool)
        ensures cursor(events.push(event),first,limit,thin)
            == match cursor(events,first,limit,thin) {
                Some(state) => advance(state,event,limit,thin),
                None => None,
            },
    {
        assert(events.push(event).drop_last() =~= events);
    }
    // A successful positioned read returns exactly the bytes left by the caller.
    // On error the caller still observes its own state change and retains its error.
    #[verifier::prophetic]
    pub(super) open spec fn read_call<E, R: FnMut(u64, &mut [u8]) -> Result<(), E>>(
        before:R, after:R, offset:u64, result:Result<Raw,E>,
    ) -> bool {
        exists|cb:&mut R, buf:&mut [u8], reply:Result<(),E>|
            #[trigger] cb.ensures((offset,buf),reply) && *cb == before && *final(cb) == after
            && buf@ == Seq::<u8>::new(header::LENGTH as nat,|_| 0u8)
            && match (reply,result) {
                (Ok(()),Ok(raw)) => final(buf)@ == raw@,
                (Err(e),Err(returned)) => returned == e,
                _ => false,
            }
    }
    #[verifier::prophetic]
    pub(super) open spec fn visit_call<E,F:FnMut(&MemberHeader<'_>)->Result<ControlFlow<()>,E>>(
        before:F, after:F, raw:Raw, result:Result<ControlFlow<()>,E>,
    ) -> bool {
        exists|cb:&mut F,h:&MemberHeader<'_>| #[trigger] cb.ensures((h,),result)
            && *cb == before && *final(cb) == after && *h.fields == raw
    }
    #[verifier::prophetic]
    pub(super) open spec fn accepts_headers<E,R:FnMut(u64,&mut [u8])->Result<(),E>,
        F:FnMut(&MemberHeader<'_>)->Result<ControlFlow<()>,E>>(first:u64,limit:u64) -> bool {
        &&& forall|cb:&mut R, at:u64, buf:&mut [u8]| first <= at && wants_header(at,limit)
            && buf@ == Seq::<u8>::new(header::LENGTH as nat,|_| 0u8) ==> #[trigger] cb.requires((at,buf))
        &&& wants_header(first,limit) ==> forall|cb:&mut F, arg:&MemberHeader| header::decoded(arg.fields@) is Some ==> #[trigger] cb.requires((arg,))
    }

    // Each event is witnessed by a call of the matching closure. The other
    // closure keeps its state across that call, including the final one.
    #[verifier::prophetic]
    pub(super) open spec fn calls<E,R:FnMut(u64,&mut [u8])->Result<(),E>,
        F:FnMut(&MemberHeader<'_>)->Result<ControlFlow<()>,E>>(
        initial_r:R, initial_f:F, r:R, f:F, events:Seq<HeaderEvent<E>>,
    ) -> bool
        decreases events.len(),
    {
        if events.len()==0 { initial_r == r && initial_f == f } else {
            match events.last() {
                HeaderEvent::Read(at,result) => exists|prior:R|
                    #[trigger] read_call(prior,r,at,result) && calls(initial_r,initial_f,prior,f,events.drop_last()),
                HeaderEvent::Visit(raw,result) => exists|prior:F|
                    #[trigger] visit_call(prior,f,raw,result) && calls(initial_r,initial_f,r,prior,events.drop_last()),
            }
        }
    }
}

// Each invocation consumes one reborrow of the caller’s stateful closure.
#[cfg_attr(verus_keep_ghost, verus_spec(reply =>
    requires forall|buf:&mut [u8]| buf@ == old(buffer)@ ==> #[trigger] read.requires((at,buf)),
    ensures exists|buf:&mut [u8]| #[trigger] read.ensures((at,buf),reply)
        && buf@ == old(buffer)@ && final(buf)@ == final(buffer)@,
))]
pub(super) fn fill_buffer<E, R: FnOnce(u64, &mut [u8]) -> Result<(), E>>(
    read: R,
    at: u64,
    buffer: &mut [u8],
) -> Result<(), E> {
    read(at, buffer)
}

#[cfg_attr(verus_keep_ghost, verus_spec(reply =>
    requires visit.requires((h,)),
    ensures visit.ensures((h,),reply),
))]
fn visit_header<E, F: FnOnce(&MemberHeader<'_>) -> Result<ControlFlow<()>, E>>(
    visit: F,
    h: &MemberHeader<'_>,
) -> Result<ControlFlow<()>, E> {
    visit(h)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|cb:&mut R, buf:&mut [u8]| *cb == *old(read)
        && buf@ == Seq::<u8>::new(header::LENGTH as nat,|_| 0u8) ==> #[trigger] cb.requires((offset,buf)),
    ensures read_call(*old(read),*final(read),offset,result),
))]
pub(super) fn read_header<E, R: FnMut(u64, &mut [u8]) -> Result<(), E>>(
    read: &mut R,
    offset: u64,
) -> Result<Raw, E> {
    let mut raw = [0; header::LENGTH];
    let buffer: &mut [u8] = &mut raw;
    proof_decl! { let ghost before = *read; }
    proof! { assert(buffer@ =~= Seq::<u8>::new(header::LENGTH as nat,|_| 0u8)); }
    let actual = &mut *read;
    let reply = fill_buffer(actual, offset, buffer);
    proof_decl! { let ghost destination=buffer@; }
    let r = match reply {
        Ok(()) => Ok(raw),
        Err(e) => Err(e),
    };
    proof! {
        let (cb,buf) = choose|cb:&mut R, buf:&mut [u8]| #[trigger] cb.ensures((offset,buf),reply)
            && *cb == before && *final(cb) == *read && buf@ == Seq::<u8>::new(header::LENGTH as nat,|_| 0u8) && final(buf)@ == destination;
        assert(r matches Ok(bytes) ==> bytes@ == destination);
        assert(read_call(before,*read,offset,r));
    }
    r
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires first <= limit, malformed.requires(()),
        accepts_headers::<E,R,F>(first,limit),
    ensures exists|events:Seq<HeaderEvent<E>>| #[trigger] calls(*old(read),*old(visit),*final(read),*final(visit),events)
        && match cursor(events,first,limit,thin) {
            Some(Cursor::End(reply)) => result == reply,
            Some(Cursor::Malformed) => result matches Err(e) && malformed.ensures((),e),
            _ => false,
        },
))]
pub(super) fn visit_headers<E, R, F, M>(
    read: &mut R,
    visit: &mut F,
    first: u64,
    limit: u64,
    thin: bool,
    malformed: M,
) -> Result<ControlFlow<()>, E>
where
    R: FnMut(u64, &mut [u8]) -> Result<(), E>,
    F: FnMut(&MemberHeader<'_>) -> Result<ControlFlow<()>, E>,
    M: Fn() -> E,
{
    let mut offset = first;
    proof_decl! { let ghost mut events=Seq::<HeaderEvent<E>>::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first <= offset <= limit, calls(*old(read),*old(visit),*read,*visit,events),
            cursor(events,first,limit,thin) == Some(at(offset,limit)),
            accepts_headers::<E,R,F>(first,limit), malformed.requires(()),
        decreases limit-offset,
    ))]
    while offset < limit {
        if limit - offset < header::LENGTH as u64 {
            return Err(malformed());
        }
        proof_decl! { let ghost prior_read = *read; }
        let response = read_header(read, offset);
        proof! {
            let event=HeaderEvent::Read(offset,response);
            assert(read_call(prior_read,*read,offset,response));
            emitted(events,event,first,limit,thin);
            assert(events.push(event).drop_last() =~= events);
            assert(calls(*old(read),*old(visit),*read,*visit,events.push(event)));
            events=events.push(event);
        }
        let raw = response?;
        let Some((_, next)) = decode_at(&raw, offset, limit, thin) else {
            return Err(malformed());
        };
        let h = MemberHeader { fields: &raw };
        proof_decl! { let ghost prior_visit = *visit; }
        let actual = &mut *visit;
        let reply = visit_header(actual, &h);
        proof! {
            let event=HeaderEvent::Visit(raw,reply);
            assert(visit_call(prior_visit,*visit,raw,reply));
            emitted(events,event,first,limit,thin);
            assert(events.push(event).drop_last() =~= events);
            assert(calls(*old(read),*old(visit),*read,*visit,events.push(event)));
            events=events.push(event);
        }
        match reply {
            Ok(ControlFlow::Continue(())) => offset = next,
            terminal => return terminal,
        }
    }
    Ok(ControlFlow::Continue(()))
}
