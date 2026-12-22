//! Physical layout of a regular or GNU thin archive member.

use super::header::{self, MemberHeader, Raw};
#[cfg(not(verus_keep_ghost))]
use super::read::{Archive, MAGIC_SIZE, read_block};
#[cfg(verus_keep_ghost)]
use crate::archive_read::{Archive, MAGIC_SIZE, read_block, read_call};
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
    pub(super) open spec fn wire_header(bytes:Seq<u8>) -> Raw {
        choose|raw:Raw| raw@ == bytes
    }

    pub(super) open spec fn decoded_at(raw:Seq<u8>, offset:u64, limit:u64, thin:bool) -> Option<(Member,u64)> {
        match header::decoded(raw) {
            None => None,
            Some((declared,table)) => {
                let next = offset as int + header::LENGTH + extent(declared,thin,table);
                if next > limit { None } else { Some((Member {offset,declared,table,raw:wire_header(raw)},next as u64)) }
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
    #[cfg(verus_keep_ghost)]
    pub(crate) raw: Raw,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == decoded_at(raw@,offset,limit,thin),
        r matches Some((m,end)) ==> m.offset == offset && m.raw == *raw
            && header::describes(raw@,m.declared,m.table)
            && end as int == follows(m,header::LENGTH as u64,thin)
            && offset as int + header::LENGTH <= end <= limit,
))]
pub(crate) fn decode_at(raw: &Raw, offset: u64, limit: u64, thin: bool) -> Option<(Member, u64)> {
    let (declared, table) = header::decode(raw)?;
    let next = member_end(offset, header::LENGTH as u64, declared, thin, table, limit)?;
    proof! {
        assert(exists|bytes:Raw| bytes@ == raw@);
        assert(wire_header(raw@) =~= *raw);
    }
    Some((
        Member {
            #[cfg(verus_keep_ghost)]
            offset,
            declared,
            #[cfg(verus_keep_ghost)]
            table,
            #[cfg(verus_keep_ghost)]
            raw: *raw,
        },
        next,
    ))
}

verus! {
    pub(crate) open spec fn prepend<T>(prefix:Seq<T>, tail:Option<Seq<T>>) -> Option<Seq<T>> {
        match tail {Some(rest) => Some(prefix + rest), None => None}
    }

    pub(crate) open spec fn wants_header(at:u64, limit:u64) -> bool {
        at as int + header::LENGTH <= limit
    }

    // The stopping offset and the admitted projections survive malformed tails.
    pub(crate) open spec fn prefix<T>(image:Seq<u8>, at:u64, limit:u64, thin:bool,
        emit: spec_fn(Member,Seq<u8>)->Option<T>) -> (Seq<T>,u64)
        decreases (limit-at) as nat,
    {
        let end = at as int + header::LENGTH;
        if wants_header(at,limit) && end <= image.len() {
            let raw = image.subrange(at as int,end);
            match decoded_at(raw,at,limit,thin) {
                Some((m,next)) if at < next <= limit => {
                    let (tail,stop) = prefix(image,next,limit,thin,emit);
                    (match emit(m,raw) {Some(item) => seq![item] + tail, None => tail},stop)
                },
                _ => (Seq::empty(),at),
            }
        } else { (Seq::empty(),at) }
    }

    pub(crate) open spec fn projected<T>(image:Seq<u8>, at:u64, limit:u64, thin:bool,
        emit: spec_fn(Member,Seq<u8>)->Option<T>) -> Option<Seq<T>> {
        let (items,stop) = prefix(image,at,limit,thin,emit);
        if stop == limit { Some(items) } else { None }
    }

    pub(crate) open spec fn physical(image:Seq<u8>, at:u64, limit:u64, thin:bool) -> (Seq<Member>,u64) {
        prefix(image,at,limit,thin,|m,_| Some(m))
    }

    pub(super) open spec fn follows(m: Member, header: u64, thin: bool) -> int {
        m.offset as int + header as int + extent(m.declared,thin,m.table)
    }

    pub(super) enum HeaderEvent<R,F,E> {
        Read(u64, Result<Raw,E>, R),
        Visit(Raw, Result<ControlFlow<()>,E>, F),
    }

    pub(super) enum Cursor<E> {
        Read(u64),
        Visit(Raw,u64),
        End(Result<ControlFlow<()>,E>),
        Malformed,
    }

    pub(super) type HeaderState<R,F,E> = (Cursor<E>,R,F);

    spec fn at<E>(offset:u64, limit:u64) -> Cursor<E> {
        if offset == limit { Cursor::End(Ok(ControlFlow::Continue(()))) }
        else if !wants_header(offset,limit) { Cursor::Malformed }
        else { Cursor::Read(offset) }
    }

    #[verifier::prophetic]
    spec fn advance<E,R:FnMut(u64,&mut [u8])->Result<(),E>,F:FnMut(&MemberHeader<'_>)->Result<ControlFlow<()>,E>>(
        previous:HeaderState<R,F,E>, event:HeaderEvent<R,F,E>, limit:u64, thin:bool,
    ) -> Option<HeaderState<R,F,E>> {
        let (cursor,read,visit) = previous;
        match (cursor,event) {
            (Cursor::Read(offset),HeaderEvent::Read(request,reply,after)) if request == offset && read_call(read,after,offset,reply) =>
                Some((match reply {
                    Err(error) => Cursor::End(Err(error)),
                    Ok(bytes) => match decoded_at(bytes@,offset,limit,thin) {
                        Some((_,next)) => Cursor::Visit(bytes,next),
                        None => Cursor::Malformed,
                    },
                },after,visit)),
            (Cursor::Visit(bytes,next),HeaderEvent::Visit(delivered,reply,after)) if bytes == delivered && visit_call(visit,after,delivered,reply) =>
                Some((match reply {
                    Ok(ControlFlow::Continue(())) => at(next,limit),
                    _ => Cursor::End(reply),
                },read,after)),
            _ => None,
        }
    }

    // The event fold advances physical position and the actual closure states together.
    #[verifier::prophetic]
    pub(super) closed spec fn cursor<E,R:FnMut(u64,&mut [u8])->Result<(),E>,F:FnMut(&MemberHeader<'_>)->Result<ControlFlow<()>,E>>(
        events:Seq<HeaderEvent<R,F,E>>, first:u64, limit:u64, thin:bool, read:R, visit:F,
    ) -> Option<HeaderState<R,F,E>>
        decreases events.len(),
    {
        if events.len() == 0 { Some((at(first,limit),read,visit)) }
        else if let Some(previous) = cursor(events.drop_last(),first,limit,thin,read,visit) {
            advance(previous,events.last(),limit,thin)
        } else { None }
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
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(archive).size >= MAGIC_SIZE, malformed.requires(()),
        accepts_headers::<E,R,F>(MAGIC_SIZE,old(archive).size),
    ensures final(archive).size == old(archive).size, final(archive).thin == old(archive).thin,
        exists|events:Seq<HeaderEvent<R,F,E>>|
            #[trigger] cursor(events,MAGIC_SIZE,old(archive).size,old(archive).thin,old(archive).read,*old(visit))
                matches Some((state,read,visited)) && read == final(archive).read && visited == *final(visit)
            && match state {
                Cursor::End(reply) => result == reply,
                Cursor::Malformed => result matches Err(e) && malformed.ensures((),e),
                _ => false,
            },
))]
pub(super) fn visit_headers<E, R, F, M>(
    archive: &mut Archive<R>,
    visit: &mut F,
    malformed: M,
) -> Result<ControlFlow<()>, E>
where
    R: FnMut(u64, &mut [u8]) -> Result<(), E>,
    F: FnMut(&MemberHeader<'_>) -> Result<ControlFlow<()>, E>,
    M: Fn() -> E,
{
    let limit = archive.size;
    let thin = archive.thin;
    let mut offset = MAGIC_SIZE;
    proof_decl! { let ghost mut events=Seq::<HeaderEvent<R,F,E>>::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant MAGIC_SIZE <= offset <= limit,
            limit == old(archive).size, limit == archive.size, thin == old(archive).thin, thin == archive.thin,
            cursor(events,MAGIC_SIZE,limit,thin,old(archive).read,*old(visit)) == Some((at(offset,limit),archive.read,*visit)),
            accepts_headers::<E,R,F>(MAGIC_SIZE,limit), malformed.requires(()),
        decreases limit-offset,
    ))]
    while offset < limit {
        if limit - offset < header::LENGTH as u64 {
            return Err(malformed());
        }
        proof_decl! { let ghost prior_read = archive.read; }
        let response: Result<Raw, E> = read_block(&mut archive.read, offset);
        proof! {
            let event=HeaderEvent::Read(offset,response,archive.read);
            assert(read_call(prior_read,archive.read,offset,response));
            reveal_with_fuel(cursor, 2);
            assert(events.push(event).drop_last() =~= events);
            assert(cursor(events.push(event),MAGIC_SIZE,limit,thin,old(archive).read,*old(visit))
                == advance((at(offset,limit),prior_read,*visit),event,limit,thin));
            events=events.push(event);
        }
        let raw = response?;
        let Some((_, next)) = decode_at(&raw, offset, limit, thin) else {
            return Err(malformed());
        };
        let h = MemberHeader { fields: &raw };
        proof_decl! { let ghost prior_visit = *visit; }
        let actual = &mut *visit;
        let reply = crate::invoke::one(actual, &h);
        proof! {
            let event=HeaderEvent::Visit(raw,reply,*visit);
            assert(visit_call(prior_visit,*visit,raw,reply));
            reveal_with_fuel(cursor, 2);
            assert(events.push(event).drop_last() =~= events);
            events=events.push(event);
        }
        match reply {
            Ok(ControlFlow::Continue(())) => offset = next,
            terminal => return terminal,
        }
    }
    Ok(ControlFlow::Continue(()))
}
