//! Visit external GNU members in physical order with one retained name table.

#[cfg(not(verus_keep_ghost))]
use super::read::{Archive, MAGIC_SIZE, read_block};
use super::{
    header,
    index::{self, Member, Name},
    layout,
};
#[cfg(verus_keep_ghost)]
use crate::{
    archive_read::{Archive, MAGIC_SIZE, read_block},
    archive_thin_api::*,
};
use std::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|empty:&mut Vec<u8>| empty@.len()==0 ==> #[trigger] reserve.requires((empty,n)),
        forall|empty:&mut Vec<u8>,reply:Result<(),E>| empty@.len()==0 && #[trigger] reserve.ensures((empty,n),reply) ==> final(empty)@.len()==0,
    ensures exists|empty:&mut Vec<u8>,reply:Result<(),E>| empty@.len()==0 &&
        #[trigger] reserve.ensures((empty,n),reply) && match (result,reply) {
          (Ok(data),Ok(())) => data@ == Seq::<u8>::new(n as nat, |_| 0u8),
          (Err(e),Err(r)) => e==r,
          _ => false,
        },
))]
pub(super) fn allocate<E, A: FnOnce(&mut Vec<u8>, usize) -> Result<(), E>>(
    n: usize,
    reserve: A,
) -> Result<Vec<u8>, E> {
    let mut bytes = Vec::new();
    crate::invoke::two(reserve, (&mut bytes, n))?;
    bytes.resize(n, 0);
    Ok(bytes)
}

#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == at, r.1@ == old(bytes)@, final(r.1)@ == final(bytes)@,
        crate::bytes::borrowed::destination(r.1) == crate::bytes::borrowed::allocation(old(bytes)),
        crate::bytes::borrowed::allocation(old(bytes)) == crate::bytes::borrowed::allocation(final(bytes)),
))]
fn request(at: u64, bytes: &mut Vec<u8>) -> (u64, &mut [u8]) {
    (at, bytes.as_mut_slice())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires storage(*allocate),stable::<E,R>(domain@.0,domain@.1), domain@.1.contains(*old(read)),
        at>=8, at+len <= domain@.0.len(),
    ensures loaded(*old(read),*final(read),at,len,*allocate,r),
        r matches Ok(bytes) ==> bytes@ == domain@.0.subrange(at as int,at+len) && domain@.1.contains(*final(read)),
))]
fn load<R, E, A>(
    read: &mut R,
    at: u64,
    len: usize,
    allocate: &A,
    #[cfg(verus_keep_ghost)] domain: Ghost<(Seq<u8>, vstd::iset::ISet<R>)>,
) -> Result<Vec<u8>, E>
where
    R: FnMut(u64, &mut [u8]) -> Result<(), E>,
    A: Fn(usize) -> Result<Vec<u8>, E>,
{
    if len == 0 {
        proof! { assert(domain@.0.subrange(at as int,at as int) =~= Seq::<u8>::empty()); }
        return Ok(Vec::new());
    }
    let mut table = allocate(len)?;
    proof_decl! { let ghost initial = table; }
    let actual = &mut *read;
    let block = request(at, &mut table);
    proof_decl! { let ghost reader = actual; let ghost buf = block.1; }
    let reply = crate::invoke::two(actual, block);
    proof! {
        assert(reader.ensures((at,buf),reply));
        assert(allocate.ensures((len,),Ok(initial)));
        assert(loaded(*old(read),*read,at,len,*allocate,match reply {
            Ok(()) => Ok(table),Err(e)=>Err(e),
        }));
    }
    reply?;
    Ok(table)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(archive).size == context@.0.len(), old(archive).size >= MAGIC_SIZE,
        context@.1.contains(old(archive).read), context@.2.contains(*old(visitor)),
        accepts::<E,F>(context@.2), stable::<E,R>(context@.0,context@.1),
        storage(allocate),malformed.requires(()),
    ensures final(archive).size == old(archive).size, final(archive).thin == old(archive).thin,
        outcome(context@.0,allocate,malformed,plan(context@.0,old(archive).thin),
            (old(archive).read,*old(visitor),None),final(archive).read,*final(visitor),r),
))]
pub(super) fn visit<E, R, F, M, A>(
    archive: &mut Archive<R>,
    visitor: &mut F,
    malformed: M,
    allocate: A,
    #[cfg(verus_keep_ghost)] context: Ghost<(Seq<u8>, vstd::iset::ISet<R>, vstd::iset::ISet<F>)>,
) -> Result<ControlFlow<()>, E>
where
    R: FnMut(u64, &mut [u8]) -> Result<(), E>,
    F: FnMut(u64, Name<'_>) -> Result<ControlFlow<()>, E>,
    M: Fn() -> E,
    A: Fn(usize) -> Result<Vec<u8>, E>,
{
    proof_decl! {
        let ghost image=context@.0;
        let ghost init=(archive.read,*visitor,None::<Vec<u8>>);
        let ghost full=plan(image,archive.thin);
        let ghost mut prefix=Seq::<Action>::empty();
    }
    proof! { start(image,allocate,init); }
    if !archive.thin {
        return Ok(ControlFlow::Continue(()));
    }
    let size = archive.size;
    let mut at = MAGIC_SIZE;
    let mut table = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant MAGIC_SIZE <= at <= size, size==image.len(), archive.size==size, archive.thin,
            old(archive).size==size, old(archive).thin, init==(old(archive).read,*old(visitor),None),
            context@.1.contains(archive.read), context@.2.contains(*visitor),image==context@.0,
            accepts::<E,F>(context@.2), stable::<E,R>(image,context@.1), storage(allocate), malformed.requires(()),
            full==plan(image,true),
            completed(image,allocate,prefix,init,(archive.read,*visitor,table)),
        invariant_except_break full==prefix+schedule(image,at,index::contents(&table)),
        ensures archive.size==size,archive.thin,at<=size,completed(image,allocate,prefix,init,(archive.read,*visitor,table)),
            if at==size {full==prefix} else {full==prefix.push(Action::Malformed)},
        decreases size-at,
    ))]
    while at < size {
        proof! { broadcast use uncons; }
        if size - at < header::LENGTH as u64 {
            break;
        }
        proof_decl! {
            let ghost before = (archive.read,*visitor,table);
            let ghost field = Action::Header(at);
            let ghost tail = schedule(image,at,index::contents(&table)).skip(1);
        }
        let response: Result<header::Raw, E> = read_block(&mut archive.read, at);
        proof! {
            assert(schedule(image,at,index::contents(&table)) =~= seq![field]+tail);
            pop(prefix,full,field,tail);
            let receipt=response;
            match receipt {
                Err(e) => stop(image,allocate,malformed,full,init,prefix,before,field,archive.read,*visitor,Err(e)),
                Ok(raw) => {
                    supplied(image,context@.1,allocate,before,archive.read,at,raw);
                    advance(image,allocate,prefix,init,before,field,(archive.read,*visitor,table));
                    prefix=prefix.push(field);
                },
            }
        }
        let raw = response?;
        let Some((member, next)) = layout::decode_at(&raw, at, size, true) else {
            break;
        };
        proof_decl! { let ghost current=(archive.read,*visitor,table); }
        match index::classify(header::name(&raw), &table) {
            Member::Symbol => {}
            Member::Names => {
                let Ok(len) = usize::try_from(member.declared) else {
                    break;
                };
                let start = at + header::LENGTH as u64;
                let loaded = load(
                    &mut archive.read,
                    start,
                    len,
                    &allocate,
                    #[cfg(verus_keep_ghost)]
                    verus_exec_expr!(Ghost((image,context@.1))),
                );
                proof! {
                    let op=Action::Table(start,len);
                    let after=schedule(image,next,Some(image.subrange(start as int,start+len)));
                    pop(prefix,full,op,after);
                    let receipt=loaded;
                    match receipt {
                        Err(e) => stop(image,allocate,malformed,full,init,prefix,current,op,archive.read,*visitor,Err(e)),
                        Ok(t) => {
                            advance(image,allocate,prefix,init,current,op,(archive.read,*visitor,Some(t)));
                            prefix=prefix.push(op);
                        },
                    }
                }
                table = Some(loaded?);
            }
            Member::External(name) => {
                let actual = &mut *visitor;
                proof_decl! {
                    let ghost caller=actual;
                    let ghost path=match index::meaning(raw@.take(16),index::contents(&table)) {
                        Member::External(p)=>p, _=>arbitrary(),
                    };
                    let ghost op=Action::Visit(at,path);
                }
                let reply = crate::invoke::two(actual, (at, name));
                proof! {
                    assert(caller.ensures((at,name),reply));
                    assert(visited(current.1,*visitor,at,path,&table,reply));
                    pop(prefix,full,op,schedule(image,next,index::contents(&table)));
                }
                match reply {
                    Ok(ControlFlow::Continue(_unit)) => {
                        proof! {
                            assert(_unit==());
                            advance(image,allocate,prefix,init,current,op,(archive.read,*visitor,table));
                            prefix=prefix.push(op);
                        }
                    }
                    terminal => {
                        proof! { stop(image,allocate,malformed,full,init,prefix,current,op,archive.read,*visitor,reply); }
                        return terminal;
                    }
                }
            }
            Member::Invalid => break,
        }
        at = next;
    }
    if at == size {
        Ok(ControlFlow::Continue(()))
    } else {
        let error = malformed();
        proof! {
            stop(image,allocate,malformed,full,init,prefix,(archive.read,*visitor,table),Action::Malformed,
                archive.read,*visitor,Err(error));
        }
        Err(error)
    }
}
