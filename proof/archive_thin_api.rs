//! A GNU thin visit denotes a word of physical requests on a stable image.
//! Reader and visitor each advance their actual closure state on every call.

use crate::{
    archive_read::{MAGIC_SIZE, read_call},
    bytes::borrowed::{allocation, destination},
    header,
    index::{self, Member, Name, Path},
    layout,
};
use std::ops::ControlFlow;
use vstd::{iset::ISet, prelude::*};

verus! {
pub(super) enum Action {
    Header(u64),
    Table(u64,usize),
    Visit(u64,Path),
    Malformed,
}

pub(super) open spec fn schedule(image:Seq<u8>,at:u64,table:Option<Seq<u8>>) -> Seq<Action>
    decreases (image.len()-at) as nat,
{
    let bad = seq![Action::Malformed];
    if at == image.len() { Seq::empty() }
    else if at + header::LENGTH > image.len() { bad }
    else {
        let row = image.subrange(at as int,at+header::LENGTH);
        seq![Action::Header(at)] + match layout::decoded_at(row,at,image.len() as u64,true) {
            Some((m,next)) if at < next => match index::meaning(row.take(16),table) {
                Member::Symbol => schedule(image,next,table),
                Member::Names if m.declared <= usize::MAX => {
                    let start = at + header::LENGTH;
                    let names = image.subrange(start,start+m.declared);
                    seq![Action::Table(start as u64,m.declared as usize)] + schedule(image,next,Some(names))
                },
                Member::External(path) => seq![Action::Visit(at,path)] + schedule(image,next,table),
                _ => bad,
            },
            _ => bad,
        }
    }
}

pub(super) open spec fn plan(image:Seq<u8>,thin:bool) -> Seq<Action> {
    if thin { schedule(image,MAGIC_SIZE,None) } else { Seq::empty() }
}

pub(super) type Reply<E> = Result<ControlFlow<()>,E>;
pub(super) type State<R,V> = (R,V,Option<Vec<u8>>);

// Only requests actually authorized by this archive may reach the reader.
#[verifier::prophetic]
pub(super) open spec fn stable<E,R:FnMut(u64,&mut[u8])->Result<(),E>>(image:Seq<u8>,states:ISet<R>) -> bool {
    let legal = |at:u64, data:Seq<u8>| MAGIC_SIZE <= at && 0 < data.len() && at+data.len() <= image.len()
        && data == Seq::new(data.len(),|_| 0u8);
    &&& forall|reader:&mut R,at:u64,buf:&mut[u8]| states.contains(*reader) && legal(at,buf@) ==> #[trigger] reader.requires((at,buf))
    &&& forall|reader:&mut R,at:u64,buf:&mut[u8],r:Result<(),E>|
        states.contains(*reader) && legal(at,buf@) && #[trigger] reader.ensures((at,buf),r) && r is Ok ==>
            states.contains(*final(reader)) && final(buf)@ == image.subrange(at as int,at+buf@.len()) && final(buf)@.len() == buf@.len()
}

#[verifier::prophetic]
pub(super) open spec fn storage<E,A:Fn(usize)->Result<Vec<u8>,E>>(alloc:A) -> bool {
    &&& forall|n:usize| n>0 ==> #[trigger] alloc.requires((n,))
    &&& forall|n:usize,v:Vec<u8>| #[trigger] alloc.ensures((n,),Ok(v)) ==> v@ == Seq::new(n as nat,|_| 0u8)
}

#[verifier::prophetic]
pub(super) open spec fn accepts<E,V:FnMut(u64,Name<'_>)->Reply<E>>(visitors:ISet<V>) -> bool {
    &&& forall|v:&mut V,at:u64,name:Name<'_>| visitors.contains(*v) && at>=8 && name@.len()>0 && !name@.contains(0) ==> #[trigger] v.requires((at,name))
    &&& forall|v:&mut V,at:u64,name:Name<'_>| visitors.contains(*v) && at>=8 && name@.len()>0 && !name@.contains(0)
        && #[trigger] v.ensures((at,name),Ok(ControlFlow::Continue(()))) ==> visitors.contains(*final(v))
}

// Exceptional outcomes identify both the failing operation and its reply.
// Once reserved, a nonempty table has exactly one read into its own allocation.
#[verifier::prophetic]
pub(super) open spec fn loaded<E,R:FnMut(u64,&mut[u8])->Result<(),E>,A:Fn(usize)->Result<Vec<u8>,E>>(
    before:R,after:R,at:u64,n:usize,alloc:A,reply:Result<Vec<u8>,E>,
) -> bool {
    if n==0 { before==after && (reply matches Ok(bytes) && bytes@.len()==0) }
    else {
        ||| before==after && reply is Err && alloc.ensures((n,),reply)
        ||| exists|v:Vec<u8>,reader:&mut R,buf:&mut[u8],io:Result<(),E>|
            #[trigger] alloc.ensures((n,),Ok(v)) && #[trigger] reader.ensures((at,buf),io)
            && *reader==before && *final(reader)==after
            && buf@ == v@ && destination(buf)==allocation(&v)
            && match (io,reply) {
                (Ok(()),Ok(table)) => final(buf)@ == table@ && allocation(&v)==allocation(&table),
                (Err(e),Err(r)) => e==r,
                _ => false,
            }
    }
}

#[verifier::prophetic]
pub(super) open spec fn visited<E,V:FnMut(u64,Name<'_>)->Reply<E>>(
    before:V,after:V,at:u64,path:Path,table:&Option<Vec<u8>>,reply:Reply<E>,
) -> bool {
    exists|v:&mut V,name:Name<'_>| #[trigger] v.ensures((at,name),reply)
        && *v == before && *final(v) == after && index::matches_path(path,name,table)
}

// Interpret an occurrence in terms of the actual closures. A completed
// header uses the bytes of this image. The table fixes all subsequent loans.
#[verifier::prophetic]
pub(super) open spec fn done<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,A:Fn(usize)->Result<Vec<u8>,E>>(
    image:Seq<u8>,alloc:A,action:Action,initial:State<R,V>,last:State<R,V>,
) -> bool {
    let (read,visit,table) = initial;
    let (r,v,t) = last;
    match action {
        Action::Header(at) => v == visit && t == table &&
            read_call(read,r,at,Ok::<_,E>(layout::wire_header(image.subrange(at as int,at+header::LENGTH)))),
        Action::Table(at,n) => v == visit && (t matches Some(bytes)
            && loaded(read,r,at,n,alloc,Ok(bytes)) && bytes@ == image.subrange(at as int,at+n)),
        Action::Visit(at,path) => r==read && t==table && visited(visit,v,at,path,&table,Ok(ControlFlow::Continue(()))),
        Action::Malformed => false,
    }
}

#[verifier::prophetic]
pub(super) closed spec fn completed<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,A:Fn(usize)->Result<Vec<u8>,E>>(
    image:Seq<u8>,alloc:A,actions:Seq<Action>,initial:State<R,V>,last:State<R,V>,
) -> bool
    decreases actions.len(),
{
    if actions.len()==0 { initial == last }
    else {exists|prior:State<R,V>| #[trigger] done(image,alloc,actions.last(),prior,last)
        && completed(image,alloc,actions.drop_last(),initial,prior)}
}

#[verifier::prophetic]
pub(super) open spec fn terminal<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,M:Fn()->E,A:Fn(usize)->Result<Vec<u8>,E>>(
    alloc:A,malformed:M,action:Action,prior:State<R,V>,r:R,v:V,reply:Reply<E>,
) -> bool {
    let (read,visit,table) = prior;
    match action {
        Action::Header(at) => v==visit && (reply matches Err(e) && read_call(read,r,at,Err::<header::Raw,E>(e))),
        Action::Table(at,n) => v==visit && (reply matches Err(e) && loaded(read,r,at,n,alloc,Err(e))),
        Action::Visit(at,path) => r==read && reply != Ok(ControlFlow::Continue(())) && visited(visit,v,at,path,&table,reply),
        Action::Malformed => v==visit && r==read && (reply matches Err(e) && malformed.ensures((),e)),
    }
}

#[verifier::prophetic]
pub(super) open spec fn outcome<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,M:Fn()->E,A:Fn(usize)->Result<Vec<u8>,E>>(
    image:Seq<u8>,alloc:A,malformed:M,actions:Seq<Action>,initial:State<R,V>,r:R,v:V,reply:Reply<E>,
) -> bool {
    if reply == Ok(ControlFlow::Continue(())) {
        exists|table| #[trigger] completed(image,alloc,actions,initial,(r,v,table))
    } else {
        exists|prefix:Seq<Action>,before:State<R,V>|
            #[trigger] completed(image,alloc,prefix,initial,before) && prefix.len()<actions.len() && prefix.is_prefix_of(actions)
            && terminal(alloc,malformed,actions[prefix.len() as int],before,r,v,reply)
    }
}

pub(super) proof fn advance<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,A:Fn(usize)->Result<Vec<u8>,E>>(
    image:Seq<u8>,alloc:A,prefix:Seq<Action>,init:State<R,V>,prev:State<R,V>,a:Action,next:State<R,V>,
)
    requires completed(image,alloc,prefix,init,prev),done(image,alloc,a,prev,next),
    ensures completed(image,alloc,prefix.push(a),init,next),
{
    let more = prefix.push(a);
    assert(more.drop_last() =~= prefix);
    assert(more.last()==a);
    reveal_with_fuel(completed,2);
    assert(exists|prior:State<R,V>| #[trigger] done(image,alloc,more.last(),prior,next)
        && completed(image,alloc,more.drop_last(),init,prior));
}

pub(super) proof fn stop<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,M:Fn()->E,A:Fn(usize)->Result<Vec<u8>,E>>(
    image:Seq<u8>,alloc:A,malformed:M,actions:Seq<Action>,init:State<R,V>,prefix:Seq<Action>,prev:State<R,V>,a:Action,r:R,v:V,reply:Reply<E>,
)
    requires completed(image,alloc,prefix,init,prev),prefix.push(a).is_prefix_of(actions),
        terminal(alloc,malformed,a,prev,r,v,reply),
    ensures outcome(image,alloc,malformed,actions,init,r,v,reply),
{
    assert(prefix.push(a)[prefix.len() as int]==a);
    assert(actions[prefix.len() as int]==a);
    assert(prefix.is_prefix_of(actions));
    assert(reply != Ok(ControlFlow::Continue(())));
}

pub(super) proof fn pop(prefix:Seq<Action>,full:Seq<Action>,a:Action,tail:Seq<Action>)
    requires full == prefix+(seq![a]+tail),
    ensures prefix.push(a).is_prefix_of(full),full == prefix.push(a)+tail,
{
    assert(prefix.push(a)+tail =~= full);
}

pub(super) proof fn start<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,A:Fn(usize)->Result<Vec<u8>,E>>(
    image:Seq<u8>,alloc:A,init:State<R,V>,
)
    ensures completed(image,alloc,Seq::empty(),init,init),
{ reveal(completed); }

pub(super) proof fn supplied<E,R:FnMut(u64,&mut[u8])->Result<(),E>,V:FnMut(u64,Name<'_>)->Reply<E>,A:Fn(usize)->Result<Vec<u8>,E>>(
    image:Seq<u8>,states:ISet<R>,alloc:A,before:State<R,V>,after:R,at:u64,raw:header::Raw,
)
    requires stable::<E,R>(image,states),states.contains(before.0),at>=8,at+header::LENGTH<=image.len(),
        read_call(before.0,after,at,Ok::<_,E>(raw)),
    ensures states.contains(after),raw@==image.subrange(at as int,at+header::LENGTH),
        done(image,alloc,Action::Header(at),before,(after,before.1,before.2)),
{
    assert(raw@==image.subrange(at as int,at+header::LENGTH));
    assert(exists|bytes:header::Raw| bytes@==raw@);
    assert(layout::wire_header(raw@) =~= raw);
}

pub(super) broadcast proof fn uncons(a:Action,t:Seq<Action>)
    ensures (#[trigger] (seq![a]+t)).skip(1)==t,
{ assert((seq![a]+t).skip(1) =~= t); }

}
