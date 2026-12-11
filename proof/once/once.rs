use vstd::cell::pcell::{PCell, PointsTo};
use vstd::modes::tracked_static_ref;
use vstd::prelude::*;

verus! {
pub(super) type Block = (u64, Vec<u8>);
type Perm = PointsTo<Option<Block>>;
pub(super) tracked enum Cap { Empty(Perm), Full(&'static Perm) }

impl Cap {
    pub(super) open spec fn token(self) -> Perm { match self { Self::Empty(p) => p, Self::Full(p) => *p } }
    spec fn wf(self, c: &PCell<Option<Block>>) -> bool {
        &&& self.token().id() == c.id()
        &&& self.token().value().is_some() == (self is Full)
    }
    proof fn permission(tracked &self) -> (tracked res:&Perm) ensures *res == self.token() {
        match self { Self::Empty(p) => p, Self::Full(p) => *p }
    }
    proof fn full(tracked &self) -> (tracked res: &'static Perm)
        requires (self is Full), ensures *res == self.token() {
        match self { Self::Full(p) => *p, Self::Empty(_) => proof_from_false() }
    }
}
fn fresh() -> (res: (PCell<Option<Block>>,Tracked<Cap>))
    ensures res.1@.wf(&res.0), res.1@ matches Cap::Empty(_)
{
    let (c, Tracked(p)) = include!(concat!(env!("RUST_ONCE_CELL"), "/fresh.inc"));
    (c,Tracked(Cap::Empty(p)))
}

fn block<'a>(cell:&'a PCell<Option<Block>>, Tracked(cap):Tracked<&Cap>) -> (r:Option<&'a Block>)
   requires cap.wf(cell),
   ensures match r { Some(b) => cap.token().value() == Some(*b), None => cap.token().value() == None }
{
    if cell.borrow(Tracked(cap.permission())).is_some() {
        let tracked p = cap.full();
        cell.borrow(Tracked(p)).as_ref()
    } else { None }
}

fn store<'a>(cell:&'a PCell<Option<Block>>, value:Block, Tracked(cap):Tracked<Cap>) -> (r:(&'a Block, Tracked<Cap>))
    requires cap.wf(cell), cap matches Cap::Empty(_),
    ensures *r.0 == value, r.1@.wf(cell), r.1@.token().value() == Some(value),
{
    let tracked mut p = match cap { Cap::Empty(p) => p, Cap::Full(_) => proof_from_false() };
    { let permission = Tracked(&mut p); include!(concat!(env!("RUST_ONCE_CELL"), "/native_insert.inc")); }
    let tracked p = tracked_static_ref(p);
    (cell.borrow(Tracked(p)).as_ref().unwrap(), Tracked(Cap::Full(p)))
}

struct Once { inner: PCell<Option<Block>> }
pub(super) type State = Option<Cap>;
type Never = ();
spec fn wf(s:State,c:&Once) -> bool { s matches Some(p) && p.wf(&c.inner) }
pub(super) open spec fn value(s:State) -> Option<Block> { *s.unwrap().token().value() }

impl Once {
    fn empty() -> (r:(Once,Tracked<State>))
      ensures wf(r.1@,&r.0), value(r.1@) == None
    {
        let (cell,Tracked(p)) = fresh();
        (Once{ inner:cell },Tracked(Some(p)))
    }
    fn get<'a>(&'a self, s:&Tracked<State>) -> (r:Option<&'a Block>)
      requires wf(s@,self),
      ensures match r { Some(b) => value(s@) == Some(*b), None => value(s@) == None }
    { block(&self.inner,Tracked(s.borrow().tracked_borrow())) }
    fn insert<'a>(&'a self, b:Block, st:&mut Tracked<State>) -> (r:&'a Block)
      requires wf(old(st)@,self), value(old(st)@) is None,
      ensures wf(final(st)@,self), value(final(st)@) == Some(b), *r == b
    {
        let tracked authority = st.borrow_mut().tracked_take();
        let (r,Tracked(p)) = store(&self.inner,b,Tracked(authority));
        proof { *st.borrow_mut() = Some(p); }
        r
    }
    fn try_insert<'a>(&'a self, value:Block, st:&mut Tracked<State>) -> (r:Result<&'a Block,(&'a Block,Block)>)
      requires wf(old(st)@,self),
      ensures wf(final(st)@,self),
            match *old(st)@.unwrap().token().value() {
                Some(existing) => final(st)@ == old(st)@ && (r matches Err((b,v)) && *b == existing && v == value),
                None => r == Ok(&value) && *final(st)@.unwrap().token().value() == Some(value),
            },
    {include!(concat!(env!("RUST_ONCE_CELL"), "/try_insert.inc"))}

    fn try_init<'a,E,F:FnOnce()->Result<Block,E>>(&'a self, f:F, Ghost(expected):Ghost<Result<Block,E>>, st:&mut Tracked<State>)
      -> (r:Result<&'a Block,E>)
      requires wf(old(st)@,self), value(old(st)@) == None,
        f.requires(()), forall|out| #[trigger] f.ensures((),out) ==> out == expected,
      ensures wf(final(st)@,self), match expected {
        Ok(v) => r == Ok(&v) && value(final(st)@) == Some(v),
        Err(e) => r == Err(e) && final(st)@ == old(st)@,
      }
    {include!(concat!(env!("RUST_ONCE_CELL"), "/try_init.inc"))}
    fn get_or_try_init<'a,E,F:FnOnce()->Result<Block,E>>(&'a self, f:F, Ghost(expected):Ghost<Result<Block,E>>, st:&mut Tracked<State>)
      -> (r:Result<&'a Block,E>)
      requires wf(old(st)@,self), value(old(st)@) == None ==> f.requires(()),
        forall|out| #[trigger] f.ensures((),out) ==> out == expected,
      ensures wf(final(st)@,self), match value(old(st)@) {
        Some(v) => r == Ok(&v) && final(st)@ == old(st)@,
        None => match expected { Ok(v) => r == Ok(&v) && value(final(st)@) == Some(v),
            Err(e) => r == Err(e) && final(st)@ == old(st)@ },
      }
    {let want = Ghost(expected); include!(concat!(env!("RUST_ONCE_CELL"), "/get_or_try_init.inc"))}
    fn get_or_init<'a,F:FnOnce()->Block>(&'a self, f:F, Ghost(expected):Ghost<Block>, st:&mut Tracked<State>) -> (r:&'a Block)
      requires wf(old(st)@,self), value(old(st)@) == None ==> f.requires(()),
        forall|v| #[trigger] f.ensures((),v) ==> v == expected,
      ensures wf(final(st)@,self), value(final(st)@) == Some(*r),
        match value(old(st)@) { Some(v) => *r == v && final(st)@ == old(st)@, None => *r == expected },
    {let ghost cold = value(st@) == None; let wrapped = || -> (r:Result<Block,Never>) requires cold, ensures r == Ok(expected) { Ok::<Block,Never>(f()) }; let want = Ghost(Ok(expected)); include!(concat!(env!("RUST_ONCE_CELL"), "/get_or_init.inc"))}
}

}
