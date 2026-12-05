//! Compose observations in a fallible protocol. A terminal result exhausts its trace.
use vstd::prelude::*;

verus! {
    pub(crate) struct Trace<V,E,R=()> {
        pub(crate) events: Seq<V>,
        pub(crate) result: Result<R,E>,
    }

    pub(crate) open spec fn start<V,E,R>(events: Seq<V>, result: Result<R,E>) -> Trace<V,E,R> {
        Trace { events, result }
    }
    pub(crate) open spec fn event<V,E,R>(t: Trace<V,E,R>) -> V { t.events.first() }
    pub(crate) open spec fn end<V,E,R>(t: Trace<V,E,R>, result: Result<R,E>) -> bool {
        t.events.len() == 0 && t.result == result
    }
    pub(crate) open spec fn tail<V,E,R>(t: Trace<V,E,R>) -> Trace<V,E,R> {
        Trace { events: t.events.skip(1), ..t }
    }
    pub(crate) open spec fn pending<V,E,R>(t: Trace<V,E,R>) -> bool { t.events.len() > 0 }
    pub(crate) open spec fn consume<V,E,R>(t: Trace<V,E,R>, next: spec_fn(Trace<V,E,R>)->bool) -> bool {
        pending(t) && next(tail(t))
    }
    pub(crate) open spec fn then<V,T,E,R>(t: Trace<V,E,R>, observed: Result<T,E>,
        next: spec_fn(Trace<V,E,R>,T)->bool) -> bool {
        consume(t, |tail| match observed { Err(e) => end(tail,Err(e)), Ok(x) => next(tail,x) })
    }
}
