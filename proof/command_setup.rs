//! Refine the supported stable credential setup in Rust's native launcher.

use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/command-", $name, ".rs"))
    };
}

const EPERM: i32 = 1;

verus! {

#[derive(Clone, Copy)]
pub(super) struct Credentials {
    pub(super) gid: Option<u32>,
    pub(super) uid: Option<u32>,
}

impl Credentials {
    fn uid(&mut self, id: u32)
        ensures final(self).uid == Some(id), final(self).gid == old(self).gid,
    {
        pinned!("set-uid");
    }

    fn gid(&mut self, id: u32)
        ensures final(self).gid == Some(id), final(self).uid == old(self).uid,
    {
        pinned!("set-gid");
    }
}

pub(super) enum Operation {
    EffectiveGroup(u32),
    Supplementary(usize,Option<usize>),
    EffectiveUser(u32),
}

pub(super) type Receipt = (Operation,Result<(),i32>);

pub(super) struct State {
    gid: u32,
    uid: u32,
    groups: Seq<u32>,
}

pub(super) closed spec fn after(state: State, observed: Receipt) -> State {
    match observed {
        (Operation::EffectiveGroup(gid),Ok(())) => State { gid,..state },
        (Operation::EffectiveUser(uid),Ok(())) => State { uid,..state },
        (Operation::Supplementary(0,None),Ok(())) => State { groups: Seq::empty(),..state },
        _ => state,
    }
}

pub(super) closed spec fn credentials_at(initial: State, log: Seq<Receipt>) -> State
    decreases log.len(),
{
    if log.len() == 0 { initial }
    else { after(credentials_at(initial,log.drop_last()),log.last()) }
}

spec fn requested(c: Credentials) -> Seq<Operation> {
    let gid = match c.gid {
        Some(gid) => seq![Operation::EffectiveGroup(gid)],
        None => Seq::empty(),
    };
    let uid = match c.uid {
        Some(uid) => seq![Operation::Supplementary(0,None),Operation::EffectiveUser(uid)],
        None => Seq::empty(),
    };
    gid + uid
}

spec fn fatal(event: Receipt) -> Option<i32> {
    match event {
        (Operation::Supplementary(0,None),Err(e)) if e == EPERM => None,
        (_,Err(e)) => Some(e),
        (_,Ok(())) => None,
    }
}

pub(super) closed spec fn completed(c: Credentials, observations: Seq<Receipt>, r: Result<(),i32>) -> bool {
    &&& observations.map_values(|e: Receipt| e.0).is_prefix_of(requested(c))
    &&& forall|i: int| 0 <= i < observations.len() - 1 ==> fatal(#[trigger] observations[i]) is None
    &&& match r {
        Ok(()) => observations.len() == requested(c).len()
            && (observations.len() > 0 ==> fatal(observations.last()) is None),
        Err(e) => observations.len() > 0 && fatal(observations.last()) == Some(e),
    }
}

pub(super) trait Linux {
    spec fn credentials(&self) -> State;
    spec fn trace(&self) -> Seq<Receipt>;

    fn setgid(&mut self,id: u32) -> (r: Result<(),i32>)
        ensures final(self).trace() == old(self).trace().push((Operation::EffectiveGroup(id),r)),
            final(self).credentials() == after(old(self).credentials(),(Operation::EffectiveGroup(id),r));

    fn setgroups(&mut self,count: usize,list: Option<usize>) -> (r: Result<(),i32>)
        requires count == 0, list == None,
        ensures final(self).trace() == old(self).trace().push((Operation::Supplementary(count,list),r)),
            final(self).credentials() == after(old(self).credentials(),(Operation::Supplementary(count,list),r));

    fn setuid(&mut self,id: u32) -> (r: Result<(),i32>)
        ensures final(self).trace() == old(self).trace().push((Operation::EffectiveUser(id),r)),
            final(self).credentials() == after(old(self).credentials(),(Operation::EffectiveUser(id),r));
}

impl Credentials {
    pub(super) fn apply<K: Linux>(&self, io: &mut K) -> (r: Result<(),i32>)
        ensures old(io).trace().is_prefix_of(final(io).trace()),
            completed(*self,final(io).trace().skip(old(io).trace().len() as int),r),
            final(io).credentials() == credentials_at(old(io).credentials(),
                final(io).trace().skip(old(io).trace().len() as int)),
    {
        reveal_with_fuel(credentials_at,4);
        pinned!("credentials")
    }
}

}
