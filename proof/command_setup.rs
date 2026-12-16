//! Refine the supported stable credential setup in Rust's native launcher.

use vstd::prelude::*;

const EPERM: i32 = 1;

verus! {

#[derive(Clone, Copy)]
pub(super) struct Credentials {
    pub(super) gid: Option<u32>,
    pub(super) uid: Option<u32>,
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
    type Frame;
    spec fn credentials(&self) -> State;
    spec fn credential_log(&self) -> Seq<Receipt>;
    spec fn credential_frame(&self) -> Self::Frame;

    fn apply_credentials(&mut self, credentials: &Credentials) -> (r: Result<(),i32>)
        ensures final(self).credential_frame() == old(self).credential_frame(),
            old(self).credential_log().is_prefix_of(final(self).credential_log()),
            completed(*credentials,final(self).credential_log().skip(old(self).credential_log().len() as int),r),
            final(self).credentials() == credentials_at(old(self).credentials(),
                final(self).credential_log().skip(old(self).credential_log().len() as int));

}

impl Credentials {
    pub(super) fn apply<K: Linux>(&self, io: &mut K) -> (r: Result<(),i32>)
        ensures final(io).credential_frame() == old(io).credential_frame(),
            old(io).credential_log().is_prefix_of(final(io).credential_log()),
            completed(*self,final(io).credential_log().skip(old(io).credential_log().len() as int),r),
            final(io).credentials() == credentials_at(old(io).credentials(),
                final(io).credential_log().skip(old(io).credential_log().len() as int)),
    {
        io.apply_credentials(self)
    }
}

}
