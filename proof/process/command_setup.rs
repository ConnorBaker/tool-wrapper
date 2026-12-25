//! Refine the supported stable credential setup in Rust's native launcher.

use vstd::prelude::*;

pub(super) const EPERM: i32 = 1;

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

pub(super) proof fn failed(c:Credentials, log:Seq<Receipt>, errno:i32)
    requires completed(c,log,Err(errno)),
    ensures log.len() > 0, log.last().1 == Err(errno),
        log.last().0 is Supplementary ==> errno != EPERM,
{
    let requested = requested(c);
    let ops = log.map_values(|e:Receipt| e.0);
    assert(ops.last() == requested[log.len()-1]);
    assert(0 <= log.len()-1 < 3);
    assert(log.len() == 1 || log.len() == 2 || log.len() == 3);
}

pub(super) proof fn inherit_credentials(c:Credentials, log:Seq<Receipt>, result:Result<(),i32>)
    requires c.uid is None, c.gid is None, completed(c,log,result),
    ensures log.len() == 0, result == Ok(()),
{
    assert(result is Ok);
    assert(result->Ok_0 == ());
}

pub(super) trait Linux {
    spec fn credentials(&self) -> State;
    spec fn credential_log(&self) -> Seq<Receipt>;
}

}
