//! Refine Rust's fork-child setup through the prepared descriptor and command fields.

use crate::inheritance::{DescriptorTable, after_exec};
use crate::native_invocation::libc;
use crate::stdio_guard::prepared as guarded;
use crate::{command_setup, native_group, native_invocation, native_pipes, supervised_command};
use supervised_command::child_cwd;
use vstd::prelude::*;

verus! {

pub(super) struct Inputs<'a> {
    pub(super) command: &'a native_pipes::Command,
    pub(super) ours: Ghost<native_pipes::StdioPipes>,
    pub(super) child: &'a native_pipes::ChildPipes,
    pub(super) original: Ghost<DescriptorTable>,
    pub(super) credentials: &'a command_setup::Credentials,
    pub(super) cwd: Option<&'a [u8]>,
}

pub(super) open spec fn child_prefix(replies: Seq<Result<(),i32>>, result: Result<(),i32>) -> bool {
    &&& 1 <= replies.len() <= 4
    &&& replies.last() == result
    &&& (result is Ok ==> replies.len() == 4)
    &&& forall|i:int| 0 <= i < replies.len()-1 ==> (#[trigger] replies[i]) is Ok
}

pub(super) open spec fn prepared<
    F: native_pipes::ForkChild,
    I: command_setup::Linux,
    D: supervised_command::Child,
    G: native_group::Child,
>(
    p: Inputs, f0: &F, f1: &F, i0: &I, i1: &I, d0: &D, d1: &D, g0: &G, g1: &G,
    r: Result<(),i32>,
) -> bool {
    exists|replies: Seq<Result<(),i32>>| #[trigger] child_prefix(replies,r) && effects(
        p,f0,f1,i0,i1,d0,d1,g0,g1,replies)
}

pub(super) open spec fn effects<
    F: native_pipes::ForkChild,
    I: command_setup::Linux,
    D: supervised_command::Child,
    G: native_group::Child,
>(
    p: Inputs, f0: &F, f1: &F, i0: &I, i1: &I, d0: &D, d1: &D, g0: &G, g1: &G,
    replies: Seq<Result<(),i32>>,
) -> bool {
    &&& native_pipes::same_high(f0.table(),f1.table())
    &&& native_pipes::routes(p.child.sources(),native_pipes::recorded(f0),
        native_pipes::recorded(f1),replies[0])
    &&& (replies[0] is Ok ==> forall|fd:u32| fd < 3 ==>
        #[trigger] after_exec(fd,f1.table()) ==
            native_pipes::operand(p.child.sources(),fd,p.original@,f0.table()))
    &&& if replies.len() < 2 { i0 == i1 } else {
        let from = i0.trace();
        let to = i1.trace();
        let observed = to.skip(from.len() as int);
        from.is_prefix_of(to)
            && command_setup::completed(*p.credentials,observed,replies[1])
            && i1.credentials() == command_setup::credentials_at(i0.credentials(),observed)
    }
    &&& if replies.len() < 3 { d0 == d1 } else {
        supervised_command::cwd_result(d0,d1,p.cwd,replies[2])
    }
    &&& if replies.len() < 4 { g0 == g1 } else {
        let pgid = p.command.pgroup->Some_0;
        g1.pid() == g0.pid() && g1.requests() == g0.requests().push((0,pgid))
            && g1.group() == if replies[3] is Err { g0.group() }
                else if pgid == 0 { g0.pid() } else { pgid }
    }
}

pub(super) open spec fn admissible<F: native_pipes::ForkChild,G: native_group::Child>(
    input: Inputs, fds: &F, group: &G,
) -> bool {
    &&& native_pipes::prepared_fork(input.command,input.ours@,*input.child)
    &&& guarded(input.original@,fds.table())
    &&& (input.cwd matches Some(path) ==> !supervised_command::nul(path@))
    &&& group.pid() > 0
    &&& (input.command.pgroup matches Some(pgid) && pgid >= 0)
}

pub(super) fn prepare<
    F: native_pipes::ForkChild,
    I: command_setup::Linux,
    D: supervised_command::Child,
    G: native_group::Child,
>(
    input: Inputs, fds: &mut F, ids: &mut I, directory: &mut D, group: &mut G,
) -> (r: Result<(),i32>)
    requires admissible(input,old(fds),old(group)),
    ensures native_pipes::same_high(old(fds).table(),final(fds).table()),
        prepared(input,old(fds),final(fds),old(ids),final(ids),
                     old(directory),final(directory),old(group),final(group),r),
{
    let ghost mut replies: Seq<Result<(),i32>> = Seq::empty();
    macro_rules! phase {
        ($call:expr) => {{
            let reply = $call;
            proof! {
                replies = replies.push(reply);
                if reply is Err || replies.len() == 4 {
                    assert(child_prefix(replies,reply));
                    assert(effects(input,old(fds),fds,old(ids),ids,
                                   old(directory),directory,old(group),group,replies));
                    assert(prepared(input,old(fds),fds,old(ids),ids,
                                     old(directory),directory,old(group),group,reply));
                }
            }
            reply
        }};
    }
    include!(concat!(env!("RUST_EXEC_TAIL"), "/child-setup.rs"))
}


spec fn pipe_result<P: native_invocation::Linux>(before: &P, after: &P, r: Result<(),i32>) -> bool {
    &&& after.image().0 == before.image().0
    &&& after.frame() == before.frame()
    &&& after.installed() == before.installed()
    &&& after.image().1 == if r is Ok { libc::SIG_DFL } else { before.image().1 }
    &&& after.errno_state() == match r {
        Ok(()) => native_invocation::Errno::Clear,
        Err(e) => native_invocation::Errno::Read(e),
    }
}

pub(super) closed spec fn completed<
    F: native_pipes::ForkChild, I: command_setup::Linux, D: supervised_command::Child,
    G: native_group::Child, P: native_invocation::Linux,
>(
    input: Inputs, tail: supervised_command::Dispatch, f0: &F, f1: &F,
    i0: &I, i1: &I, d0: &D, d1: &D, g0: &G, g1: &G, p0: &P, p1: &P, r: Result<(),i32>,
) -> bool {
    ||| r is Err && p0 == p1 && prepared(input,f0,f1,i0,i1,d0,d1,g0,g1,r)
    ||| exists|setup: D, signal: Result<(),i32>|
        prepared(input,f0,f1,i0,i1,d0,&setup,g0,g1,Ok(()))
            && pipe_result(p0,p1,signal)
            && if signal is Err { d1 == &setup && r == signal }
               else { supervised_command::dispatched(&setup,d1,tail,r) }
}

pub(super) fn do_exec<
    F: native_pipes::ForkChild, I: command_setup::Linux, D: supervised_command::Child,
    G: native_group::Child, P: native_invocation::Linux,
>(
    input: Inputs, tail: supervised_command::Dispatch, fds: &mut F,
    ids: &mut I, directory: &mut D, group: &mut G, pipe: &mut P,
) -> (r: Result<(),i32>)
    requires admissible(input,old(fds),old(group)), tail.command == input.command,
        !(old(pipe).errno_state() is Pending), old(pipe).image().1 != libc::SIG_ERR,
    ensures native_pipes::same_high(old(fds).table(),final(fds).table()),
        completed(input,tail,old(fds),final(fds),old(ids),final(ids),
                       old(directory),final(directory),old(group),final(group),
                       old(pipe),final(pipe),r),
{
    include!(concat!(env!("RUST_EXEC_TAIL"), "/child-do-exec.rs"))
}

}
