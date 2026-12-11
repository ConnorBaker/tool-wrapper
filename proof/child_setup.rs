//! Refine Rust's fork-child setup through the prepared descriptor and command fields.

use crate::inheritance::{DescriptorTable, after_exec};
use crate::native_invocation::libc;
use crate::stdio_guard::prepared as guarded;
use crate::{command_setup, native_group, native_invocation, native_pipes, supervised_command};
use supervised_command::child_cwd;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub(super) struct Configuration<'a> {
    pub(super) ours: Ghost<native_pipes::StdioPipes>,
    pub(super) child: &'a native_pipes::ChildPipes,
    pub(super) original: Ghost<DescriptorTable>,
}

pub(super) struct Inputs<'a> {
    pub(super) command: &'a native_pipes::Command,
    pub(super) config: Configuration<'a>,
}

pub(super) open spec fn child_prefix(replies: Seq<Result<(),i32>>, result: Result<(),i32>) -> bool {
    &&& 1 <= replies.len() <= 4
    &&& replies.last() == result
    &&& (result is Ok ==> replies.len() == 4)
    &&& forall|i:int| 0 <= i < replies.len()-1 ==> (#[trigger] replies[i]) is Ok
}

pub(super) open spec fn prepared<
    C: native_pipes::ForkChild + supervised_command::Child,
    I: command_setup::Linux,
    G: native_group::Child,
>(
    p: Inputs, c0: &C, c1: &C, i0: &I, i1: &I, g0: &G, g1: &G,
    r: Result<(),i32>,
) -> bool {
    exists|replies: Seq<Result<(),i32>>| #[trigger] child_prefix(replies,r) && effects(
        p,c0,c1,i0,i1,g0,g1,replies)
}

pub(super) open spec fn effects<
    C: native_pipes::ForkChild + supervised_command::Child,
    I: command_setup::Linux,
    G: native_group::Child,
>(
    p: Inputs, c0: &C, c1: &C, i0: &I, i1: &I, g0: &G, g1: &G,
    replies: Seq<Result<(),i32>>,
) -> bool {
    &&& c0.pid() == c1.pid()
    &&& native_pipes::same_high(c0.table(),c1.table())
    &&& native_pipes::routes(p.config.child.sources(),native_pipes::recorded(c0),
        native_pipes::recorded(c1),replies[0])
    &&& (replies[0] is Ok ==> forall|fd:u32| fd < 3 ==>
        #[trigger] after_exec(fd,c1.table()) ==
            native_pipes::operand(p.config.child.sources(),fd,p.config.original@,c0.table()))
    &&& if replies.len() < 2 { i0 == i1 } else {
        let from = i0.credential_log();
        let to = i1.credential_log();
        let observed = to.skip(from.len() as int);
        from.is_prefix_of(to)
            && command_setup::completed(p.command.credentials,observed,replies[1])
            && i1.credentials() == command_setup::credentials_at(i0.credentials(),observed)
    }
    &&& if replies.len() < 3 { native_pipes::preserves_launch_context(c0,c1) } else {
        supervised_command::directory_change(c0,c1,p.command.cwd_bytes(),replies[2])
    }
    &&& if replies.len() < 4 { g0 == g1 } else {
        let pgid = p.command.pgroup->Some_0;
        g1.pid() == g0.pid() && g1.requests() == g0.requests().push((0,pgid))
            && g1.group() == if replies[3] is Err { g0.group() }
                else if pgid == 0 { g0.pid() } else { pgid }
    }
}

pub(super) open spec fn admissible(
    input: Inputs, table: DescriptorTable,
) -> bool {
    &&& native_pipes::prepared_fork(input.command,input.config.ours@,*input.config.child)
    &&& guarded(input.config.original@,table)
    &&& (input.command.cwd_bytes() matches Some(path) ==> !supervised_command::nul(path))
    &&& (input.command.pgroup matches Some(pgid) && pgid >= 0)
}

pub(super) fn prepare<
    C: native_pipes::ForkChild + supervised_command::Child,
    I: command_setup::Linux,
    G: native_group::Child,
>(
    input: Inputs, child: &mut C, ids: &mut I, group: &mut G,
) -> (r: Result<(),i32>)
    requires admissible(input,old(child).table()), old(group).pid() > 0,
    ensures native_pipes::same_high(old(child).table(),final(child).table()),
        final(child).pid() == old(child).pid(),
        final(group).pid() == old(group).pid(),
        prepared(input,old(child),final(child),old(ids),final(ids),old(group),final(group),r),
{
    let ghost mut replies: Seq<Result<(),i32>> = Seq::empty();
    macro_rules! phase {
        ($call:expr) => {{
            proof_decl! { let ghost prior = *child; }
            let reply = $call;
            proof! {
                replies = replies.push(reply);
                if replies.len() == 3 {
                    native_pipes::preserves_remap(&prior,child);
                    assert(supervised_command::directory_change(old(child),child,input.command.cwd_bytes(),reply));
                }
                if reply is Err || replies.len() == 4 {
                    assert(child_prefix(replies,reply));
                    assert(effects(input,old(child),child,old(ids),ids,old(group),group,replies));
                    assert(prepared(input,old(child),child,old(ids),ids,old(group),group,reply));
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
    C: native_pipes::ForkChild + supervised_command::Child, I: command_setup::Linux,
    G: native_group::Child, P: native_invocation::Linux,
>(
    input: Inputs, tail: supervised_command::Dispatch, c0: &C, c1: &C,
    i0: &I, i1: &I, g0: &G, g1: &G, p0: &P, p1: &P, r: Result<(),i32>,
) -> bool {
    ||| r is Err && p0 == p1 && prepared(input,c0,c1,i0,i1,g0,g1,r)
    ||| exists|setup: C, signal: Result<(),i32>|
        prepared(input,c0,&setup,i0,i1,g0,g1,Ok(()))
            && pipe_result(p0,p1,signal)
            && if signal is Err { c1 == &setup && r == signal }
               else { supervised_command::dispatched(&setup,c1,tail,r) }
}

pub(super) fn do_exec<
    C: native_pipes::ForkChild + supervised_command::Child, I: command_setup::Linux,
    G: native_group::Child, P: native_invocation::Linux,
>(
    input: Inputs, tail: supervised_command::Dispatch, child: &mut C,
    ids: &mut I, group: &mut G, pipe: &mut P,
) -> (r: Result<(),i32>)
    requires admissible(input,old(child).table()), old(group).pid() > 0, tail.command == input.command,
        crate::execvp::live_arguments(tail.program@,crate::execvp::argv_words(tail.argv)),
        supervised_command::live_override(tail.env),
        !(old(pipe).errno_state() is Pending), old(pipe).image().1 != libc::SIG_ERR,
    ensures r is Ok ==> supervised_command::successful_replacement(final(child),crate::execvp::argv_words(tail.argv)),
        completed(input,tail,old(child),final(child),old(ids),final(ids),
                       old(group),final(group),old(pipe),final(pipe),r),
{
    include!(concat!(env!("RUST_EXEC_TAIL"), "/child-do-exec.rs"))
}

}
