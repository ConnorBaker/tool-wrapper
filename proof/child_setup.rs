//! Refine Rust's fork-child setup through the prepared descriptor and command fields.

use crate::inheritance::{DescriptorTable, after_exec};
use crate::stdio_guard::prepared as guarded;
use crate::{command_setup, native_group, native_pipes, supervised_command};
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
    let ((_,group),_,_,settings) = p.command.fork_fields();
    &&& c0.pid() == c1.pid()
    &&& native_pipes::same_high(c0.table(),c1.table())
    &&& native_pipes::routes(p.config.child.sources(),native_pipes::recorded(c0),
        native_pipes::recorded(c1),replies[0])
    &&& (replies[0] is Ok ==> forall|fd:u32| fd < 3 ==>
        native_pipes::assigned(p.config.child.sources(),fd,p.config.original@,c0.table(),
            #[trigger] after_exec(fd,c1.table())))
    &&& if replies.len() < 2 { i0 == i1 } else {
        let from = i0.credential_log();
        let to = i1.credential_log();
        let observed = to.skip(from.len() as int);
        from.is_prefix_of(to)
            && command_setup::completed(settings.credentials,observed,replies[1])
            && i1.credentials() == command_setup::credentials_at(i0.credentials(),observed)
    }
    &&& if replies.len() < 3 { native_pipes::preserves_launch_context(c0,c1) } else {
        supervised_command::directory_change(c0,c1,settings.cwd,replies[2])
    }
    &&& if replies.len() < 4 { g0 == g1 } else {
        native_group::assigned(g0,g1,group,replies[3])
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
        r is Ok ==> forall|fd:u32| fd < 3 ==>
            native_pipes::assigned(input.config.child.sources(),fd,input.config.original@,old(child).table(),
                #[trigger] after_exec(fd,final(child).table())),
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
    phase!(native_pipes::guarded_remap(child,input.command,input.config.ours,input.config.child,input.config.original))?;
    phase!(input.command.credentials.apply(ids))?;
    phase!(child_cwd(child,input.command.get_cwd()))?;
    phase!(native_group::child_configure(group,input.command))?;
    Ok(())
}

}
