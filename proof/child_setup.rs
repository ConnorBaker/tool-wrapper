//! Returning prefix of the pinned std child's preparation before the first hook.
use crate::launch_channel::ForkOrigin;
use crate::native_pipes::native_parent::CallerHooks;
use crate::{command_setup, native_group, native_pipes, supervised_command};
use vstd::prelude::*;

verus! {

// The snapshots belong to one child, after closing the channel reader.
// Stream placement follows from the ordered move log, including on retry.
pub(super) open spec fn prepared<C:CallerHooks + command_setup::Linux + native_group::Child>(
    origin:ForkOrigin, before:&C, after:&C, replies:Seq<Result<(),i32>>, result:Result<(),i32>,
) -> bool {
    let ((_,group),_,_,settings) = origin.1;
    let log = before.credential_log();
    let observed = after.credential_log().skip(log.len() as int);
    &&& before.child_birth() == Some(origin.0) && after.child_birth() == Some(origin.0)
    &&& before.pid() == origin.0.1 && after.pid() == origin.0.1
    &&& 1 <= replies.len() <= 4 && replies.last() == result
    &&& result is Ok ==> replies.len() == 4
    &&& forall|i:int| 0 <= i < replies.len()-1 ==> #[trigger] replies[i] == Ok(())
    &&& native_pipes::routes(origin.5.sources(),native_pipes::recorded(before),
        native_pipes::recorded(after),replies[0])
    &&& if replies.len() < 2 {
        after.credential_log() == log && after.credentials() == before.credentials()
    } else {
        log.is_prefix_of(after.credential_log())
            && command_setup::completed(settings.credentials,observed,replies[1])
            && after.credentials() == command_setup::credentials_at(before.credentials(),observed)
    }
    &&& if replies.len() < 3 { native_pipes::preserves_launch_context(before,after) }
        else { supervised_command::directory_change(before,after,settings.cwd,replies[2]) }
    &&& if replies.len() < 4 {
        after.group() == before.group() && after.assignments() == before.assignments()
    } else { native_group::assigned(before,after,group,replies[3]) }
}

}
