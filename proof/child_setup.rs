//! std prepares the same streams, credentials, directory and group after fork and in place.
use crate::launch_channel::ForkOrigin;
use crate::native_pipes::native_parent::CallerHooks;
use crate::{command_setup, native_group, native_pipes, supervised_command};
use vstd::prelude::*;

verus! {

pub(super) enum Step { Streams, Credentials, Directory, Group }
pub(super) type Failure = (Step,i32);

// The first failure determines the whole prefix. A step before it succeeded.
// A step after it cannot change even the corresponding observation log.
pub(super) open spec fn reply(stop:Option<Failure>, step:Step) -> Result<(),i32> {
    match stop { Some((at,e)) if at == step => Err(e), _ => Ok(()) }
}

pub(super) open spec fn prepared<C:CallerHooks + command_setup::Linux + native_group::Child>(
    origin:ForkOrigin, before:&C, after:&C, stop:Option<Failure>,
) -> bool {
    &&& before.child_birth() == Some(origin.0) && after.child_birth() == Some(origin.0)
    &&& before.pid() == origin.0.1
    &&& prefix(&origin.5,origin.1.0.1,origin.1.3,before,after,stop)
}

pub(super) open spec fn prefix<C:CallerHooks + command_setup::Linux + native_group::Child>(
    streams:&native_pipes::ChildPipes, group:Option<i32>, settings:native_pipes::ChildSettings,
    before:&C, after:&C, stop:Option<Failure>,
) -> bool {
    let log = before.credential_log();
    let observed = after.credential_log().skip(log.len() as int);
    &&& before.pid() == after.pid()
    &&& native_pipes::routes(streams.sources(),native_pipes::recorded(before),
        native_pipes::recorded(after),reply(stop,Step::Streams))
    &&& if stop matches Some((Step::Streams,_)) {
        after.credential_log() == log && after.credentials() == before.credentials()
    } else {
        log.is_prefix_of(after.credential_log())
            && command_setup::completed(settings.credentials,observed,reply(stop,Step::Credentials))
            && after.credentials() == command_setup::credentials_at(before.credentials(),observed)
    }
    &&& if stop matches Some((Step::Streams | Step::Credentials,_)) {
        native_pipes::preserves_launch_context(before,after)
    } else { supervised_command::directory_change(before,after,settings.cwd,reply(stop,Step::Directory)) }
    &&& if stop matches Some((Step::Streams | Step::Credentials | Step::Directory,_)) {
        after.group() == before.group() && after.assignments() == before.assignments()
    } else { native_group::assigned(before,after,group,reply(stop,Step::Group)) }
}

}
