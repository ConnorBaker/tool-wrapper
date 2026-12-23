//! Linux parent-death registration and the supervised child's return to std.

#[cfg(not(verus_keep_ghost))]
use crate::process::launch;
#[cfg(verus_keep_ghost)]
use crate::{
    inheritance::OpenFile,
    launch, linux_hook_abi as abi,
    native_signals::LinuxSignalIo,
    raw_sigaction::Kernel,
    response_stage::{FdFlags, SetFd, flags, set_descriptor as fcntl_setfd},
    std_command,
};
#[cfg(not(verus_keep_ghost))]
use rustix::io::{FdFlags, fcntl_setfd};
use rustix::process::{Signal, getppid, set_parent_process_death_signal};
use std::{fs::File, io, process::Command};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Only a successful registration permits the namespace-relative query.
// The caller must compare this sample before either restoration.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures abi::registered_parent(r),))]
pub(crate) fn registered_parent() -> io::Result<Option<i32>> {
    let raw = set_parent_process_death_signal(Some(Signal::KILL));
    if let Err(error) = raw {
        let error = io::Error::from(error);
        proof! { assert(abi::reported(raw,Err(error))); }
        return Err(error);
    }
    proof! { assert(abi::reported(raw,Ok(()))); }
    Ok(getppid().map(
        #[cfg_attr(verus_keep_ghost, verus_spec(raw: i32 => ensures raw == crate::std_child::number(pid),))]
        |pid| pid.as_raw_pid(),
    ))
}

verus! {
    // A dispatch supplies a fresh view of the child's signal state. The saved
    // pair names the restoration targets, independently of the live values.
    #[verifier::prophetic]
    pub(super) open spec fn ready<S:Kernel,const MUSL:bool,D:SetFd,F: Fn()->(LinuxSignalIo<S,MUSL>,D)>(
        sample: &F,
    ) -> bool {
        &&& (*sample).requires(())
        &&& forall|io:(LinuxSignalIo<S,MUSL>,D)| #[trigger] (*sample).ensures((),io) ==>
            io.0.native is Some
    }

    pub(super) open spec fn returned_step(reply:io::Result<()>) -> io::Result<launch::ChildStep> {
        match reply { Err(e) => Err(e), Ok(()) => Ok(launch::ChildStep::Exec) }
    }

    // The optional single-owner action uses the same pass law as staged
    // inputs. A failed pass leaves the sampled child signals untouched.
    #[verifier::prophetic]
    pub(super) open spec fn returned<S:Kernel,const MUSL:bool,D:SetFd,F:Fn()->(LinuxSignalIo<S,MUSL>,D)>(
        setup:&launch::ChildSetup, owner:&Option<File>, sample:&F, start:(LinuxSignalIo<S,MUSL>,D),
        finish:(LinuxSignalIo<S,MUSL>,D), reply:io::Result<()>,
    ) -> bool {
        let (before,files) = start;
        let (signals,after) = finish;
        let calls = flags(after.history()).skip(files.history().len() as int);
        &&& (*sample).ensures((),start)
        &&& before.native is Some && crate::native_commit::retains(&files,&after)
        &&& match *owner {
            Some(file) => crate::inheritance::enabled(seq![file],files.table(),after.table(),calls,crate::inheritance::enable_reply(calls)),
            None => files == after,
        }
        &&& match crate::inheritance::enable_reply(calls) {
            Err(e) => e is Os && signals == before && (reply matches Err(error) && std_command::errno(&error)==Some(e->Os_0)),
            Ok(()) => exists|parent:io::Result<Option<i32>>|
                #[trigger] launch::child_decision(setup,parent,&before,&signals,returned_step(reply)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures std_command::registered(old(command),final(command),std_command::callbacks(final(command)).last()),
        ready(&sample) ==> std_command::callback_ready(std_command::callbacks(final(command)).last()),
        forall|reply:io::Result<()>| #[trigger] std_command::callback_returned(std_command::callbacks(final(command)).last(),reply) ==>
            exists|a:(LinuxSignalIo<S,MUSL>,D),b:(LinuxSignalIo<S,MUSL>,D)| #[trigger] returned(&setup,&owner,&sample,a,b,reply),
))]
#[inline]
pub(crate) fn install<
    #[cfg(verus_keep_ghost)] S: Kernel,
    #[cfg(verus_keep_ghost)] const MUSL: bool,
    #[cfg(verus_keep_ghost)] D: SetFd,
    #[cfg(verus_keep_ghost)] F: Fn() -> (LinuxSignalIo<S, MUSL>, D) + Send + Sync + 'static,
>(
    command: &mut Command,
    setup: launch::ChildSetup,
    owner: Option<File>,
    #[cfg(verus_keep_ghost)] sample: F,
) {
    let callback = verus_exec_expr! {
        move || -> (reply: io::Result<()>)
            requires (ready(&sample)),
            ensures (exists|a:(LinuxSignalIo<S,MUSL>,D),b:(LinuxSignalIo<S,MUSL>,D)| #[trigger] returned(&setup,&owner,&sample,a,b,reply)),
        {
            #[cfg(verus_keep_ghost)]
            let (mut signals, mut files) = sample();
            proof_decl! { let ghost start = (signals,files); }
            if let Some(file) = &owner {
                let attempt = with_actor!((&mut files), fcntl_setfd(file, FdFlags::empty()));
                proof! {
                    let calls = flags(files.history()).skip(start.1.history().len() as int);
                    assert(calls =~= seq![(file.slot(),attempt)]);
                    let table = start.1.table();
                    assert(table =~= crate::inheritance::after_pass::<crate::native_wait::Error>(table,Seq::empty(),false));
                    crate::inheritance::extend(table,table,Seq::empty(),file.slot(),false,attempt);
                    assert(crate::inheritance::enabled(seq![*file],start.1.table(),files.table(),calls,attempt));
                }
                #[cfg(verus_keep_ghost)]
                let attempt = crate::native_signals::callback_result(attempt);
                proof! {
                    if attempt is Err { assert(returned(&setup,&owner,&sample,start,(signals,files),attempt)); }
                }
                attempt?;
            }
            proof! {
                let calls = flags(files.history()).skip(start.1.history().len() as int);
                assert(crate::inheritance::enable_reply(calls) is Ok);
            }
            let parent = registered_parent();
            let decision = launch::before_exec(parent, #[cfg(verus_keep_ghost)] &mut signals, &setup);
            let reply = match decision {
                Err(error) => Err(error),
                Ok(launch::ChildStep::Exec) => Ok(()),
                // SAFETY: The child terminates without returning to std's exec path.
                Ok(launch::ChildStep::Exit(code)) => unsafe { libc::_exit(code) },
            };
            proof! {
                assert(start.0.native is Some);
                assert(launch::child_decision(&setup,parent,&start.0,&signals,returned_step(reply)));
                assert(returned(&setup,&owner,&sample,start,(signals,files),reply));
            }
            reply
        }
    };
    // SAFETY: The hook owns its duplicate and saved pair. After fork it only
    // clears CLOEXEC, registers parent death, samples getppid, restores signals
    // or calls _exit. The parent never clears its own flag.
    unsafe {
        launch::register_hook(command, callback);
    }
}
