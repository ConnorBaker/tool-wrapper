//! Choose the child's launch group and the corresponding forwarding policy.

#[cfg(verus_keep_ghost)]
use crate::{
    installed_open::slot,
    native_commit::{current_slots, retain},
    native_group as tty,
};
use std::{
    fs::{File, OpenOptions},
    io,
    os::unix::fs::OpenOptionsExt,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
pub(super) enum Group {
    Shared(i32),
    ChildLed,
}

verus! {
    impl Group {
        pub(super) open spec fn configured(self) -> i32 {
            match self { Self::Shared(pgid) => pgid, Self::ChildLed => 0 }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Group {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (self is Shared),))]
    pub(super) fn shared(self) -> bool {
        matches!(self, Self::Shared(_))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.configured(),
    ))]
    pub(super) fn argument(self) -> i32 {
        match self {
            Self::Shared(pgid) => pgid,
            Self::ChildLed => 0,
        }
    }
}

// The three system queries are checked at their compiled call sites.
// An inherited group may have no number in this PID namespace.
#[cfg(not(verus_keep_ghost))]
fn process_group() -> i32 {
    // SAFETY: getpgrp has no arguments. Preserve a zero result.
    unsafe { libc::getpgrp() }
}

#[cfg(not(verus_keep_ghost))]
fn foreground_group(tty: &File) -> Option<i32> {
    rustix::termios::tcgetpgrp(tty)
        .ok()
        .map(rustix::process::Pid::as_raw_pid)
}

#[cfg(not(verus_keep_ghost))]
fn terminal_stream(fd: i32) -> bool {
    // SAFETY: the raw query also accepts vacant slots, returning EBADF.
    unsafe { libc::tcgetpgrp(fd) > 0 }
}

#[cfg(verus_keep_ghost)]
use tty::{Observed, foreground_group, process_group, terminal_stream};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures tty::streams(old(io),final(io),r),
))]
fn probe_standard<#[cfg(verus_keep_ghost)] K: Observed>(
    #[cfg(verus_keep_ghost)] io: &mut K,
) -> bool {
    proof! { broadcast use tty::join_queries; }
    with_actor!(io, terminal_stream(2))
        || with_actor!(io, terminal_stream(0))
        || with_actor!(io, terminal_stream(1))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures tty::selected(old(io),final(io),r),
        r matches Group::Shared(pgid) ==> pgid > 0,
))]
pub(super) fn choose<#[cfg(verus_keep_ghost)] K: Observed>(
    #[cfg(verus_keep_ghost)] io: &mut K,
) -> Group {
    let reply = open_tty();
    #[cfg(verus_keep_ghost)]
    io.observe_tty_open(verus_exec_expr!(Ghost(&reply)));
    proof_decl! { let ghost opened = *io; let ghost result = reply; }
    let Some(tty) = reply.ok() else {
        proof! { assert(tty::interval(old(io),io,Group::ChildLed,(opened,result,opened,opened))); }
        return Group::ChildLed;
    };
    proof! {
        broadcast use tty::join_queries;
        assert(current_slots(io).remove(slot(&tty) as u32) =~= current_slots(old(io)));
    }
    let pgid = with_actor!(io, process_group());
    let visible = pgid > 0;
    let foreground = if visible {
        with_actor!(io, foreground_group(&tty))
    } else {
        None
    };
    proof_decl! { let ghost observed = *io; }
    proof! { retain(old(io),&opened,io); }
    #[cfg(verus_keep_ghost)]
    let fd = std::os::fd::AsRawFd::as_raw_fd(&tty);
    drop(tty);
    proof! { io.descriptor_cut(); }
    #[cfg(verus_keep_ghost)]
    crate::native_stdio_guard::close_owned(io, fd);
    proof_decl! { let ghost closed = *io; }
    proof! { retain(old(io),&observed,io); }
    // A background job on a terminal can be foregrounded by its shell.
    let selected = if visible && (foreground == Some(pgid) || with_actor!(io, probe_standard())) {
        Group::Shared(pgid)
    } else {
        Group::ChildLed
    };
    proof! {
        if visible && foreground != Some(pgid) { retain(old(io),&closed,io); }
        assert(tty::interval(old(io),io,selected,(opened,result,observed,closed)));
    }
    selected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    crate::std_command::group_requested(old(command),final(command),group.configured()),
))]
pub(super) fn configure(command: &mut std::process::Command, group: Group) {
    use std::os::unix::process::CommandExt;
    command.process_group(group.argument());
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const NOCTTY: i32 = 256;

#[cfg(not(verus_keep_ghost))]
const _: () = {
    assert!(NOCTTY == libc::O_NOCTTY);
};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures crate::std_terminal::returned(b"/dev/tty"@,true,256,r),
))]
#[inline]
fn open_tty() -> io::Result<File> {
    let path = "/dev/tty";
    proof! {
        reveal_strlit("/dev/tty");
        reveal_byteslit(b"/dev/tty");
        crate::std_terminal::string_path(path);
        vstd::string::is_ascii_spec_bytes(path);
        assert(crate::std_terminal::pathname(path)->Some_0 =~= b"/dev/tty"@);
    }
    OpenOptions::new()
        .read(true)
        .custom_flags(NOCTTY)
        .open(path)
}
