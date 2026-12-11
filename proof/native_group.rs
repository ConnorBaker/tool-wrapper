//! Refine the launch-group law to Linux terminal observations and Rust's group request.

use crate::group::{self, Group, Stream, Terminal};
use crate::native_invocation::Running;
use crate::native_pipes::Command;
use std::ffi::c_int;
use vstd::prelude::*;

include!(concat!(env!("NATIVE_GROUP"), "/constants.rs"));
include!(concat!(env!("NATIVE_GROUP"), "/streams.rs"));

verus! {

pub(super) enum Probe {
    Opened(i32),
    Standard(i32),
}

spec fn stream_fd(stream: Stream) -> i32 {
    match stream {
        Stream::Stderr => 2,
        Stream::Stdin => 0,
        Stream::Stdout => 1,
    }
}

pub(super) trait Linux {
    spec fn terminal(&self) -> Result<i32,i32>;
    spec fn local_group(&self) -> i32;
    spec fn foreground_group(&self, fd: Probe) -> Result<i32,i32>;

    fn open(&self, path: &str, flags: i32) -> (r: Result<i32,i32>)
        requires path@ == "/dev/tty"@, flags == 524544,
        ensures r == self.terminal(), r matches Ok(fd) ==> fd >= 0;

    fn getpgid(&self, pid: i32) -> (r: i32)
        requires pid == 0,
        ensures r == self.local_group();

    fn ioctl(&self, fd: Probe, request: i32) -> (r: Result<i32,i32>)
        requires request == 21519,
        ensures r == self.foreground_group(fd), r matches Ok(pgid) ==> pgid >= 0;
}

spec fn decoded(sample: Result<i32,i32>) -> Result<i32,i32> {
    match sample {
        Ok(0) => Err(95),
        _ => sample,
    }
}

spec fn tty_group(sample: Result<i32,i32>) -> Option<i32> {
    match sample {
        Ok(pgid) if pgid > 0 => Some(pgid),
        _ => None,
    }
}

pub(super) struct Parent<K>(pub(super) K);

// The flags always come from the read-only, non-creating builder.
struct Options<'a,K> {
    kernel: &'a K,
    read: bool,
    custom_flags: i32,
}

impl<'a,K:Linux> Options<'a,K> {
    fn new(kernel: &'a K) -> (r: Self)
        ensures r.kernel == kernel, !r.read, r.custom_flags == 0,
    {
        Self { kernel,read:false,custom_flags:0 }
    }

    fn read(self, read: bool) -> (r: Self)
        ensures r == (Self { read,..self }),
    {
        Self { read,..self }
    }

    fn custom_flags(self, custom_flags: i32) -> (r: Self)
        ensures r == (Self { custom_flags,..self }),
    {
        Self { custom_flags,..self }
    }

    fn open(self, path: &str) -> (r: Result<i32,i32>)
        requires self.read, self.custom_flags == 256, path@ == "/dev/tty"@,
        ensures r == self.kernel.terminal(),
    {
        let opts = self;
        include!(concat!(env!("NATIVE_GROUP"), "/open.rs"))
    }
}

impl<K:Linux> Terminal for Parent<K> {
    type Handle = i32;

    closed spec fn tty(&self) -> Option<i32> {
        match self.0.terminal() { Ok(fd) => Some(fd), _ => None }
    }
    closed spec fn pgid(&self) -> i32 {
        self.0.local_group()
    }
    closed spec fn foreground(&self, tty: i32) -> Option<i32> {
        tty_group(self.0.foreground_group(Probe::Opened(tty)))
    }
    closed spec fn interactive(&self, stream: Stream) -> bool {
        tty_group(self.0.foreground_group(Probe::Standard(stream_fd(stream)))) is Some
    }

    fn open_tty(&self) -> Option<i32> {
        include!(concat!(env!("NATIVE_GROUP"), "/open_tty.rs"))
    }
    fn process_group(&self) -> i32 {
        include!(concat!(env!("NATIVE_GROUP"), "/process_group.rs"))
    }
    fn foreground_group(&self, tty: i32) -> Option<i32> {
        include!(concat!(env!("NATIVE_GROUP"), "/foreground_group.rs"))
    }
    fn terminal_stream(&self, stream: Stream) -> bool {
        include!(concat!(env!("NATIVE_GROUP"), "/terminal_stream.rs"))
    }
}

pub(super) trait Child: Running {
    type Frame;
    spec fn group_frame(&self) -> Self::Frame;
    spec fn group(&self) -> i32;
    spec fn requests(&self) -> Seq<(i32,i32)>;

    fn setpgid(&mut self, pid: i32, pgid: i32) -> (r: Result<(),i32>)
        requires pid == 0, old(self).pid() > 0,
        ensures final(self).pid() == old(self).pid(),
            final(self).group_frame() == old(self).group_frame(),
            pgid < 0 ==> r == Err(EINVAL),
            final(self).requests() == old(self).requests().push((pid,pgid)),
            final(self).group() == if r is Ok {
                if pgid == 0 { old(self).pid() } else { pgid }
            } else { old(self).group() };
}

}

#[verus_spec(r => ensures r == io.local_group(),)]
fn getpgrp<K: Linux>(io: &K) -> i32 {
    include!(concat!(env!("NATIVE_GROUP"), "/pgrp.rs"))
}

#[verus_spec(r =>
    ensures r == decoded(io.foreground_group(fd)),
        match r {
            Ok(pgid) => pgid > 0 && tty_group(io.foreground_group(fd)) == Some(pgid),
            Err(_) => tty_group(io.foreground_group(fd)) is None,
        },
)]
fn tcgetpgrp<K: Linux>(io: &K, fd: Probe) -> Result<i32, i32> {
    include!(concat!(env!("NATIVE_GROUP"), "/ioctl.rs"))
}

#[verus_spec(ensures *final(command) == (Command { pgroup: Some(pgroup), ..*old(command) }),)]
fn process_group(command: &mut Command, pgroup: i32) {
    include!(concat!(env!("NATIVE_GROUP"), "/set-group.rs"));
}

#[verus_spec(ensures *final(command) == (Command { pgroup: Some(pgid), ..*old(command) }),)]
pub(super) fn configure(command: &mut Command, pgid: i32) {
    include!(concat!(env!("NATIVE_GROUP"), "/configure.rs"));
}

#[verus_spec(r =>
    ensures r == group::chosen(io), final(command).pgroup == Some(r.configured()),
        r matches Group::Shared(pgid) ==> pgid > 0,
)]
fn choose_and_configure<K: Linux>(io: &Parent<K>, command: &mut Command) -> Group {
    include!(concat!(env!("NATIVE_GROUP"), "/choose.rs"))
}

#[verus_spec(r =>
    requires old(io).pid() > 0,
    ensures final(io).pid() == old(io).pid(), final(io).group_frame() == old(io).group_frame(),
        match command.pgroup {
            None => r == Ok(()) && final(io).group() == old(io).group()
                && final(io).requests() == old(io).requests(),
            Some(pgid) => final(io).requests() == old(io).requests().push((0,pgid))
                && (pgid < 0 ==> r == Err(EINVAL))
                && final(io).group() == if r is Ok {
                    if pgid == 0 { old(io).pid() } else { pgid }
                } else { old(io).group() },
        },
)]
pub(super) fn child_configure<K: Child>(io: &mut K, command: &Command) -> Result<(), i32> {
    include!(concat!(env!("NATIVE_GROUP"), "/child.rs"))
}

// Fork preserves the stored field. This boundary ends at Rust's returning
// setpgid call, before later command options, hooks, or the vendor can act.
#[verus_spec(r =>
    requires old(child).pid() > 0,
    ensures r.0 == group::chosen(parent),
        final(child).requests() == old(child).requests().push((0,r.0.configured())),
        final(child).group() == match r.1 {
            Ok(()) => match r.0 { Group::Shared(pgid) => pgid, Group::ChildLed => old(child).pid() },
            Err(_) => old(child).group(),
        },
)]
fn configured_child<P: Linux, C: Child>(
    parent: &Parent<P>,
    command: &mut Command,
    child: &mut C,
) -> (Group, Result<(), i32>) {
    let choice = choose_and_configure(parent, command);
    let outcome = child_configure(child, command);
    (choice, outcome)
}
