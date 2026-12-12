//! The packaged entry's Rust startup, after the ordinary libc constructors.

use crate::inheritance::{Descriptor, DescriptorTable};
use crate::native_invocation::libc::{SIG_DFL, SIG_ERR, SIG_IGN, SIGPIPE};
use crate::native_invocation::{Errno, Linux, exec_frame, pipe_attempt};
use vstd::prelude::*;

#[verus_verify]
#[path = "rust_environment.rs"]
pub(crate) mod environment;

mod posix {
    include!(concat!(env!("MUSL_STARTUP"), "/startup_errno.rs"));
    include!(concat!(env!("MUSL_STARTUP"), "/startup_os_constants.rs"));
}
mod sigpipe {
    use vstd::prelude::*;
    verus! {
        pub(super) const DEFAULT: u8 = include!(concat!(env!("MUSL_STARTUP"), "/sigpipe_DEFAULT.rs"));
        pub(super) const INHERIT: u8 = include!(concat!(env!("MUSL_STARTUP"), "/sigpipe_INHERIT.rs"));
        pub(super) const SIG_IGN: u8 = include!(concat!(env!("MUSL_STARTUP"), "/sigpipe_SIG_IGN.rs"));
        pub(super) const SIG_DFL: u8 = include!(concat!(env!("MUSL_STARTUP"), "/sigpipe_SIG_DFL.rs"));
    }
}
use posix::*;

verus! {
    pub(crate) open spec fn startup_stdio(entry: DescriptorTable, runtime: DescriptorTable) -> bool {
        forall|fd: u32| fd < 3 && entry.contains_key(fd) ==> #[trigger] runtime.contains_key(fd)
            && runtime[fd].description == entry[fd].description && !runtime[fd].close_on_exec
    }

    pub(crate) open spec fn repairs(entry: DescriptorTable, current: DescriptorTable) -> bool {
        &&& forall|fd: u32| #[trigger] entry.contains_key(fd) ==>
            current.contains_key(fd) && current[fd] == entry[fd]
        &&& forall|fd: u32| #[trigger] current.contains_key(fd) && !entry.contains_key(fd) ==>
            fd < 3 && !current[fd].close_on_exec
    }

    proof fn compose_repairs(a: DescriptorTable, b: DescriptorTable, c: DescriptorTable)
        requires repairs(a,b), repairs(b,c),
        ensures repairs(a,c),
    {
        assert forall|fd: u32| #[trigger] c.contains_key(fd) && !a.contains_key(fd) implies
            fd < 3 && !c[fd].close_on_exec by {
            if b.contains_key(fd) { assert(c[fd] == b[fd]); }
        }
    }

    pub(crate) open spec fn allocated(before: DescriptorTable, after: DescriptorTable, raw: i32, description: int) -> bool {
        let fd = raw as u32;
        &&& raw >= 0
        &&& !before.contains_key(fd)
        &&& forall|k: u32| k < fd ==> #[trigger] before.contains_key(k)
        &&& after == before.insert(fd, Descriptor { description, close_on_exec: false })
    }

    pub(crate) enum Fatal {
        Poll(i32),
        DevNull,
        Sigpipe,
        Stack,
    }

    // Only the last potentially fatal initialization operation matters.
    // Poll retry and fallback are decisions of Rust, absent from this record.
    pub(crate) enum Check {
        Poll(Result<[i32; 3],i32>),
        Open(Result<i32,i32>),
        Stack(bool),
    }

    // Only a terminal descriptor repair error prevents the one startup
    // signal request. Rust aborts on SIG_ERR without reading errno.
    pub(crate) open spec fn setup<R:Linux>(before:&R,after:&R,reply:Result<(),Fatal>)->bool {
        match reply {
            Err(Fatal::Poll(_)) | Err(Fatal::DevNull) =>
                after.pipe_calls()==before.pipe_calls() && after.image().1==before.image().1,
            Err(Fatal::Sigpipe) =>
                pipe_attempt(before,after,SIG_IGN,false) && after.image().1==before.image().1,
            _ => pipe_attempt(before,after,SIG_IGN,true) && after.image().1==SIG_IGN,
        }
    }

    pub(crate) open spec fn initialized<R: Runtime>(io:&R, reply:Result<(),Fatal>) -> bool {
        match reply {
            Err(Fatal::Poll(e)) => io.last_check() == Some(Check::Poll(Err(e)))
                && e != EINTR && e != EINVAL && e != EAGAIN && e != ENOMEM,
            Err(Fatal::DevNull) => io.last_check() matches Some(Check::Open(Err(_))),
            Err(Fatal::Sigpipe) => io.pipe_calls().len()>0 && io.pipe_calls().last()==(SIG_IGN,SIG_ERR),
            Err(Fatal::Stack) => io.last_check() == Some(Check::Stack(false)),
            Ok(()) => io.last_check() == Some(Check::Stack(true)),
        }
    }

    pub(crate) struct PollFd {
        pub(crate) fd: u32,
        pub(crate) events: i32,
        pub(crate) revents: i32,
    }

    pub(crate) open spec fn same_process<R:Linux>(before:&R,after:&R)->bool {
        &&& exec_frame(before)==exec_frame(after)
        &&& before.installed()==after.installed()
        &&& (before.errno_state() is Pending)==(after.errno_state() is Pending)
        &&& before.pipe_calls()==after.pipe_calls()
    }

    pub(crate) trait Runtime: Linux + Sized {
        spec fn last_check(&self) -> Option<Check>;
        fn poll(&mut self, slots: [PollFd; 3], count: usize, timeout: i32) -> (reply: Result<[i32; 3],i32>)
            requires count == 3, timeout == 0,
                forall|i: int| 0 <= i < 3 ==> (#[trigger] slots[i]).fd == i && slots[i].events == 0 && slots[i].revents == 0,
            ensures state_frame(old(self), final(self)), final(self).image().0 == old(self).image().0,
                reply matches Err(errno) && errno == EINTR ==> final(self).interrupts() < old(self).interrupts(),
                reply matches Ok(events) ==> forall|i: int| 0 <= i < 3 ==>
                    (((#[trigger] events[i]) & POLLNVAL) == 0) == old(self).image().0.contains_key(i as u32),
                final(self).last_check() == Some(Check::Poll(reply)),
            no_unwind;

        fn getfd(&mut self, fd: u32, command: i32) -> (reply: Result<i32,i32>)
            requires fd < 3, command == F_GETFD,
            ensures state_frame(old(self), final(self)), final(self).image().0 == old(self).image().0,
                reply == Err(EBADF) ==> !old(self).image().0.contains_key(fd),
                reply is Ok ==> old(self).image().0.contains_key(fd),
            no_unwind;

        fn dup(&mut self, fd: i32) -> (reply: Result<i32,i32>)
            requires fd >= 0, old(self).image().0.contains_key(fd as u32),
            ensures state_frame(old(self), final(self)),
                reply is Err ==> final(self).image().0 == old(self).image().0,
                reply matches Ok(raw) ==> allocated(old(self).image().0,final(self).image().0,raw,
                    old(self).image().0[fd as u32].description),
            no_unwind;

        fn open(&mut self, path: &str, flags: i32, mode: i32) -> (reply: Result<i32,i32>)
            requires path@ == "/dev/null"@, flags == O_RDWR, mode == 0,
            ensures state_frame(old(self), final(self)),
                reply is Err ==> final(self).image().0 == old(self).image().0,
                reply matches Ok(raw) ==> allocated(old(self).image().0,final(self).image().0,raw,
                    final(self).image().0[raw as u32].description),
                final(self).last_check() == Some(Check::Open(reply)),
            no_unwind;

        fn set_main_thread(&mut self)
            ensures state_frame(old(self), final(self)), final(self).image().0 == old(self).image().0,
            no_unwind;

        fn set_broken_pipe_used(&mut self)
            ensures final(self).startup().broken_pipe_used, final(self).image().0 == old(self).image().0,
                same_process(old(self),final(self)),
                final(self).image().1 == old(self).image().1,
                final(self).startup().arguments == old(self).startup().arguments, final(self).startup().entered == old(self).startup().entered,
            no_unwind;

        fn stack_overflow(&mut self) -> (reply: Result<(),Fatal>)
            ensures state_frame(old(self), final(self)), final(self).image().0 == old(self).image().0,
                reply is Err ==> reply == Err(Fatal::Stack),
                final(self).last_check() == Some(Check::Stack(reply is Ok)),
            no_unwind;

        // The exclusive borrow identifies the two stable std argument cells
        // in this single-threaded startup phase. Their source performs the stores.
        fn argument_cells(&mut self) -> (cells: &mut crate::native_arguments::Saved)
            ensures final(self).startup().arguments == Some((final(cells).argc,final(cells).argv)),
                same_process(old(self),final(self)),
                final(self).image().0 == old(self).image().0,
                final(self).startup().broken_pipe_used == old(self).startup().broken_pipe_used,
                final(self).image().1 == old(self).image().1, final(self).startup().entered == old(self).startup().entered,
                final(self).last_check() == old(self).last_check(),
            no_unwind;

        fn run_main(&mut self) -> (code: i32)
            ensures final(self).startup().entered,
            no_unwind;
    }

    pub(crate) open spec fn state_frame<R: Linux>(before: &R, after: &R) -> bool {
        &&& same_process(before,after)
        &&& after.image().1 == before.image().1
        &&& after.startup() == before.startup()
    }

    proof fn repair_below(before: DescriptorTable, after: DescriptorTable, raw: i32, hole: u32)
        requires
            hole < 3, !before.contains_key(hole),
            allocated(before, after, raw, after[raw as u32].description),
        ensures repairs(before,after), 0 <= raw <= hole, after.contains_key(raw as u32),
    {
        if hole < raw { assert(before.contains_key(hole)); }
    }
}

#[verus_spec(reply =>
    requires hole@ < 3, !old(io).image().0.contains_key(hole@),
        *old(opened_devnull) == -1 || *old(opened_devnull) >= 0 && old(io).image().0.contains_key(*old(opened_devnull) as u32),
    ensures state_frame(old(io),final(io)), repairs(old(io).image().0,final(io).image().0),
        reply is Err ==> final(io).image().0 == old(io).image().0,
        reply matches Ok(fd) ==> {
            &&& 0 <= fd <= hole@
            &&& allocated(old(io).image().0,final(io).image().0,fd,final(io).image().0[fd as u32].description)
            &&& *final(opened_devnull) >= 0
            &&& final(io).image().0.contains_key(*final(opened_devnull) as u32)
        },
    reply matches Err(e) ==> e is DevNull && initialized(final(io),Err(e)),
)]
fn repair<R: Runtime>(
    io: &mut R,
    opened_devnull: &mut i32,
    hole: Ghost<u32>,
) -> Result<i32, Fatal> {
    proof_decl! { let ghost before = io.image().0; }
    include!(concat!(env!("MUSL_STARTUP"), "/devnull_repair.rs"))
}

#[verus_spec(reply =>
    ensures state_frame(old(io),final(io)), final(io).image().0 == old(io).image().0,
        reply matches Ok(Some(events)) ==> forall|i: int| 0 <= i < 3 ==>
            (((#[trigger] events[i]) & POLLNVAL) == 0) == old(io).image().0.contains_key(i as u32),
    reply matches Err(e) ==> e is Poll && initialized(final(io),Err(e)),
)]
fn poll_events<R: Runtime>(io: &mut R) -> Result<Option<[i32; 3]>, Fatal> {
    #[verus_spec(invariant io.image().0 == old(io).image().0, state_frame(old(io), io), decreases io.interrupts(),)]
    loop {
        match include!(concat!(env!("MUSL_STARTUP"), "/poll_call.rs")) {
            Ok(events) => return Ok(Some(events)),
            Err(errno) => match include!(concat!(env!("MUSL_STARTUP"), "/poll_error.rs")) {
                Some(true) => continue,
                Some(false) => return Ok(None),
                None => return Err(Fatal::Poll(errno)),
            },
        }
    }
}

#[verus_spec(reply =>
    ensures state_frame(old(io),final(io)), repairs(old(io).image().0, final(io).image().0),
    reply matches Err(e) ==> (e is Poll || e is DevNull) && initialized(final(io),Err(e)),
)]
pub(crate) fn sanitize<R: Runtime>(io: &mut R) -> Result<(), Fatal> {
    let mut opened_devnull = include!(concat!(env!("MUSL_STARTUP"), "/devnull_initial.rs"));
    let events = poll_events(io)?;

    if let Some(events) = events {
        #[verus_spec(invariant
            state_frame(old(io), io), repairs(old(io).image().0, io.image().0),
            opened_devnull == -1 || opened_devnull >= 0 && io.image().0.contains_key(opened_devnull as u32),
            forall|i: int| 0 <= i < 3 ==> (((#[trigger] events[i]) & POLLNVAL) == 0) == old(io).image().0.contains_key(i as u32),
            forall|i: u32| i < fd ==> #[trigger] io.image().0.contains_key(i),
            forall|i: u32| fd <= i < 3 ==> #[trigger] io.image().0.contains_key(i) == old(io).image().0.contains_key(i),
        )]
        for fd in 0..3u32 {
            let revents = events[fd as usize];
            if include!(concat!(env!("MUSL_STARTUP"), "/poll_skips.rs")) {
                continue;
            }
            proof_decl! { let ghost before = io.image().0; }
            let reply = repair(io, &mut opened_devnull, verus_exec_expr!(Ghost(fd)));
            proof! { compose_repairs(old(io).image().0, before, io.image().0); }
            let allocated = reply?;
            proof! { assert(allocated == fd); }
        }
        proof! { assert(forall|fd: u32| fd < 3 ==> #[trigger] io.image().0.contains_key(fd)); }
        return Ok(());
    }

    #[verus_spec(invariant
        state_frame(old(io), io), repairs(old(io).image().0, io.image().0),
        opened_devnull == -1 || opened_devnull >= 0 && io.image().0.contains_key(opened_devnull as u32),
    )]
    for fd in include!(concat!(env!("MUSL_STARTUP"), "/getfd_range.rs")) {
        if include!(concat!(env!("MUSL_STARTUP"), "/getfd_repair.rs")) {
            proof_decl! { let ghost before = io.image().0; }
            let reply = repair(io, &mut opened_devnull, verus_exec_expr!(Ghost(fd)));
            proof! { compose_repairs(old(io).image().0, before, io.image().0); }
            reply?;
        }
    }
    Ok(())
}

#[verus_spec(reply =>
    requires sigpipe == 0, old(io).image().1!=SIG_ERR,
    ensures final(io).image().1 == if reply is Ok { SIG_IGN } else { old(io).image().1 },
        exec_frame(old(io))==exec_frame(final(io)), final(io).installed()==old(io).installed(),
        final(io).image().0 == old(io).image().0, final(io).startup()==old(io).startup(),
        reply is Ok ==> !(final(io).errno_state() is Pending),
        reply is Err ==> reply==Err(Fatal::Sigpipe) && initialized(final(io),reply),
        setup(old(io),final(io),reply),
)]
fn reset_pipe<R: Runtime>(io: &mut R, sigpipe: u8) -> Result<(), Fatal> {
    include!(concat!(env!("MUSL_STARTUP"), "/startup_sigpipe.rs"))
}

#[verus_spec(reply =>
    requires sigpipe == 0, old(io).image().1!=SIG_ERR,
        forall|fd: u32| fd < 3 && #[trigger] old(io).image().0.contains_key(fd) ==> !old(io).image().0[fd].close_on_exec,
    ensures startup_stdio(old(io).image().0, final(io).image().0), repairs(old(io).image().0, final(io).image().0),
        exec_frame(old(io))==exec_frame(final(io)), final(io).installed()==old(io).installed(),
        reply is Ok ==> !(final(io).errno_state() is Pending),
        setup(old(io),final(io),reply),
        final(io).startup().entered == old(io).startup().entered, final(io).startup().broken_pipe_used == old(io).startup().broken_pipe_used,
        reply is Ok ==> final(io).image().1 == SIG_IGN && final(io).startup().arguments == Some((argc,argv)),
        reply is Err ==> final(io).startup().arguments == old(io).startup().arguments,
    initialized(final(io),reply),
)]
pub(crate) fn initialize<R: Runtime>(
    io: &mut R,
    argc: isize,
    argv: usize,
    sigpipe: u8,
) -> Result<(), Fatal> {
    include!(concat!(env!("MUSL_STARTUP"), "/main_thread.rs"));
    include!(concat!(env!("MUSL_STARTUP"), "/pal_init.rs"))
}

// Entry observes initialization failure as a fatal prefix. On successful
// dispatch the application can change the state, so no final frame is asserted.
#[verus_spec(reply =>
    requires sigpipe == 0, old(io).image().1!=SIG_ERR, !old(io).startup().broken_pipe_used, !old(io).startup().entered,
        forall|fd: u32| fd < 3 && #[trigger] old(io).image().0.contains_key(fd) ==> !old(io).image().0[fd].close_on_exec,
    ensures final(io).startup().entered == (reply is Ok),
        reply is Err ==> startup_stdio(old(io).image().0,final(io).image().0)
            && exec_frame(final(io)) == exec_frame(old(io)),
)]
pub(crate) fn dispatch<R: Runtime>(
    io: &mut R,
    argc: isize,
    argv: usize,
    sigpipe: u8,
) -> Result<i32, Fatal> {
    include!(concat!(env!("MUSL_STARTUP"), "/rust_entry.rs"))
}
