//! Refine the shipped constructor and restoration adapters to Linux operands.

use super::native_fcntl as fcntl;
use crate::caller::{self, CallerState, Probe, Reading};
use crate::inheritance::DescriptorTable;
use vstd::{
    atomic::{PAtomicU8 as AtomicU8, PermissionU8},
    prelude::*,
};

pub(super) mod libc {
    #[allow(non_camel_case_types)]
    pub type c_int = std::ffi::c_int;
    pub use crate::caller::abi::*;
}
use libc::SIGPIPE;

verus! {

pub(super) type Image = (DescriptorTable,usize);
// Process identity, current directory identity, and the thread's blocked set.
pub(super) type ProcessContext = (i32, int, Set<i32>);
// The first three fields are the accepted execve request's path, argv and
// environment. The remaining fields describe the replacement's inherited
// resources. Linux may select an interpreter and supply different words.
pub(super) type InstalledImage = (Seq<u8>, Seq<Vec<u8>>, Seq<Vec<u8>>, Map<u32, int>, usize, ProcessContext);
type Observations = Seq<(Probe,Reading)>;
pub(super) type CaptureRecord = (Observations,u8);

pub(super) trait Running {
    spec fn pid(&self) -> i32;
}

#[derive(Clone, Copy)]
pub(super) struct Action { pub(super) sa_sigaction: usize }

// One observation for the current libc call. A successful call can leave
// the physical slot stale and issues no read permission.
#[derive(Clone, Copy)]
pub(super) enum Errno { Clear, Pending(i32), Read(i32) }

// Signal or descriptor setup can change the live image. Both capture
// and setup preserve the process frame and every attempted execve.
// The signal prefix length locates each request relative to reset and restoration.
type Mark = (fcntl::Request,i64,nat);
pub(super) type Marks = Seq<Mark>;
pub(super) type PipeCalls = Seq<(usize,usize)>;
pub(super) type Controls = (PipeCalls,Marks);
pub(super) open spec fn controls<K:ProcessView+?Sized>(io:&K) -> Controls {
    (io.pipe_calls(),io.marks())
}
pub(super) type Links = Seq<crate::startup_path::Lookup<i32>>;
pub(super) type ExecFrame<A> = ((ProcessContext,A),Seq<crate::execvp::Call>,Links,Seq<crate::static_exit::Event>);
pub(super) open spec fn exec_frame<K:ProcessView+?Sized>(kernel:&K) -> ExecFrame<K::Auxiliary> {
    (kernel.frame(),kernel.native_calls(),kernel.self_links(),kernel.shutdown())
}

// A libc signal call does not write the Rust runtime's startup cells.
pub(super) struct StartupCells {
    pub(super) broken_pipe_used:bool,
    pub(super) arguments:Option<(isize,usize)>,
    pub(super) entered:bool,
}

pub(super) trait ProcessView: crate::execvp::Observed + crate::static_exit::History {
    spec fn startup(&self)->StartupCells;
    type Auxiliary;
    spec fn image(&self) -> Image;
    spec fn frame(&self) -> (ProcessContext,Self::Auxiliary);
    spec fn installed(&self) -> Option<InstalledImage>;
    spec fn errno_state(&self) -> Errno;
    // Project only the returning descriptor and signal queries. Failed
    // signal queries expose no initialized handler.
    spec fn queries(&self) -> Observations;
    // Complete readlink observations for this actor, across lookup sessions.
    spec fn self_links(&self) -> Links;
    // Arguments and raw replies of signal(SIGPIPE, action). A repeated
    // assignment and a failed call are visible even if the image is unchanged.
    spec fn pipe_calls(&self) -> PipeCalls;
    spec fn marks(&self) -> Marks;
    spec fn interrupts(&self) -> nat;

}

pub(super) trait Linux: ProcessView {
    // The calling code uses one linked fcntl ABI for every descriptor.
    spec fn fcntl_target() -> fcntl::Target;
    fn fcntl_target_word(&self) -> (target: fcntl::Target)
        ensures target == Self::fcntl_target(),
        no_unwind;

    fn raw_fcntl(&mut self, request: fcntl::Request) -> (raw: i64)
        requires fcntl::admitted(Self::fcntl_target(),request),
            !(old(self).errno_state() is Pending),
        ensures fcntl::effect(old(self).image().0,final(self).image().0,request.fd,request.command,raw),
            final(self).image().1 == old(self).image().1,
            final(self).marks() == if request.command == libc::F_SETFD {
                old(self).marks().push((request,raw,old(self).pipe_calls().len()))
            } else { old(self).marks() },
            request.command == libc::F_GETFD ==> final(self).queries() == old(self).queries().push((
                Probe::Flags(request.fd), Reading {
                    result: if raw < 0 { -1i32 } else { raw as i32 },
                    errno: if raw < 0 { (-(raw as int)) as i32 } else { 0i32 }, handler:0,
                })),
            final(self).installed() == old(self).installed(), exec_frame(final(self))==exec_frame(old(self)),
            final(self).errno_state() == Errno::Clear,
            raw == -(libc::EINTR as int) ==> final(self).interrupts() < old(self).interrupts(),
            final(self).pipe_calls() == old(self).pipe_calls(),
        no_unwind;

    fn write_fcntl_error(&mut self, errno: i32)
        requires old(self).errno_state() == Errno::Clear,
        ensures final(self).errno_state() == Errno::Pending(errno),
            final(self).queries() == old(self).queries(), final(self).marks() == old(self).marks(),
            final(self).image() == old(self).image(), final(self).installed() == old(self).installed(),
            final(self).interrupts() == old(self).interrupts(), exec_frame(final(self))==exec_frame(old(self)),
            final(self).pipe_calls() == old(self).pipe_calls(),
        no_unwind;

    fn sigaction(&mut self, signal:i32, input:Option<Action>, output:&mut Option<Action>) -> (raw:i32)
        requires signal == SIGPIPE, input is None, (*old(output)) is None, !(old(self).errno_state() is Pending),
        ensures final(self).image() == old(self).image(), final(self).installed() == old(self).installed(),
            exec_frame(final(self))==exec_frame(old(self)),
            final(self).pipe_calls() == old(self).pipe_calls(),
            final(self).queries() == old(self).queries().push((Probe::Pipe,Reading {
                result:raw, errno:if raw < 0 { final(self).errno_state()->Pending_0 } else { 0i32 },
                handler:if raw == 0 { old(self).image().1 } else { 0usize },
            })),
            (raw < 0) == (final(self).errno_state() is Pending),
            raw >= 0 ==> final(self).errno_state() == Errno::Clear,
            raw == -1 || raw == 0 && *final(output) == Some(Action { sa_sigaction: old(self).image().1 }),
            final(self).errno_state() == Errno::Pending(libc::EINTR) ==> final(self).interrupts() < old(self).interrupts(),
        no_unwind;

    fn signal(&mut self, signal:i32, action:usize) -> (raw:usize)
        requires signal == SIGPIPE, (action == libc::SIG_IGN || action == libc::SIG_DFL),
            old(self).image().1 != libc::SIG_ERR,
        ensures (raw == libc::SIG_ERR) == (final(self).errno_state() is Pending),
            final(self).pipe_calls() == old(self).pipe_calls().push((action,raw)), final(self).marks() == old(self).marks(),
            final(self).startup() == old(self).startup(),
            final(self).installed() == old(self).installed(),
            exec_frame(final(self))==exec_frame(old(self)),
            raw != libc::SIG_ERR ==> raw == old(self).image().1 && final(self).errno_state() == Errno::Clear,
            final(self).image() == (old(self).image().0, if raw == libc::SIG_ERR { old(self).image().1 } else { action }),
        no_unwind;

    fn errno(&mut self) -> (errno:i32)
        requires old(self).errno_state() is Pending,
        ensures final(self).queries() == old(self).queries(), final(self).marks() == old(self).marks(),
            old(self).errno_state() == Errno::Pending(errno), final(self).errno_state() == Errno::Read(errno),
            final(self).pipe_calls() == old(self).pipe_calls(),
            final(self).installed() == old(self).installed(),
            exec_frame(final(self))==exec_frame(old(self)),
            final(self).image() == old(self).image(), final(self).interrupts() == old(self).interrupts(),
        no_unwind;
}

pub(super) fn fcntl<K: Linux>(kernel: &mut K, fd: i32, command: i32, flags: i32) -> (value: i32)
    requires 0 <= fd < 3, (command,flags) == (libc::F_GETFD,0)
            || (command,flags) == (libc::F_SETFD,libc::FD_CLOEXEC),
        !(old(kernel).errno_state() is Pending),
    ensures command == libc::F_GETFD ==> final(kernel).queries() == old(kernel).queries().push((Probe::Flags(fd),
            Reading { result:value, errno:if value < 0 { final(kernel).errno_state()->Pending_0 } else { 0i32 }, handler:0 })),
        final(kernel).image().1 == old(kernel).image().1,
        final(kernel).installed() == old(kernel).installed(), exec_frame(final(kernel)) == exec_frame(old(kernel)),
        exists|raw: i64| #[trigger] fcntl::decoded(raw).0 == value
            && fcntl::effect(old(kernel).image().0,final(kernel).image().0,fd,command,raw)
            && (command == libc::F_SETFD ==> final(kernel).marks()==old(kernel).marks().push((
                fcntl::call(K::fcntl_target().abi(),fd,command,flags),raw,old(kernel).pipe_calls().len())))
            && final(kernel).errno_state() == if raw < 0 { Errno::Pending((-(raw as int)) as i32) } else { Errno::Clear }
            && (raw == -(libc::EINTR as int) ==> final(kernel).interrupts() < old(kernel).interrupts()),
        final(kernel).pipe_calls() == old(kernel).pipe_calls(),
    no_unwind
{
    let target = kernel.fcntl_target_word();
    let raw = kernel.raw_fcntl(fcntl::request(target,fd,command,flags));
    let (value,error) = fcntl::finish(target,raw);
    if let Some(errno) = error { kernel.write_fcntl_error(errno); }
    value
}

fn descriptor_flags<K: Linux>(kernel: &mut K, fd: i32) -> (raw: i32)
    requires 0 <= fd < 3, !(old(kernel).errno_state() is Pending),
    ensures final(kernel).queries() == old(kernel).queries().push((Probe::Flags(fd),
            Reading { result:raw, errno:if raw < 0 { final(kernel).errno_state()->Pending_0 } else { 0i32 }, handler:0 })),
        final(kernel).image() == old(kernel).image(), final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).pipe_calls()==old(kernel).pipe_calls(),
        (raw < 0) == (final(kernel).errno_state() is Pending),
        raw >= 0 ==> final(kernel).errno_state() == Errno::Clear,
        raw == -1 || old(kernel).image().0.contains_key(fd as u32) &&
            raw == if old(kernel).image().0[fd as u32].close_on_exec { libc::FD_CLOEXEC } else { 0 },
        final(kernel).errno_state() == Errno::Pending(libc::EBADF) ==> !old(kernel).image().0.contains_key(fd as u32),
        final(kernel).errno_state() == Errno::Pending(libc::EINTR) ==> final(kernel).interrupts() < old(kernel).interrupts(),
    no_unwind
{ fcntl(kernel,fd,libc::F_GETFD,0) }

pub(super) open spec fn describes(image: Image, entry: (Probe,Reading)) -> bool {
    let (probe,r) = entry;
    &&& r.result >= 0 ==> r.errno == 0
    &&& match probe {
        Probe::Flags(fd) => {
            &&& 0 <= fd < 3 && r.handler == 0
            &&& r.result == -1 || image.0.contains_key(fd as u32) &&
                r.result == if image.0[fd as u32].close_on_exec { libc::FD_CLOEXEC } else { 0 }
            &&& r.result == -1 && r.errno == libc::EBADF ==> !image.0.contains_key(fd as u32)
        }
        Probe::Pipe => if r.result == 0 { r.handler == image.1 } else { r.result == -1 && r.handler == 0 },
    }
}

fn handler_of(action:Option<Action>) -> (r:usize)
    requires action is Some,
    ensures r == action.unwrap().sa_sigaction,
    no_unwind
{
    match action { Some(a) => a.sa_sigaction, None => unreachable!() }
}

pub(super) open spec fn capture_window<K:Linux>(kernel:&K, prior:Observations) -> bool {
    let log = kernel.queries().skip(prior.len() as int);
    &&& prior.is_prefix_of(kernel.queries())
    &&& forall|i:int| 0 <= i < log.len() ==> describes(kernel.image(), #[trigger] log[i])
}

pub(super) fn observe<K:Linux>(kernel:&mut K, Ghost(prior):Ghost<Observations>, probe:Probe) -> (r:Reading)
    requires !(old(kernel).errno_state() is Pending), probe matches Probe::Flags(fd) ==> 0 <= fd < 3,
        capture_window(old(kernel),prior),
    ensures final(kernel).image() == old(kernel).image(), describes(old(kernel).image(),(probe,r)),
        final(kernel).queries() == old(kernel).queries().push((probe,r)),
        capture_window(final(kernel),prior),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).pipe_calls()==old(kernel).pipe_calls(),
        final(kernel).errno_state() == if r.result < 0 { Errno::Read(r.errno) } else { Errno::Clear },
        r.result < 0 && r.errno == libc::EINTR ==> final(kernel).interrupts() < old(kernel).interrupts(),
    no_unwind
{
    let (result,handler) = match probe {
        Probe::Flags(fd) => (descriptor_flags(kernel,fd),0usize),
        Probe::Pipe => {
            let mut action = None;
            let result = kernel.sigaction(SIGPIPE,None,&mut action);
            (result,if result == 0 { handler_of(action) } else { 0 })
        },
    };
    let errno = if result < 0 { kernel.errno() } else { 0 };
    let r = Reading { result,errno,handler };
    proof {
        let previous = old(kernel).queries().skip(prior.len() as int);
        let log = kernel.queries().skip(prior.len() as int);
        assert(prior =~= kernel.queries().take(prior.len() as int));
        assert(log =~= previous.push((probe,r)));
        assert forall|i:int| 0<= i < log.len() implies describes(kernel.image(), #[trigger] log[i]) by {
            if i < previous.len() { assert(log[i] == previous[i]); }
        }
    }
    r
}

pub(super) fn load(word:&AtomicU8, permission:Tracked<&PermissionU8>) -> (state:CallerState)
    requires word.id() == permission@.id(),
    ensures caller::decodes(permission@.value(),state),
{ caller::unpack(word.load(permission)) }

// The linked initializer supplies this byte when the load reads from it.
pub(super) fn without_hook() -> (state:CallerState)
    ensures !caller::restore_needed(state),
{
    let state = caller::unpack(caller::INITIAL_INVOCATION);
    assert(0u8 & 1==0 && 0u8 & 2==0 && 0u8 & 4==0 && 0u8 & 8==0) by(bit_vector);
    assert forall|fd:int| 0<=fd<3 implies !#[trigger] state.closed_stdio@[fd] by {
        assert(fd==0 || fd==1 || fd==2);
    }
    state
}

pub(super) proof fn answer_sources(image:Image, log:Observations)
    requires caller::scheduled(log),
        forall|i:int| 0 <= i < log.len() ==> describes(image, #[trigger] log[i]),
    ensures forall|i:int| 0 <= i < caller::answers(log).len() ==> {
        let entry = #[trigger] caller::answers(log)[i];
        describes(image,entry) && entry.0 == if i < 3 { Probe::Flags(i as i32) } else { Probe::Pipe }
    },
    decreases log.len(),
{
    reveal(Seq::filter);
    if log.len() > 0 {
        let prior = log.drop_last();
        let last = log.last();
        assert(log =~= prior.push(last));
        assert(libc::EINTR == caller::INTERRUPTED);
        answer_sources(image,prior);
    }
}

pub(super) open spec fn recorded<K:Linux>(initial:&K, after:&K, receipt:CaptureRecord) -> bool {
    let (log,bits) = receipt;
    &&& after.queries() == initial.queries() + log
    &&& exec_frame(after) == exec_frame(initial) && after.pipe_calls()==initial.pipe_calls()
    &&& caller::captured(log,libc::SIG_IGN,bits)
    &&& forall|i:int| 0 <= i < log.len() ==> describes(initial.image(), #[trigger] log[i])
}

// The startup contract ties this capture to the later load of the installed byte.
pub(super) struct Saved {
    bits:u8,
    log:Ghost<Observations>,
}

impl Saved {
    pub(super) closed spec fn record(&self) -> CaptureRecord {
        (self.log@,self.bits)
    }

    pub(super) fn value(&self) -> (state:CallerState)
        ensures caller::decodes(self.record().1,state),
    {
        caller::unpack(self.bits)
    }

}

pub(super) fn startup<K:Linux>(kernel:K) -> (r:(K, Saved))
    requires !(kernel.errno_state() is Pending),
    ensures r.0.image() == kernel.image(), !(r.0.errno_state() is Pending), r.0.installed() == kernel.installed(),
        r.0.frame() == kernel.frame(),
        recorded(&kernel,&r.0,r.1.record()),
{
    let mut io = kernel;
    let bits = caller::capture(&mut io,libc::SIG_IGN);
    let ghost log = io.queries().skip(kernel.queries().len() as int);
    assert(io.queries() =~= kernel.queries() + log);
    (io,Saved {bits,log:Ghost(log)})
}

pub(super) fn last_error<K:Linux>(kernel:&mut K) -> (r:i32)
    requires old(kernel).errno_state() is Pending,
    ensures final(kernel).errno_state() == Errno::Read(r), final(kernel).image() == old(kernel).image(),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)),
        old(kernel).errno_state() == Errno::Pending(r), final(kernel).interrupts() == old(kernel).interrupts(),
        final(kernel).marks()==old(kernel).marks(),
        final(kernel).pipe_calls() == old(kernel).pipe_calls(),
    no_unwind
{ kernel.errno() }

// A failed request leaves the old disposition and returns its own errno.
pub(super) open spec fn pipe_attempt<K:Linux>(before:&K,after:&K,action:usize,ok:bool) -> bool {
    before.image().1 != libc::SIG_ERR && after.pipe_calls() == before.pipe_calls().push((action,
        if ok { before.image().1 } else { libc::SIG_ERR }))
}

// The most recent new launch signal request. SIG_ERR alone carries no errno.
pub(super) open spec fn pipe_reply<K:Linux>(prior:PipeCalls,cut:&K) -> Option<Result<(),i32>> {
    let calls = cut.pipe_calls();
    if calls.len() <= prior.len() { None }
    else if calls.last().1 != libc::SIG_ERR { Some(Ok(())) }
    else { match cut.errno_state() { Errno::Read(e) => Some(Err(e)), _ => None } }
}

pub(super) open spec fn pipe_effect<K:Linux>(before:&K,after:&K,action:usize,r:Result<(),i32>) -> bool {
    &&& pipe_attempt(before,after,action,r is Ok)
    &&& after.image() == (before.image().0,if r is Ok { action } else { before.image().1 })
    &&& after.errno_state() == match r { Ok(()) => Errno::Clear, Err(e) => Errno::Read(e) }
}

// These are actual F_SETFD operands and signed Linux replies. A closed slot
// needs no further action when Linux reports EBADF.
pub(super) open spec fn accepted(raw:i64) -> bool { raw == 0 || raw == -(libc::EBADF as int) }

pub(super) open spec fn rejected(log:Marks) -> Option<(u32,i32)> {
    let (request,raw,_) = log.last();
    if log.len() > 0 && !accepted(raw) { Some((request.fd as u32,(-(raw as int)) as i32)) } else { None }
}

// Writing stderr may change the write trace but cannot perform any of these operations.
pub(super) open spec fn same_activity<K:Linux>(before:&K,after:&K)->bool {
    &&& before.native_calls()==after.native_calls()
    &&& before.self_links()==after.self_links()
    &&& before.shutdown()==after.shutdown()
}

pub(super) open spec fn guard_attempt<K:Linux>(before:&K, after:&K, success:bool) -> bool {
    &&& pipe_attempt(before,after,libc::SIG_IGN,success) && same_activity(before,after)
    &&& !success ==> pipe_reply(before.pipe_calls(),after) matches Some(Err(_))
}

pub(super) open spec fn prefix_closed(table: DescriptorTable,state: CallerState, stop: u32) -> DescriptorTable {
    crate::inheritance::after_flags(table, |fd:u32| fd < stop && state.closed_stdio@[fd as int], true)
}

pub(super) open spec fn restore_effect(before:Image, after:Image, state:CallerState, result:Result<(),i32>) -> bool {
    match result {
        Ok(()) => after == (prefix_closed(before.0,state,3),
            if state.sigpipe_ignored { libc::SIG_IGN } else { before.1 }),
        Err(_) => after.1 == before.1 && exists|stop:u32| (if stop < 3 { state.closed_stdio@[stop as int] }
            else { stop == 3 && state.sigpipe_ignored })
            && after.0 == #[trigger] prefix_closed(before.0,state,stop),
    }
}

// A successful request on a live descriptor returns zero. An absent one
// returns EBADF. Thus the entry table determines every accepted raw reply.
pub(super) open spec fn marks_through(target:fcntl::Target,prior:Controls,table:DescriptorTable,
    state:CallerState,n:int) -> Marks
    decreases n,
{
    if n <= 0 { prior.1 } else {
        let earlier = marks_through(target,prior,table,state,n-1);
        let fd = (n-1) as i32;
        if state.closed_stdio@[n-1] {
            earlier.push((fcntl::call(target.abi(),fd,libc::F_SETFD,libc::FD_CLOEXEC),
                if table.contains_key(fd as u32) { 0 } else { (-libc::EBADF) as i64 },prior.0.len()))
        } else { earlier }
    }
}

pub(super) open spec fn restore_calls(target:fcntl::Target,prior:Controls,calls:Controls,before:Image,after:Image,
        state:CallerState,result:Result<(),i32>) -> bool {
    let log = calls.1.skip(prior.1.len() as int);
    &&& prior.1.is_prefix_of(calls.1)
    &&& match rejected(log) {
        Some((fd,e)) => {
            &&& fd < 3 && state.closed_stdio@[fd as int] && calls.0 == prior.0
            &&& 1<=e<=4095 && e!=libc::EBADF && result == Err(e)
            &&& calls.1 == marks_through(target,prior,before.0,state,fd as int).push((
                fcntl::call(target.abi(),fd as i32,libc::F_SETFD,libc::FD_CLOEXEC),(-e) as i64,prior.0.len()))
            &&& after == (prefix_closed(before.0,state,fd),before.1)
        },
        None => {
            &&& calls.1 == marks_through(target,prior,before.0,state,3)
            &&& after.0 == prefix_closed(before.0,state,3)
            &&& if state.sigpipe_ignored {
                calls.0 == prior.0.push((libc::SIG_IGN,if result is Ok {before.1} else {libc::SIG_ERR}))
            } else { calls.0 == prior.0 && result is Ok }
        },
    }
}

}
