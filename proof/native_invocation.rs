//! Refine the shipped constructor and restoration adapters to Linux operands.

use super::native_fcntl as fcntl;
use crate::caller::{self, CallerState, Capture, Probe, Reading, RestoreIo};
use crate::inheritance::{DescriptorTable, set_bit};
use vstd::{
    atomic::{PAtomicU8 as AtomicU8, PermissionU8},
    prelude::*,
};

pub(super) mod libc {
    #[allow(non_camel_case_types)]
    pub type c_int = std::ffi::c_int;
    include!(concat!(env!("NATIVE_INVOCATION"), "/constants.rs"));
}
use libc::SIGPIPE;

verus! {

pub(super) type Image = (DescriptorTable,usize);
// Process identity, current directory identity, and the thread's blocked set.
pub(super) type ProcessContext = (i32, int, Set<i32>);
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
pub(super) type PipeCalls = Seq<(usize,usize)>;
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
    spec fn interrupts(&self) -> nat;
    spec fn faithful_capture(&self) -> bool;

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
            request.command == libc::F_GETFD ==> final(self).queries() == old(self).queries().push((
                Probe::Flags(request.fd), Reading {
                    result: if raw < 0 { -1i32 } else { raw as i32 },
                    errno: if raw < 0 { (-(raw as int)) as i32 } else { 0i32 }, handler:0,
                })),
            final(self).installed() == old(self).installed(), exec_frame(final(self))==exec_frame(old(self)),
            final(self).faithful_capture() == old(self).faithful_capture(),
            final(self).errno_state() == Errno::Clear,
            request.command == libc::F_GETFD && old(self).faithful_capture() && raw != -(libc::EINTR as int) ==>
                (raw >= 0) == old(self).image().0.contains_key(request.fd as u32),
            raw == -(libc::EINTR as int) ==> final(self).interrupts() < old(self).interrupts(),
            final(self).pipe_calls() == old(self).pipe_calls(),
        no_unwind;

    fn write_fcntl_error(&mut self, errno: i32)
        requires old(self).errno_state() == Errno::Clear,
        ensures final(self).errno_state() == Errno::Pending(errno),
            final(self).queries() == old(self).queries(),
            final(self).image() == old(self).image(), final(self).installed() == old(self).installed(),
            final(self).interrupts() == old(self).interrupts(), exec_frame(final(self))==exec_frame(old(self)),
            final(self).faithful_capture() == old(self).faithful_capture(),
            final(self).pipe_calls() == old(self).pipe_calls(),
        no_unwind;

    fn sigaction(&mut self, signal:i32, input:Option<Action>, output:&mut Option<Action>) -> (raw:i32)
        requires signal == SIGPIPE, input is None, (*old(output)) is None, !(old(self).errno_state() is Pending),
        ensures final(self).image() == old(self).image(), final(self).installed() == old(self).installed(),
            exec_frame(final(self))==exec_frame(old(self)),
            final(self).faithful_capture() == old(self).faithful_capture(),
            final(self).pipe_calls() == old(self).pipe_calls(),
            final(self).queries() == old(self).queries().push((Probe::Pipe,Reading {
                result:raw, errno:if raw < 0 { final(self).errno_state()->Pending_0 } else { 0i32 },
                handler:if raw == 0 { old(self).image().1 } else { 0usize },
            })),
            (raw < 0) == (final(self).errno_state() is Pending),
            raw >= 0 ==> final(self).errno_state() == Errno::Clear,
            raw == -1 || raw == 0 && *final(output) == Some(Action { sa_sigaction: old(self).image().1 }),
            old(self).faithful_capture() && final(self).errno_state() != Errno::Pending(libc::EINTR) ==> raw == 0,
            final(self).errno_state() == Errno::Pending(libc::EINTR) ==> final(self).interrupts() < old(self).interrupts(),
        no_unwind;

    fn signal(&mut self, signal:i32, action:usize) -> (raw:usize)
        requires signal == SIGPIPE, (action == libc::SIG_IGN || action == libc::SIG_DFL),
            old(self).image().1 != libc::SIG_ERR,
        ensures (raw == libc::SIG_ERR) == (final(self).errno_state() is Pending),
            final(self).pipe_calls() == old(self).pipe_calls().push((action,raw)),
            final(self).startup() == old(self).startup(),
            final(self).installed() == old(self).installed(),
            exec_frame(final(self))==exec_frame(old(self)),
            raw != libc::SIG_ERR ==> raw == old(self).image().1 && final(self).errno_state() == Errno::Clear,
            final(self).image() == (old(self).image().0, if raw == libc::SIG_ERR { old(self).image().1 } else { action }),
        no_unwind;

    fn errno(&mut self) -> (errno:i32)
        requires old(self).errno_state() is Pending,
        ensures final(self).queries() == old(self).queries(),
            old(self).errno_state() == Errno::Pending(errno), final(self).errno_state() == Errno::Read(errno),
            final(self).pipe_calls() == old(self).pipe_calls(),
            final(self).installed() == old(self).installed(),
            exec_frame(final(self))==exec_frame(old(self)),
            final(self).image() == old(self).image(), final(self).interrupts() == old(self).interrupts(),
            final(self).faithful_capture() == old(self).faithful_capture(),
        no_unwind;
}

fn fcntl<K: Linux>(kernel: &mut K, fd: i32, command: i32, flags: i32) -> (value: i32)
    requires 0 <= fd < 3, (command,flags) == (libc::F_GETFD,0)
            || (command,flags) == (libc::F_SETFD,libc::FD_CLOEXEC),
        !(old(kernel).errno_state() is Pending),
    ensures command == libc::F_GETFD ==> final(kernel).queries() == old(kernel).queries().push((Probe::Flags(fd),
            Reading { result:value, errno:if value < 0 { final(kernel).errno_state()->Pending_0 } else { 0i32 }, handler:0 })),
        final(kernel).image().1 == old(kernel).image().1,
        final(kernel).installed() == old(kernel).installed(), exec_frame(final(kernel)) == exec_frame(old(kernel)),
        final(kernel).faithful_capture() == old(kernel).faithful_capture(),
        exists|raw: i64| #[trigger] fcntl::decoded(raw).0 == value
            && fcntl::effect(old(kernel).image().0,final(kernel).image().0,fd,command,raw)
            && final(kernel).errno_state() == if raw < 0 { Errno::Pending((-(raw as int)) as i32) } else { Errno::Clear }
            && (command == libc::F_GETFD && old(kernel).faithful_capture() && raw != -(libc::EINTR as int) ==>
                (raw >= 0) == old(kernel).image().0.contains_key(fd as u32))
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
        final(kernel).faithful_capture() == old(kernel).faithful_capture(),
        (raw < 0) == (final(kernel).errno_state() is Pending),
        raw >= 0 ==> final(kernel).errno_state() == Errno::Clear,
        raw == -1 || old(kernel).image().0.contains_key(fd as u32) &&
            raw == if old(kernel).image().0[fd as u32].close_on_exec { libc::FD_CLOEXEC } else { 0 },
        final(kernel).errno_state() == Errno::Pending(libc::EBADF) ==> !old(kernel).image().0.contains_key(fd as u32),
        old(kernel).faithful_capture() && final(kernel).errno_state() != Errno::Pending(libc::EINTR) ==>
            (raw >= 0) == old(kernel).image().0.contains_key(fd as u32),
        final(kernel).errno_state() == Errno::Pending(libc::EINTR) ==> final(kernel).interrupts() < old(kernel).interrupts(),
    no_unwind
{ include!(concat!(env!("NATIVE_INVOCATION"), "/get.rs")) }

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

spec fn reliable_reply(image:Image, entry:(Probe,Reading)) -> bool {
    let (probe, reply) = entry;
    reply.result >= 0 || reply.errno != libc::EINTR ==> match probe {
        Probe::Flags(fd) => (reply.result >= 0) == image.0.contains_key(fd as u32),
        Probe::Pipe => reply.result == 0,
    }
}

fn handler_of(action:Option<Action>) -> (r:usize)
    requires action is Some,
    ensures r == action.unwrap().sa_sigaction,
    no_unwind
{
    match action { Some(a) => a.sa_sigaction, None => unreachable!() }
}

fn observe<K:Linux>(kernel:&mut K, probe:Probe) -> (r:Reading)
    requires !(old(kernel).errno_state() is Pending), probe matches Probe::Flags(fd) ==> 0 <= fd < 3,
    ensures final(kernel).image() == old(kernel).image(), describes(old(kernel).image(),(probe,r)),
        final(kernel).queries() == old(kernel).queries().push((probe,r)),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).pipe_calls()==old(kernel).pipe_calls(),
        final(kernel).faithful_capture() == old(kernel).faithful_capture(),
        old(kernel).faithful_capture() ==> reliable_reply(old(kernel).image(),(probe,r)),
        final(kernel).errno_state() == if r.result < 0 { Errno::Read(r.errno) } else { Errno::Clear },
        r.result < 0 && r.errno == libc::EINTR ==> final(kernel).interrupts() < old(kernel).interrupts(),
    no_unwind
{ include!(concat!(env!("NATIVE_INVOCATION"), "/query.rs")) }

struct StartupQueries<K:Linux> {
    kernel: K,
    word: AtomicU8,
    permission: Tracked<PermissionU8>,
    log: Ghost<Observations>,
    prior: Ghost<Observations>,
    saved: Ghost<bool>,
    initial: Ghost<(bool,Option<InstalledImage>)>,
}

impl<K:Linux> StartupQueries<K> {
    #[verifier::type_invariant]
    spec fn connected(&self) -> bool {
        &&& self.word.id() == self.permission@.id()
        &&& !(self.kernel.errno_state() is Pending)
        &&& self.kernel.faithful_capture() == self.initial@.0 && self.kernel.installed() == self.initial@.1
        &&& forall|i:int| 0 <= i < self.log@.len() ==> describes(self.kernel.image(), #[trigger] self.log@[i])
        &&& self.initial@.0 ==> forall|i:int| 0 <= i < self.log@.len() ==>
            reliable_reply(self.kernel.image(), #[trigger] self.log@[i])
    }
}

impl<K:Linux> Capture for StartupQueries<K> {
    type Observation = (Observations,bool,Image, (bool,Option<InstalledImage>), ExecFrame<K::Auxiliary>, PipeCalls);
    // The capture driver starts at an empty local log. Each append
    // preserves its equality to the suffix of actual primitive replies.
    closed spec fn observed(&self) -> Self::Observation {
        (self.prior@,self.kernel.queries() == self.prior@ + self.log@,
            self.kernel.image(),self.initial@,exec_frame(&self.kernel),self.kernel.pipe_calls())
    }
    closed spec fn reads(&self) -> Observations { self.log@ }
    closed spec fn stored(&self) -> Option<u8> {
        if self.saved@ { Some(self.permission@.value()) } else { None }
    }
    closed spec fn interruptions(&self) -> nat { self.kernel.interrupts() }

    fn query(&mut self, probe:Probe) -> Reading {
        proof { use_type_invariant(&*self); }
        let r = observe(&mut self.kernel,probe);
        let ghost previous = self.log@;
        self.log = Ghost(previous.push((probe,r)));
        proof {
            assert(self.prior@ + self.log@ =~= (self.prior@ + previous).push((probe,r)));
            assert(self.kernel.queries().drop_last() =~= old(self).kernel.queries());
            assert((self.prior@ + self.log@).drop_last() =~= self.prior@ + previous);
            assert(libc::EINTR == caller::INTERRUPTED);
            assert forall|i:int| 0<= i < self.log@.len() implies describes(self.kernel.image(), #[trigger] self.log@[i]) by {
                if i < previous.len() { assert(self.log@[i] == previous[i]); }
            }
            if self.initial@.0 {
                assert forall|i:int| 0<= i < self.log@.len() implies reliable_reply(self.kernel.image(), #[trigger] self.log@[i]) by {
                    if i < previous.len() { assert(self.log@[i] == previous[i]); }
                }
            }
        }
        r
    }

    fn save(&mut self,bits:u8) {
        proof { use_type_invariant(&*self); }
        store(&self.word,&mut self.permission,bits);
        self.saved = Ghost(true);
    }
}

fn store(word:&AtomicU8, permission:&mut Tracked<PermissionU8>, bits:u8)
    requires word.id() == old(permission)@.id(),
    ensures word.id() == final(permission)@.id(), final(permission)@.value() == bits,
    no_unwind
{
    let permission = Tracked(permission.borrow_mut());
    include!(concat!(env!("NATIVE_INVOCATION"), "/save.rs"));
}

pub(super) fn load(word:&AtomicU8, permission:Tracked<&PermissionU8>) -> (state:CallerState)
    requires word.id() == permission@.id(),
    ensures caller::decodes(permission@.value(),state),
{ include!(concat!(env!("NATIVE_INVOCATION"), "/load.rs")) }

// The no-hook path reads the actual static initializer before any save.
pub(super) fn without_hook() -> (state:CallerState)
    ensures !caller::restore_needed(state),
{
    let (word,permission)=include!(concat!(env!("NATIVE_INVOCATION"),"/word.rs"));
    let state=load(&word,Tracked(permission.borrow()));
    assert(permission@.value()==0);
    assert(0u8 & 1==0 && 0u8 & 2==0 && 0u8 & 4==0 && 0u8 & 8==0) by(bit_vector);
    assert forall|fd:int| 0<=fd<3 implies !#[trigger] state.closed_stdio@[fd] by {
        assert(fd==0 || fd==1 || fd==2);
    }
    state
}

proof fn answer_sources(image:Image, log:Observations, faithful:bool)
    requires caller::scheduled(log),
        forall|i:int| 0 <= i < log.len() ==> describes(image, #[trigger] log[i]),
        faithful ==> forall|i:int| 0 <= i < log.len() ==> reliable_reply(image, #[trigger] log[i]),
    ensures forall|i:int| 0 <= i < caller::answers(log).len() ==> {
        let entry = #[trigger] caller::answers(log)[i];
        describes(image,entry) && entry.0 == if i < 3 { Probe::Flags(i as i32) } else { Probe::Pipe }
    }, faithful ==> forall|i:int| 0 <= i < caller::answers(log).len() ==>
        reliable_reply(image, #[trigger] caller::answers(log)[i]) &&
        (caller::answers(log)[i].1.result >= 0 || caller::answers(log)[i].1.errno != libc::EINTR),
    decreases log.len(),
{
    reveal(Seq::filter);
    if log.len() > 0 {
        let prior = log.drop_last();
        let last = log.last();
        assert(log =~= prior.push(last));
        assert(libc::EINTR == caller::INTERRUPTED);
        answer_sources(image,prior,faithful);
    }
}

pub(super) open spec fn recorded<K:Linux>(initial:&K, after:&K, receipt:CaptureRecord, state:CallerState) -> bool {
    let (log,bits) = receipt;
    &&& after.queries() == initial.queries() + log
    &&& exec_frame(after) == exec_frame(initial) && after.pipe_calls()==initial.pipe_calls()
    &&& caller::captured(log,libc::SIG_IGN,bits) && caller::decodes(bits,state)
    &&& forall|i:int| 0 <= i < log.len() ==> describes(initial.image(), #[trigger] log[i])
}

pub(super) fn startup<K:Linux>(kernel:K) -> (r:(K, CallerState, Ghost<CaptureRecord>))
    requires !(kernel.errno_state() is Pending),
    ensures r.0.image() == kernel.image(), !(r.0.errno_state() is Pending), r.0.installed() == kernel.installed(),
        r.0.frame() == kernel.frame(), r.0.faithful_capture() == kernel.faithful_capture(),
        recorded(&kernel,&r.0,r.2@,r.1),
        kernel.faithful_capture() ==> inherited(r.1,kernel.image()),
{
    let (word,permission) = include!(concat!(env!("NATIVE_INVOCATION"), "/word.rs"));
    let ghost initial = (kernel.faithful_capture(),kernel.installed());
    let prior = Ghost(kernel.queries());
    proof { assert(kernel.queries() + Seq::<(Probe,Reading)>::empty() =~= kernel.queries()); }
    let mut io = StartupQueries { kernel, word, permission, prior, log:Ghost(Seq::empty()), saved:Ghost(false), initial:Ghost(initial) };
    include!(concat!(env!("NATIVE_INVOCATION"), "/capture.rs"));
    proof { use_type_invariant(&io); }
    let state = load(&io.word,Tracked(io.permission.borrow()));
    let ghost bits = io.permission@.value();
    proof {
        use_type_invariant(&io);
        assert(io.initial@ == initial);
        assert(io.reads() == io.log@);
        assert(io.kernel.queries() =~= kernel.queries() + io.log@);
        let final_reads = caller::answers(io.reads());
        assert(caller::captured(io.reads(),libc::SIG_IGN,bits) && caller::decodes(bits,state));
        answer_sources(io.kernel.image(),io.reads(),initial.0);
        assert(final_reads[3].0 == Probe::Pipe);
        if initial.0 {
            assert(final_reads[3].1.result == 0);
            assert forall|fd:u32| fd < 3 implies #[trigger] state.closed_stdio@[fd as int] ==
                !io.kernel.image().0.contains_key(fd) by {
                let answer = final_reads[fd as int];
                assert(answer.0 == Probe::Flags(fd as i32));
                assert(fd == 0 || fd == 1 || fd == 2);
            }
        }
    }
    (io.kernel,state,Ghost((io.log@,bits)))
}

pub(super) open spec fn inherited(state:CallerState,image:Image) -> bool {
    &&& forall|fd:u32| fd < 3 ==> #[trigger] state.closed_stdio@[fd as int] == !image.0.contains_key(fd)
    &&& state.sigpipe_ignored == (image.1 == libc::SIG_IGN)
}

pub(super) fn last_error<K:Linux>(kernel:&mut K) -> (r:i32)
    requires old(kernel).errno_state() is Pending,
    ensures final(kernel).errno_state() == Errno::Read(r), final(kernel).image() == old(kernel).image(),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)),
        old(kernel).errno_state() == Errno::Pending(r), final(kernel).interrupts() == old(kernel).interrupts(),
        final(kernel).pipe_calls() == old(kernel).pipe_calls(),
    no_unwind
{ include!(concat!(env!("NATIVE_INVOCATION"), "/last_error.rs")) }

// A failed request leaves the old disposition and returns its own errno.
pub(super) open spec fn pipe_attempt<K:Linux>(before:&K,after:&K,action:usize,ok:bool) -> bool {
    before.image().1 != libc::SIG_ERR && after.pipe_calls() == before.pipe_calls().push((action,
        if ok { before.image().1 } else { libc::SIG_ERR }))
}

pub(super) open spec fn pipe_effect<K:Linux>(before:&K,after:&K,action:usize,r:Result<(),i32>) -> bool {
    &&& pipe_attempt(before,after,action,r is Ok)
    &&& after.image() == (before.image().0,if r is Ok { action } else { before.image().1 })
    &&& after.errno_state() == match r { Ok(()) => Errno::Clear, Err(e) => Errno::Read(e) }
}

pub(super) fn default_pipe<K:Linux>(kernel:&mut K) -> (r:Result<(),i32>)
    requires old(kernel).image().1 != libc::SIG_ERR,
    ensures pipe_effect(old(kernel),final(kernel),libc::SIG_DFL,r),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).image().1 != libc::SIG_ERR,
    no_unwind
{
    assert(libc::SIG_DFL != libc::SIG_ERR) by (bit_vector);
    include!(concat!(env!("RUST_EXEC_TAIL"), "/raw_reset.rs"));
    Ok(())
}

fn set_descriptor_flags<K:Linux>(kernel:&mut K, fd:u32, flags:i32) -> (raw:i32)
    requires fd < 3, flags == libc::FD_CLOEXEC, !(old(kernel).errno_state() is Pending),
    ensures raw == 0 || raw == -1, (raw == -1) == (final(kernel).errno_state() is Pending),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)),
        raw == 0 ==> final(kernel).errno_state() == Errno::Clear,
        final(kernel).errno_state() == Errno::Pending(libc::EBADF) ==> !old(kernel).image().0.contains_key(fd),
        final(kernel).image() == (set_bit(old(kernel).image().0,fd,true,
            if raw == 0 { Ok(()) } else { Err(()) }), old(kernel).image().1),
        final(kernel).pipe_calls() == old(kernel).pipe_calls(),
    no_unwind
{ include!(concat!(env!("NATIVE_INVOCATION"), "/set.rs")) }

fn mark<K:Linux>(kernel:&mut K,fd:u32) -> (r:Result<(),i32>)
    requires fd < 3, !(old(kernel).errno_state() is Pending),
    ensures !(final(kernel).errno_state() is Pending), final(kernel).image().1 == old(kernel).image().1,
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)),
        final(kernel).image().0 == set_bit(old(kernel).image().0,fd,true,r),
        match final(kernel).errno_state() {
            Errno::Clear | Errno::Read(libc::EBADF) => r is Ok,
            Errno::Read(e) => r == Err(e),
            Errno::Pending(_) => false,
        },
        final(kernel).pipe_calls() == old(kernel).pipe_calls(),
    no_unwind
{
    let out = include!(concat!(env!("NATIVE_INVOCATION"), "/mark.rs"));
    proof { assert(final(kernel).image().0 =~= set_bit(old(kernel).image().0,fd,true,out)); }
    out
}

// Writing stderr may change the write trace but cannot perform any of these operations.
pub(super) open spec fn same_activity<K:Linux>(before:&K,after:&K)->bool {
    &&& before.native_calls()==after.native_calls()
    &&& before.self_links()==after.self_links()
    &&& before.shutdown()==after.shutdown()
}

pub(super) open spec fn guard_attempt<K:Linux>(before:&K, after:&K, success:bool) -> bool {
    pipe_attempt(before,after,libc::SIG_IGN,success) && same_activity(before,after)
}

pub(super) fn ignore_sigpipe<K:Linux>(kernel:&mut K) -> (r:Result<(),i32>)
    requires !(old(kernel).errno_state() is Pending), old(kernel).image().1 != libc::SIG_ERR,
    ensures pipe_effect(old(kernel),final(kernel),libc::SIG_IGN,r),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).image().1 != libc::SIG_ERR,
    no_unwind
{
    assert(libc::SIG_IGN != libc::SIG_ERR) by (bit_vector);
    include!(concat!(env!("NATIVE_INVOCATION"), "/ignore.rs"))
}

struct Restore<K:Linux> {
    kernel: K,
    marked: Ghost<Set<u32>>,
    failed: Ghost<Option<(u32,i32)>>,
    pipe: Ghost<Option<Result<(),i32>>>,
}

impl<K:Linux> Restore<K> {
    #[verifier::type_invariant]
    spec fn connected(&self) -> bool {
        &&& !(self.kernel.errno_state() is Pending) && self.kernel.image().1 != libc::SIG_ERR
        &&& self.kernel.installed() is None
        &&& self.failed@ matches Some((_,e)) ==> self.kernel.errno_state() == Errno::Read(e)
        &&& self.pipe@ matches Some(Err(e)) ==> self.kernel.errno_state() == Errno::Read(e)
    }

    // Recover the incoming call prefix and action from the actual raw reply.
    spec fn incoming(&self) -> Option<(PipeCalls,usize)> {
        let calls=self.kernel.pipe_calls();
        match self.pipe@ {
            None => Some((calls,self.kernel.image().1)),
            Some(r) => if calls.len()>0 && calls.last().0==libc::SIG_IGN &&
                (calls.last().1==libc::SIG_ERR)==(r is Err) {
                Some((calls.drop_last(),if r is Ok {calls.last().1} else {self.kernel.image().1}))
            } else {None},
        }
    }
}

impl<K:Linux> RestoreIo for Restore<K> {
    type Error=i32;
    type Frame=(ExecFrame<K::Auxiliary>,Option<(PipeCalls,usize)>);

    closed spec fn frame(&self) -> Self::Frame { (exec_frame(&self.kernel),self.incoming()) }
    closed spec fn table(&self) -> DescriptorTable { self.kernel.image().0 }
    closed spec fn confirmed(&self) -> Set<u32> { self.marked@ }
    closed spec fn failed(&self) -> Option<(u32,i32)> { self.failed@ }
    closed spec fn pipe(&self) -> Option<Result<(),i32>> { self.pipe@ }
    closed spec fn sigpipe(&self) -> usize { self.kernel.image().1 }
    closed spec fn ignored_pipe() -> usize { libc::SIG_IGN }

    fn close_on_exec(&mut self,fd:u32) -> Result<(),i32> {
        proof { use_type_invariant(&*self); }
        let r = mark(&mut self.kernel,fd);
        match r {
            Ok(()) => { self.marked = Ghost(self.marked@.insert(fd)); }
            Err(e) => { self.failed = Ghost(Some((fd,e))); }
        }
        r
    }

    fn ignore_pipe(&mut self) -> Result<(),i32> {
        proof { use_type_invariant(&*self); assert(self.failed@ is None && self.pipe@ is None); }
        let r = include!(concat!(env!("NATIVE_INVOCATION"), "/restore_pipe.rs"));
        proof {assert(self.kernel.pipe_calls().drop_last() =~= old(self).kernel.pipe_calls());}
        self.pipe = Ghost(Some(r));
        r
    }
}


fn restore<K:Linux>(kernel:K,state:CallerState) -> (r:(Restore<K>,Result<(),i32>))
    requires !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR, kernel.installed() is None,
    ensures !(r.0.kernel.errno_state() is Pending),
        exec_frame(&r.0.kernel) == exec_frame(&kernel), r.0.incoming()==Some((kernel.pipe_calls(),kernel.image().1)),
        r.1 matches Err(e) ==> r.0.kernel.errno_state() == Errno::Read(e),
        caller::restored(kernel.image().0,kernel.image().1,&r.0,state,r.1),
{
    let mut io = Restore { kernel, marked:Ghost(Set::empty()), failed:Ghost(None), pipe:Ghost(None) };
    let result = include!(concat!(env!("NATIVE_INVOCATION"), "/restore.rs"));
    proof { use_type_invariant(&io); }
    (io,result)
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

// The action is reached only after every requested descriptor change.
pub(super) open spec fn restore_calls(prior:PipeCalls,calls:PipeCalls,before:Image,after:Image,
        state:CallerState,result:Result<(),i32>) -> bool {
    if !state.sigpipe_ignored { calls==prior }
    else if result is Ok { calls==prior.push((libc::SIG_IGN,before.1)) }
    else {
        (calls==prior.push((libc::SIG_IGN,libc::SIG_ERR)) && after.0==prefix_closed(before.0,state,3))
        || (calls==prior && exists|stop:u32| stop<3 && state.closed_stdio@[stop as int]
            && after.0==#[trigger] prefix_closed(before.0,state,stop))
    }
}

pub(super) fn call_restore<K:Linux>(kernel:K,state:CallerState) -> (r:(K,Result<(),i32>))
    requires !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR, kernel.installed() is None,
    ensures !(r.0.errno_state() is Pending), r.0.image().1 != libc::SIG_ERR,
        r.0.installed() is None,
        exec_frame(&r.0) == exec_frame(&kernel),
        r.1 matches Err(e) ==> r.0.errno_state() == Errno::Read(e),
        restore_effect(kernel.image(),r.0.image(),state,r.1),
        restore_calls(kernel.pipe_calls(),r.0.pipe_calls(),kernel.image(),r.0.image(),state,r.1),
{
    let (io,result) = restore(kernel,state);
    proof {
        use_type_invariant(&io);
        if io.pipe() is Some {
            assert(io.kernel.pipe_calls() =~= kernel.pipe_calls().push(io.kernel.pipe_calls().last()));
        }
        let boundary = match io.failed() { Some((fd,_)) => fd, None => 3 };
        assert(io.kernel.image().0 == prefix_closed(kernel.image().0,state,boundary));
        assert(restore_effect(kernel.image(),io.kernel.image(),state,result));
    }
    (io.kernel,result)
}

}
