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
    pub use crate::caller::abi::*;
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

fn fcntl<K: Linux>(kernel: &mut K, fd: i32, command: i32, flags: i32) -> (value: i32)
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

fn observe<K:Linux>(kernel:&mut K, probe:Probe) -> (r:Reading)
    requires !(old(kernel).errno_state() is Pending), probe matches Probe::Flags(fd) ==> 0 <= fd < 3,
    ensures final(kernel).image() == old(kernel).image(), describes(old(kernel).image(),(probe,r)),
        final(kernel).queries() == old(kernel).queries().push((probe,r)),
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
    Reading { result,errno,handler }
}

struct StartupQueries<K:Linux> {
    kernel: K,
    word: AtomicU8,
    permission: Tracked<PermissionU8>,
    log: Ghost<Observations>,
    prior: Ghost<Observations>,
    saved: Ghost<bool>,
}

impl<K:Linux> StartupQueries<K> {
    #[verifier::type_invariant]
    spec fn connected(&self) -> bool {
        &&& self.word.id() == self.permission@.id()
        &&& !(self.kernel.errno_state() is Pending)
        &&& forall|i:int| 0 <= i < self.log@.len() ==> describes(self.kernel.image(), #[trigger] self.log@[i])
    }
}

impl<K:Linux> Capture for StartupQueries<K> {
    type Observation = (Observations,bool,Image, Option<InstalledImage>, ExecFrame<K::Auxiliary>, PipeCalls);
    // The capture driver starts at an empty local log. Each append
    // preserves its equality to the suffix of actual primitive replies.
    closed spec fn observed(&self) -> Self::Observation {
        (self.prior@,self.kernel.queries() == self.prior@ + self.log@,
            self.kernel.image(),self.kernel.installed(),exec_frame(&self.kernel),self.kernel.pipe_calls())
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
    word.store(permission,bits);
}

pub(super) fn load(word:&AtomicU8, permission:Tracked<&PermissionU8>) -> (state:CallerState)
    requires word.id() == permission@.id(),
    ensures caller::decodes(permission@.value(),state),
{ caller::unpack(word.load(permission)) }

// The no-hook path reads the actual static initializer before any save.
pub(super) fn without_hook() -> (state:CallerState)
    ensures !caller::restore_needed(state),
{
    let (word,permission)=AtomicU8::new(caller::INITIAL_INVOCATION);
    let state=load(&word,Tracked(permission.borrow()));
    assert(permission@.value()==0);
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

// Keep the constructor's atomic and its permission until command creation.
pub(super) struct Saved {
    word:AtomicU8,
    permission:Tracked<PermissionU8>,
    log:Ghost<Observations>,
}

impl Saved {
    #[verifier::type_invariant]
    spec fn owns(&self) -> bool { self.permission@.id()==self.word.id() }

    pub(super) closed spec fn record(&self) -> CaptureRecord {
        (self.log@,self.permission@.value())
    }

    pub(super) fn read(self) -> (state:CallerState)
        ensures caller::decodes(self.record().1,state),
    {
        proof { use_type_invariant(&self); }
        load(&self.word,Tracked(self.permission.borrow()))
    }
}

pub(super) fn startup<K:Linux>(kernel:K) -> (r:(K, Saved))
    requires !(kernel.errno_state() is Pending),
    ensures r.0.image() == kernel.image(), !(r.0.errno_state() is Pending), r.0.installed() == kernel.installed(),
        r.0.frame() == kernel.frame(),
        recorded(&kernel,&r.0,r.1.record()),
{
    let (word,permission) = AtomicU8::new(caller::INITIAL_INVOCATION);
    let prior = Ghost(kernel.queries());
    proof { assert(kernel.queries() + Seq::<(Probe,Reading)>::empty() =~= kernel.queries()); }
    let mut io = StartupQueries { kernel, word, permission, prior, log:Ghost(Seq::empty()), saved:Ghost(false) };
    caller::capture(&mut io,libc::SIG_IGN);
    proof {
        use_type_invariant(&io);
        assert(io.reads() == io.log@);
        assert(io.kernel.queries() =~= kernel.queries() + io.log@);
    }
    (io.kernel,Saved {word:io.word,permission:io.permission,log:io.log})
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

pub(super) fn default_pipe<K:Linux>(kernel:&mut K) -> (r:Result<(),i32>)
    requires old(kernel).image().1 != libc::SIG_ERR,
    ensures pipe_effect(old(kernel),final(kernel),libc::SIG_DFL,r), final(kernel).marks() == old(kernel).marks(),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).image().1 != libc::SIG_ERR,
    no_unwind
{
    assert(libc::SIG_DFL != libc::SIG_ERR);
    if kernel.signal(libc::SIGPIPE,libc::SIG_DFL) == libc::SIG_ERR {
        return Err(last_error(kernel));
    }
    Ok(())
}

// These are actual F_SETFD operands and signed Linux replies. A closed slot
// needs no further action when Linux reports EBADF.
pub(super) open spec fn accepted(raw:i64) -> bool { raw == 0 || raw == -(libc::EBADF as int) }

spec fn added<K:Linux>(a:&K,z:&K,fd:u32) -> bool {
    let raw = z.marks().last().1;
    let request = fcntl::call(K::fcntl_target().abi(),fd as i32,libc::F_SETFD,libc::FD_CLOEXEC);
    &&& z.marks() == a.marks().push((request,raw,a.pipe_calls().len()))
    &&& fcntl::effect(a.image().0,z.image().0,fd as i32,libc::F_SETFD,raw)
}

pub(super) open spec fn confirmed(log:Marks) -> Set<u32> {
    let slots = log.map_values(|call:Mark| call.0.fd as u32);
    if rejected(log) is Some { slots.drop_last().to_set() } else { slots.to_set() }
}

pub(super) open spec fn rejected(log:Marks) -> Option<(u32,i32)> {
    let (request,raw,_) = log.last();
    if log.len() > 0 && !accepted(raw) { Some((request.fd as u32,(-(raw as int)) as i32)) } else { None }
}

#[verifier::opaque]
pub(super) open spec fn ordered(target:fcntl::Target,live:Set<u32>,pipes:nat,log:Marks) -> bool {
    forall|i:int| 0 <= i < log.len() ==> {
        let (request,raw,at) = #[trigger] log[i];
        &&& at == pipes
        &&& fcntl::admitted(target,request) && request.command == libc::F_SETFD
        &&& -4095 <= raw <= 0
        &&& raw == 0 ==> live.contains(request.fd as u32)
        &&& raw == -(libc::EBADF as int) ==> !live.contains(request.fd as u32)
        &&& i+1 < log.len() ==> accepted(raw) && request.fd < log[i+1].0.fd
    }
}

proof fn extend(target:fcntl::Target,live:Set<u32>,pipes:nat,log:Marks,request:fcntl::Request,raw:i64)
    requires ordered(target,live,pipes,log), rejected(log) is None,
        fcntl::admitted(target,request), request.command == libc::F_SETFD, -4095 <= raw <= 0,
        raw == 0 ==> live.contains(request.fd as u32),
        raw == -(libc::EBADF as int) ==> !live.contains(request.fd as u32),
        forall|fd:u32| #[trigger] confirmed(log).contains(fd) ==> fd < request.fd,
    ensures ordered(target,live,pipes,log.push((request,raw,pipes))),
        confirmed(log.push((request,raw,pipes))) == if accepted(raw) {confirmed(log).insert(request.fd as u32)} else {confirmed(log)},
{
    reveal(ordered);
    let next = log.push((request,raw,pipes));
    let slots = log.map_values(|call:Mark| call.0.fd as u32);
    let fd = request.fd as u32;
    assert(next.map_values(|call:Mark| call.0.fd as u32) =~= slots.push(fd));
    assert(slots.push(fd).drop_last() =~= slots);
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    assert(slots.push(fd).to_set() =~= slots.to_set().insert(fd));
    assert forall|i:int| 0 <= i < log.len() implies (#[trigger] next[i]).0.fd < next[i+1].0.fd
        && accepted(next[i].1) by {
        if i+1 == log.len() {
            assert(log.last() == log[i]);
            assert(slots[i] == log[i].0.fd as u32);
            assert(confirmed(log).contains(log[i].0.fd as u32));
        }
    }
}

fn set_descriptor_flags<K:Linux>(kernel:&mut K, fd:u32, flags:i32) -> (raw:i32)
    requires fd < 3, flags == libc::FD_CLOEXEC, !(old(kernel).errno_state() is Pending),
    ensures raw == 0 || raw == -1, (raw == -1) == (final(kernel).errno_state() is Pending),
        added(old(kernel),final(kernel),fd),
        (raw == 0) == (final(kernel).marks().last().1 == 0),
        final(kernel).marks().last().1 == if raw == 0 { 0int } else { -(final(kernel).errno_state()->Pending_0 as int) },
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)),
        raw == 0 ==> final(kernel).errno_state() == Errno::Clear,
        final(kernel).errno_state() == Errno::Pending(libc::EBADF) ==> !old(kernel).image().0.contains_key(fd),
        final(kernel).image() == (set_bit(old(kernel).image().0,fd,true,
            if raw == 0 { Ok(()) } else { Err(()) }), old(kernel).image().1),
        final(kernel).pipe_calls() == old(kernel).pipe_calls(),
    no_unwind
{ fcntl(kernel,fd as i32,libc::F_SETFD,flags) }

fn mark<K:Linux>(kernel:&mut K,fd:u32) -> (r:Result<(),i32>)
    requires fd < 3, !(old(kernel).errno_state() is Pending),
    ensures !(final(kernel).errno_state() is Pending), final(kernel).image().1 == old(kernel).image().1,
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)),
        final(kernel).image().0 == set_bit(old(kernel).image().0,fd,true,r),
        added(old(kernel),final(kernel),fd),
        (r is Ok) == accepted(final(kernel).marks().last().1),
        r matches Err(e) ==> final(kernel).marks().last().1 == -(e as int),
        match final(kernel).errno_state() {
            Errno::Clear | Errno::Read(libc::EBADF) => r is Ok,
            Errno::Read(e) => r == Err(e),
            Errno::Pending(_) => false,
        },
        final(kernel).pipe_calls() == old(kernel).pipe_calls(),
    no_unwind
{
    let out = if set_descriptor_flags(kernel,fd,libc::FD_CLOEXEC) == 0 {
        Ok(())
    } else {
        let error = last_error(kernel);
        if error == libc::EBADF { Ok(()) } else { Err(error) }
    };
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
    &&& pipe_attempt(before,after,libc::SIG_IGN,success) && same_activity(before,after)
    &&& !success ==> pipe_reply(before.pipe_calls(),after) matches Some(Err(_))
}

pub(super) fn ignore_sigpipe<K:Linux>(kernel:&mut K) -> (r:Result<(),i32>)
    requires !(old(kernel).errno_state() is Pending), old(kernel).image().1 != libc::SIG_ERR,
    ensures pipe_effect(old(kernel),final(kernel),libc::SIG_IGN,r), final(kernel).marks() == old(kernel).marks(),
        final(kernel).installed() == old(kernel).installed(),
        exec_frame(final(kernel)) == exec_frame(old(kernel)), final(kernel).image().1 != libc::SIG_ERR,
    no_unwind
{
    assert(libc::SIG_IGN != libc::SIG_ERR);
    if kernel.signal(libc::SIGPIPE,libc::SIG_IGN) == libc::SIG_ERR {
        return Err(last_error(kernel));
    }
    Ok(())
}

struct Restore<K:Linux> {
    kernel: K,
    prior: Ghost<Controls>,
}

impl<K:Linux> Restore<K> {
    spec fn log(&self) -> Marks { self.kernel.marks().skip(self.prior@.1.len() as int) }

    #[verifier::type_invariant]
    spec fn connected(&self) -> bool {
        &&& !(self.kernel.errno_state() is Pending) && self.kernel.image().1 != libc::SIG_ERR
        &&& self.kernel.installed() is None
        &&& self.kernel.marks() == self.prior@.1 + self.log()
        &&& ordered(K::fcntl_target(),self.kernel.image().0.dom(),self.prior@.0.len(),self.log())
        &&& rejected(self.log()) matches Some((_,e)) ==> self.kernel.errno_state() == Errno::Read(e)
        &&& self.pipe() is None ==> self.kernel.pipe_calls() == self.prior@.0
    }

    // Only a successful assignment returns the prior action.
    spec fn incoming(&self) -> Option<usize> {
        let calls = self.kernel.pipe_calls();
        if let Some(r) = self.pipe() {
            if calls == self.prior@.0.push((libc::SIG_IGN,calls.last().1)) {
                Some(if r is Ok {calls.last().1} else {self.kernel.image().1})
            } else { None }
        } else { Some(self.kernel.image().1) }
    }
}

impl<K:Linux> RestoreIo for Restore<K> {
    type Error=i32;
    type Frame=(ExecFrame<K::Auxiliary>,Option<usize>,Controls);

    closed spec fn frame(&self) -> Self::Frame { (exec_frame(&self.kernel),self.incoming(),self.prior@) }
    closed spec fn table(&self) -> DescriptorTable { self.kernel.image().0 }
    closed spec fn confirmed(&self) -> Set<u32> { confirmed(self.log()) }
    closed spec fn failed(&self) -> Option<(u32,i32)> { rejected(self.log()) }
    closed spec fn pipe(&self) -> Option<Result<(),i32>> { pipe_reply(self.prior@.0,&self.kernel) }
    closed spec fn sigpipe(&self) -> usize { self.kernel.image().1 }
    closed spec fn ignored_pipe() -> usize { libc::SIG_IGN }

    fn close_on_exec(&mut self,fd:u32) -> Result<(),i32> {
        proof {
            use_type_invariant(&*self);
            let log = self.log();
            assert forall|z:K| #[trigger] added(&self.kernel,&z,fd) implies {
                let next = z.marks().skip(self.prior@.1.len() as int);
                &&& z.marks() == self.prior@.1 + next && ordered(K::fcntl_target(),z.image().0.dom(),self.prior@.0.len(),next)
                &&& next == log.push(z.marks().last())
                &&& confirmed(next) == if accepted(z.marks().last().1) {confirmed(log).insert(fd)} else {confirmed(log)}
            } by {
                let (request,raw,pipes) = z.marks().last();
                assert(request.fd == fd);
                assert forall|i:u32| #[trigger] confirmed(log).contains(i) implies i < request.fd by {
                    assert(self.confirmed().contains(i));
                }
                extend(K::fcntl_target(),self.kernel.image().0.dom(),pipes,log,request,raw);
                assert(z.image().0.dom() =~= self.kernel.image().0.dom());
                assert(z.marks().skip(self.prior@.1.len() as int) =~= log.push((request,raw,pipes)));
                assert(z.marks() =~= self.prior@.1 + log.push((request,raw,pipes)));
            }
        }
        mark(&mut self.kernel,fd)
    }

    fn ignore_pipe(&mut self) -> Result<(),i32> {
        proof { use_type_invariant(&*self); }
        let result = ignore_sigpipe(&mut self.kernel);
        proof { if let Ok(unit) = result { assert(unit == ()); } }
        result
    }
}

fn restore<K:Linux>(kernel:K,state:CallerState) -> (r:(Restore<K>,Result<(),i32>))
    requires !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR, kernel.installed() is None,
    ensures !(r.0.kernel.errno_state() is Pending),
        exec_frame(&r.0.kernel) == exec_frame(&kernel), r.0.incoming()==Some(kernel.image().1),
        r.1 matches Err(e) ==> r.0.kernel.errno_state() == Errno::Read(e),
        r.0.prior@ == controls(&kernel),
        caller::restored(kernel.image().0,kernel.image().1,&r.0,state,r.1),
{
    assert(ordered(K::fcntl_target(),kernel.image().0.dom(),kernel.pipe_calls().len(),
        kernel.marks().skip(kernel.marks().len() as int))) by { reveal(ordered); }
    let mut io = Restore { kernel, prior:Ghost(controls(&kernel)) };
    assert(io.log() =~= Seq::<Mark>::empty());
    assert(io.kernel.marks() =~= io.prior@.1 + io.log());
    assert(io.confirmed() =~= Set::<u32>::empty());
    let result = caller::restore(&mut io,state);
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
pub(super) open spec fn restore_calls(target:fcntl::Target,prior:Controls,calls:Controls,before:Image,after:Image,
        state:CallerState,result:Result<(),i32>) -> bool {
    let log = calls.1.skip(prior.1.len() as int);
    let stop = match rejected(log) { Some((fd,_)) => fd, None => 3u32 };
    &&& calls.1 == prior.1 + log && ordered(target,before.0.dom(),prior.0.len(),log)
    &&& forall|fd:u32| #[trigger] confirmed(log).contains(fd) == (fd < stop && state.closed_stdio@[fd as int])
    &&& after.0 == prefix_closed(before.0,state,stop)
    &&& match rejected(log) {
        Some((fd,e)) => fd < 3 && state.closed_stdio@[fd as int] && calls.0 == prior.0 && result == Err(e),
        None => if state.sigpipe_ignored {
            calls.0 == prior.0.push((libc::SIG_IGN,if result is Ok {before.1} else {libc::SIG_ERR}))
        } else { calls.0 == prior.0 && result is Ok },
    }
}

pub(super) fn call_restore<K:Linux>(kernel:K,state:CallerState) -> (r:(K,Result<(),i32>))
    requires !(kernel.errno_state() is Pending), kernel.image().1 != libc::SIG_ERR, kernel.installed() is None,
    ensures !(r.0.errno_state() is Pending), r.0.image().1 != libc::SIG_ERR,
        r.0.installed() is None,
        exec_frame(&r.0) == exec_frame(&kernel),
        r.1 matches Err(e) ==> r.0.errno_state() == Errno::Read(e),
        restore_effect(kernel.image(),r.0.image(),state,r.1),
        restore_calls(K::fcntl_target(),controls(&kernel),controls(&r.0),kernel.image(),r.0.image(),state,r.1),
{
    let (io,result) = restore(kernel,state);
    proof {
        use_type_invariant(&io);
        let boundary = match io.failed() { Some((fd,_)) => fd, None => 3 };
        assert(io.kernel.image().0 == prefix_closed(kernel.image().0,state,boundary));
        assert(io.kernel.image().0.dom() =~= kernel.image().0.dom());
        assert(restore_effect(kernel.image(),io.kernel.image(),state,result));
    }
    (io.kernel,result)
}

}
