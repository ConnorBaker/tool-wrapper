//! Returning GNU and musl fdopendir on an already owned Linux descriptor.

pub(super) use crate::native_directory_stat::BlockStat;
use crate::{
    native_commit::musl_return,
    native_directory::{self, Allocations, Physical, Slots},
    native_directory_stat::{self, Observed},
    native_fcntl::{self, Target},
    native_pipes::gnu_return,
    native_readdir::{self, ScanState},
};
use vstd::prelude::*;

macro_rules! pinned {
    ($part:literal) => {
        include!(concat!(env!("NATIVE_FDOPENDIR"), "/", $part, ".rs"))
    };
}

verus! {

pub(super) const EBADF:i32 = 9;
pub(super) const EINVAL:i32 = 22;
pub(super) const ENOTDIR:i32 = 20;
pub(super) const O_PATH:i32 = 0o10000000;
pub(super) const O_ACCMODE:i32 = 3;
pub(super) const O_WRONLY:i32 = 1;
pub(super) const F_GETFL:i32 = 3;

pub(super) open spec fn directory(info:BlockStat)->bool {info.stat.mode & 0o170000 == 0o040000}

fn directory_mode(info:BlockStat)->(yes:bool)
    ensures yes==directory(info),
{ info.stat.mode & 0o170000 == 0o040000 }

pub(super) open spec fn clamped(info:BlockStat)->usize {
    let hint=info.block_size as usize;
    if hint<32768 {32768} else if hint>1048576 {1048576} else {hint}
}

pub(super) fn clamp(info:BlockStat)->(r:usize)
    ensures r==clamped(info),
{
    let hint=info.block_size as usize;
    pinned!("clamp")
}

pub(super) enum Event {
    Status(i32,Result<BlockStat,i32>),
    Flags(u32,i32,i32,i64),
    Install(native_fcntl::Request,i64),
    Allocate(i32,usize,Result<(),i32>),
}

pub(super) struct Context<F> {
    pub frame:F,
    pub returning_context:bool,
    pub slots:Slots,
    pub allocations:Allocations,
    pub events:Seq<Event>,
}

impl<K:State> Physical for K {
    type Frame=K::FrameShape;
    open spec fn frame(&self)->Self::Frame {self.context().frame}
    open spec fn returning_context(&self)->bool {self.context().returning_context}
    open spec fn slots(&self)->Slots {self.context().slots}
    open spec fn allocations(&self)->Allocations {self.context().allocations}
}

pub(super) trait State: Observed<Context=Context<Self::FrameShape>> {
    type FrameShape;
    type Stream: ScanState;
}

pub(super) proof fn physical_view<K:State>(io:&K)
    ensures io.frame()==io.context().frame, io.slots()==io.context().slots,
        io.allocations()==io.context().allocations, io.returning_context()==io.context().returning_context,
{}

pub(super) trait Directory:State+native_directory_stat::Kernel {
    // Linux F_GETFL ignores the unused variadic word. The C call has
    // no third argument and its hardware register value is unspecified.
    fn flags(&mut self,number:u32,fd:i32,command:i32)->(raw:i64)
        requires fd>=0, command==F_GETFL, old(self).context().slots.contains_key(fd as u32),
        ensures crate::native_commit::unchanged_history(old(self),final(self)), final(self).metadata()==old(self).metadata(), final(self).context().frame==old(self).context().frame,
            final(self).context().returning_context==old(self).context().returning_context, final(self).context().events==old(self).context().events.push(Event::Flags(number,fd,command,raw)),
            -4095<=raw<=i32::MAX, final(self).context().slots==old(self).context().slots,
            final(self).context().allocations==old(self).context().allocations;

    fn install(&mut self,call:native_fcntl::Request)->(raw:i64)
        requires call.fd>=0, call.command==2, call.argument==1, old(self).context().slots.contains_key(call.fd as u32),
        ensures crate::native_commit::carries_slots(old(self),final(self)),
            final(self).history()==old(self).history().push((
                crate::native_commit::Call::SetFlags(call.opcode,call.fd,call.argument),
                crate::native_commit::unit_word(raw))),
            crate::native_commit::current_slots(final(self))==final(self).context().slots,
            final(self).metadata()==old(self).metadata(), final(self).context().frame==old(self).context().frame,
            final(self).context().returning_context==old(self).context().returning_context, final(self).context().events==old(self).context().events.push(Event::Install(call,raw)), -4095<=raw<=0,
            final(self).context().slots==native_directory::marked(old(self).context().slots,call.fd,raw),
            final(self).context().allocations==old(self).context().allocations,
            final(self).context().slots.contains_key(call.fd as u32);

    fn allocate(&mut self,fd:i32,target:Target,count:usize)->(r:Result<Self::Stream,i32>)
        requires fd>=0, 0<count, old(self).context().slots.contains_key(fd as u32),
        ensures crate::native_commit::unchanged_history(old(self),final(self)), final(self).metadata()==old(self).metadata(), final(self).context().frame==old(self).context().frame,
            final(self).context().returning_context==old(self).context().returning_context, final(self).context().slots==old(self).context().slots,
            final(self).context().events==old(self).context().events.push(Event::Allocate(fd,count,unit(r))),
            match r {
                Ok(stream)=>native_readdir::valid(stream) && stream.descriptor()==fd && stream.libc()==target &&
                    stream.allocation()==count && stream.cursor()==(native_readdir::Cursor{offset:0,size:0,tell:0}) &&
                    native_directory::fresh_allocations(old(self).context().allocations,final(self).context().allocations,fd,stream.key()),
                Err(_)=>final(self).context().allocations==old(self).context().allocations,
            };
}

pub(super) open spec fn unit<S>(r:Result<S,i32>)->Result<(),i32> {
    match r {Ok(_)=>Ok(()), Err(e)=>Err(e)}
}

spec fn signed(raw:i64)->i32 {if raw<0 {-1i32} else {raw as i32}}
spec fn errno(raw:i64)->i32 {(-raw) as i32}

spec fn denied(target:Target,info:BlockStat,raw:i64)->Option<i32> {
    if target is Gnu && raw<0 {Some(errno(raw))}
    else if signed(raw) & O_PATH!=0 {Some(EBADF)}
    else if target is Musl && !directory(info) {Some(ENOTDIR)}
    else if target is Gnu && signed(raw) & O_ACCMODE==O_WRONLY {Some(EINVAL)}
    else {None}
}

pub(super) open spec fn get_flags(target:Target,fd:i32,raw:i64)->Event {
    let call=native_fcntl::call(target.abi(),fd,F_GETFL,0);
    Event::Flags(call.opcode,fd,F_GETFL,raw)
}

pub(super) open spec fn mark(target:Target,fd:i32,raw:i64)->Event {
    Event::Install(native_fcntl::call(target.abi(),fd,2,1),raw)
}

// Each returning path reports the first failure allowed by its libc and
// retains the same live input descriptor. Allocation is the only step that
// can create a stream. The order of installation and allocation is public
// to descriptor observers, including a failure after a successful install.
pub(super) closed spec fn adopted<S:ScanState,F>(target:Target,fd:i32,trace:Seq<Event>,
    before:Context<F>,after:Context<F>,r:Result<S,i32>)->bool {
    &&& after.frame==before.frame && after.returning_context==before.returning_context
    &&& trace.len()>0
    &&& match trace[0] {
        Event::Status(slot,Err(e)) if slot==fd => trace.len()==1 && r==Err(e) && after.slots==before.slots,
        Event::Status(slot,Ok(info)) if slot==fd => {
            if target is Gnu && !directory(info) {trace.len()==1 && r==Err(ENOTDIR) && after.slots==before.slots}
            else {
                &&& trace.len()>1
                &&& match trace[1] {
                    Event::Flags(_,_,_,raw) if trace[1]==get_flags(target,fd,raw) => {
                        match denied(target,info,raw) {
                            Some(e)=>trace.len()==2 && r==Err(e) && after.slots==before.slots,
                            None if target is Gnu => match trace[2] {
                                Event::Install(_,raw) if trace[2]==mark(target,fd,raw) => {
                                    &&& after.slots==native_directory::marked(before.slots,fd,raw)
                                    &&& if raw<0 {trace.len()==3 && r==Err(errno(raw))}
                                        else {trace.len()==4 && trace[3]==Event::Allocate(fd,clamped(info),unit(r))}
                                },
                                _=>false,
                            },
                            None=> {
                                &&& trace[2]==Event::Allocate(fd,2048,unit(r))
                                &&& match r {
                                    Err(_)=>trace.len()==3 && after.slots==before.slots,
                                    Ok(_)=>trace.len()==4 && match trace[3] {
                                        Event::Install(_,raw)=>trace[3]==mark(target,fd,raw) && after.slots==native_directory::marked(before.slots,fd,raw),
                                        _=>false,
                                    },
                                }
                            },
                        }
                    },
                    _=>false,
                }
            }
        },
        _=>false,
    }
    &&& after.slots.contains_key(fd as u32)
    &&& after.slots[fd as u32].descriptor.description==before.slots[fd as u32].descriptor.description
    &&& after.slots[fd as u32].directory==before.slots[fd as u32].directory
    &&& allocation_effect(before.allocations,after.allocations,fd,r)
    &&& r matches Ok(stream) ==> native_readdir::valid(stream) && stream.descriptor()==fd && stream.libc()==target &&
        stream.cursor()==(native_readdir::Cursor{offset:0,size:0,tell:0})
}

pub(super) open spec fn allocation_effect<S:ScanState>(prior:Allocations,after:Allocations,fd:i32,r:Result<S,i32>)->bool {
    match r {
        Ok(stream)=>native_directory::fresh_allocations(prior,after,fd,stream.key()),
        Err(_)=>after==prior,
    }
}

fn getfl<K:Directory>(io:&mut K,target:Target,fd:i32)->(out:(i32,i32,Ghost<i64>))
    requires fd>=0, old(io).context().slots.contains_key(fd as u32),
    ensures crate::native_commit::unchanged_history(old(io),final(io)), final(io).metadata()==old(io).metadata(), final(io).context().frame==old(io).context().frame,
        final(io).context().returning_context==old(io).context().returning_context,
        final(io).context().slots==old(io).context().slots,
        final(io).context().allocations==old(io).context().allocations,
        final(io).context().events==old(io).context().events.push(get_flags(target,fd,out.2@)),
        -4095<=out.2@<=i32::MAX, out.0==signed(out.2@), out.2@<0 ==> out.1==errno(out.2@),
{
    let call=native_fcntl::request(target,fd,F_GETFL,0);
    let word=io.flags(call.opcode,call.fd,call.command);
    let (value,error)=match target {Target::Gnu(_)=>gnu_return(word),Target::Musl(_)=>musl_return(word)};
    (value,error,Ghost(word))
}

fn cloexec<K:Directory>(io:&mut K,target:Target,fd:i32)->(out:(Result<(),i32>,Ghost<i64>))
    requires fd>=0, old(io).context().slots.contains_key(fd as u32),
    ensures crate::native_commit::retains(old(io),final(io)), final(io).metadata()==old(io).metadata(), final(io).context().frame==old(io).context().frame,
        final(io).context().returning_context==old(io).context().returning_context,
        final(io).context().slots==native_directory::marked(old(io).context().slots,fd,out.1@),
        final(io).context().allocations==old(io).context().allocations,
        final(io).context().slots.contains_key(fd as u32),
        old(io).context().slots[fd as u32].descriptor.close_on_exec ==> final(io).context().slots==old(io).context().slots,
        final(io).context().allocations==old(io).context().allocations,
        final(io).context().events==old(io).context().events.push(mark(target,fd,out.1@)),
        out.0==if out.1@<0 {Err(errno(out.1@))} else {Ok(())}, out.1@<=0,
{
    let request=native_fcntl::request(target,fd,2,1);
    let raw=io.install(request);
    proof {
        if old(io).context().slots[fd as u32].descriptor.close_on_exec {
            assert(io.context().slots =~= old(io).context().slots);
        }
    }
    let (_,error)=native_fcntl::finish(target,raw);
    (match error {Some(error)=>Err(error),None=>Ok(())},Ghost(raw))
}

pub(super) closed spec fn sampled_admission<S:ScanState,F>(
    target:Target,fd:i32,before:Context<F>,after:Context<F>,metadata:Seq<native_directory_stat::Call>,
    r:Result<S,i32>,
) -> bool {
    exists|status:Result<BlockStat,i32>| #[trigger] native_directory_stat::observed(target,fd,metadata,status)
        && adopted(target,fd,seq![Event::Status(fd,status)] + after.events.skip(before.events.len() as int),
            before,after,r)
}

pub(super) fn fdopendir<K:Directory>(io:&mut K,target:Target,fd:i32)->(r:Result<K::Stream,i32>)
    requires fd>=0, old(io).context().slots.contains_key(fd as u32),
    ensures crate::native_commit::retains(old(io),final(io)),
        sampled_admission(target,fd,old(io).context(),final(io).context(),
            final(io).metadata().skip(old(io).metadata().len() as int),r),
        final(io).context().slots.contains_key(fd as u32),
        final(io).context().slots[fd as u32].descriptor.description==old(io).context().slots[fd as u32].descriptor.description,
        final(io).context().slots[fd as u32].directory==old(io).context().slots[fd as u32].directory,
        final(io).context().slots==old(io).context().slots ||
            final(io).context().slots==native_directory::marked(old(io).context().slots,fd,0),
        allocation_effect(old(io).context().allocations,final(io).context().allocations,fd,r),
        final(io).context().frame==old(io).context().frame,
        final(io).context().returning_context==old(io).context().returning_context,
        old(io).context().slots[fd as u32].descriptor.close_on_exec ==> final(io).context().slots==old(io).context().slots,
        r matches Ok(stream) ==> native_readdir::valid(stream) && stream.descriptor()==fd && stream.libc()==target &&
            stream.cursor()==(native_readdir::Cursor{offset:0,size:0,tell:0}),
{
    proof { reveal(sampled_admission); }
    let start=Ghost(old(io).context().events.len() as int);
    let status=native_directory_stat::read(io,target,fd);
    proof {assert(seq![Event::Status(fd,status)] + io.context().events.skip(start@) =~= seq![Event::Status(fd,status)]);}
    let info=status?;
    match target {
        Target::Gnu(_)=>pinned!("gnu"),
        Target::Musl(_)=>pinned!("musl"),
    }
}

}
