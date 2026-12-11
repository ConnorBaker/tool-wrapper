//! Returning GNU and musl fdopendir on an already owned Linux descriptor.

use crate::{
    inheritance::{DescriptorTable, set_bit},
    native_commit::musl_return,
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

#[derive(Clone,Copy)]
pub(super) struct BlockStat { pub mode:u32, pub block_size:i64 }

pub(super) open spec fn directory(info:BlockStat)->bool {info.mode & 0o170000 == 0o040000}

fn directory_mode(info:BlockStat)->(yes:bool)
    ensures yes==directory(info),
{ info.mode & 0o170000 == 0o040000 }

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

pub(super) trait State: Sized {
    type Stream: ScanState;
    spec fn events(&self)->Seq<Event>;
    spec fn descriptors(&self)->DescriptorTable;
}

pub(super) trait Directory:State {
    fn status(&mut self,fd:i32)->(r:Result<BlockStat,i32>)
        requires fd>=0, old(self).descriptors().contains_key(fd as u32),
        ensures final(self).events()==old(self).events().push(Event::Status(fd,r)),
            final(self).descriptors()==old(self).descriptors();

    // Linux F_GETFL ignores the unused variadic word. The C call has
    // no third argument and its hardware register value is unspecified.
    fn flags(&mut self,number:u32,fd:i32,command:i32)->(raw:i64)
        requires fd>=0, command==F_GETFL, old(self).descriptors().contains_key(fd as u32),
        ensures final(self).events()==old(self).events().push(Event::Flags(number,fd,command,raw)),
            -4095<=raw<=i32::MAX, final(self).descriptors()==old(self).descriptors();

    fn install(&mut self,call:native_fcntl::Request)->(raw:i64)
        requires call.fd>=0, call.command==2, call.argument==1, old(self).descriptors().contains_key(call.fd as u32),
        ensures final(self).events()==old(self).events().push(Event::Install(call,raw)), -4095<=raw<=0,
            final(self).descriptors()==installed(old(self).descriptors(),call.fd,raw),
            final(self).descriptors().contains_key(call.fd as u32);

    fn allocate(&mut self,fd:i32,target:Target,count:usize)->(r:Result<Self::Stream,i32>)
        requires fd>=0, 0<count, old(self).descriptors().contains_key(fd as u32),
        ensures final(self).descriptors()==old(self).descriptors(),
            final(self).events()==old(self).events().push(Event::Allocate(fd,count,unit(r))),
            r matches Ok(stream) ==> native_readdir::valid(stream) && stream.descriptor()==fd &&
                stream.libc()==target && stream.allocation()==count &&
                stream.cursor()==(native_readdir::Cursor{offset:0,size:0,tell:0});
}

pub(super) open spec fn installed(table:DescriptorTable,fd:i32,raw:i64)->DescriptorTable {
    set_bit(table,fd as u32,true,if raw==0 {Ok(())} else {Err(())})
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
pub(super) closed spec fn adopted<S:ScanState>(target:Target,fd:i32,trace:Seq<Event>,
    before:DescriptorTable,after:DescriptorTable,r:Result<S,i32>)->bool {
    &&& trace.len()>0
    &&& match trace[0] {
        Event::Status(slot,Err(e)) if slot==fd => trace.len()==1 && r==Err(e) && after==before,
        Event::Status(slot,Ok(info)) if slot==fd => {
            if target is Gnu && !directory(info) {trace.len()==1 && r==Err(ENOTDIR) && after==before}
            else {
                &&& trace.len()>1
                &&& match trace[1] {
                    Event::Flags(_,_,_,raw) if trace[1]==get_flags(target,fd,raw) => {
                        match denied(target,info,raw) {
                            Some(e)=>trace.len()==2 && r==Err(e) && after==before,
                            None if target is Gnu => match trace[2] {
                                Event::Install(_,raw) if trace[2]==mark(target,fd,raw) => {
                                    &&& after==installed(before,fd,raw)
                                    &&& if raw<0 {trace.len()==3 && r==Err(errno(raw))}
                                        else {trace.len()==4 && trace[3]==Event::Allocate(fd,clamped(info),unit(r))}
                                },
                                _=>false,
                            },
                            None=> {
                                &&& trace[2]==Event::Allocate(fd,2048,unit(r))
                                &&& match r {
                                    Err(_)=>trace.len()==3 && after==before,
                                    Ok(_)=>trace.len()==4 && match trace[3] {
                                        Event::Install(_,raw)=>trace[3]==mark(target,fd,raw) && after==installed(before,fd,raw),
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
    &&& after.contains_key(fd as u32) && after[fd as u32].description==before[fd as u32].description
    &&& r matches Ok(stream) ==> native_readdir::valid(stream) && stream.descriptor()==fd && stream.libc()==target &&
        stream.cursor()==(native_readdir::Cursor{offset:0,size:0,tell:0})
}

fn getfl<K:Directory>(io:&mut K,target:Target,fd:i32)->(out:(i32,i32,Ghost<i64>))
    requires fd>=0, old(io).descriptors().contains_key(fd as u32),
    ensures final(io).descriptors()==old(io).descriptors(),
        final(io).events()==old(io).events().push(get_flags(target,fd,out.2@)),
        -4095<=out.2@<=i32::MAX, out.0==signed(out.2@), out.2@<0 ==> out.1==errno(out.2@),
{
    let call=native_fcntl::request(target,fd,F_GETFL,0);
    let word=io.flags(call.opcode,call.fd,call.command);
    let (value,error)=match target {Target::Gnu(_)=>gnu_return(word),Target::Musl(_)=>musl_return(word)};
    (value,error,Ghost(word))
}

fn cloexec<K:Directory>(io:&mut K,target:Target,fd:i32)->(out:(Result<(),i32>,Ghost<i64>))
    requires fd>=0, old(io).descriptors().contains_key(fd as u32),
    ensures final(io).descriptors()==installed(old(io).descriptors(),fd,out.1@),
        final(io).descriptors().contains_key(fd as u32),
        old(io).descriptors()[fd as u32].close_on_exec ==> final(io).descriptors()==old(io).descriptors(),
        final(io).events()==old(io).events().push(mark(target,fd,out.1@)),
        out.0==if out.1@<0 {Err(errno(out.1@))} else {Ok(())}, out.1@<=0,
{
    let request=native_fcntl::request(target,fd,2,1);
    let raw=io.install(request);
    proof {
        if old(io).descriptors()[fd as u32].close_on_exec {
            assert(io.descriptors() =~= old(io).descriptors());
        }
    }
    let (_,error)=native_fcntl::finish(target,raw);
    (match error {Some(error)=>Err(error),None=>Ok(())},Ghost(raw))
}

pub(super) fn fdopendir<K:Directory>(io:&mut K,target:Target,fd:i32)->(r:Result<K::Stream,i32>)
    requires fd>=0, old(io).descriptors().contains_key(fd as u32),
    ensures adopted(target,fd,final(io).events().skip(old(io).events().len() as int),
        old(io).descriptors(),final(io).descriptors(),r),
        final(io).descriptors().contains_key(fd as u32),
        final(io).descriptors()[fd as u32].description==old(io).descriptors()[fd as u32].description,
        old(io).descriptors()[fd as u32].close_on_exec ==> final(io).descriptors()==old(io).descriptors(),
        r matches Ok(stream) ==> native_readdir::valid(stream) && stream.descriptor()==fd && stream.libc()==target &&
            stream.cursor()==(native_readdir::Cursor{offset:0,size:0,tell:0}),
{
    let start=Ghost(old(io).events().len() as int);
    let status=io.status(fd);
    proof {assert(io.events().skip(start@) =~= seq![Event::Status(fd,status)]);}
    let info=status?;
    match target {
        Target::Gnu(_)=>pinned!("gnu"),
        Target::Musl(_)=>pinned!("musl"),
    }
}

}
