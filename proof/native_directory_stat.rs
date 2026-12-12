//! The scoped metadata read used by libc's directory admission.

use crate::{
    native_commit::{Abi, musl_return},
    native_fcntl::{self, Target},
    native_metadata::{self, Stat},
    native_path_status::{self, History},
    native_pipes::gnu_return,
    public_files::{Utf8, descriptor_path},
    staged::names_slot,
};
use vstd::prelude::*;

macro_rules! pinned {
    ($part:literal) => {
        include!(concat!(env!("NATIVE_FDOPENDIR"), "/stat-", $part, ".rs"))
    };
}

verus! {

pub(super) const EBADF:i32 = 9;
pub(super) const EINVAL:i32 = 22;
pub(super) const AT_FDCWD:i32 = -100;
pub(super) const AT_EMPTY_PATH:u32 = 4096;

#[derive(Clone,Copy)]
pub(super) struct BlockStat { pub stat:Stat, pub block_size:i64 }

pub(super) struct Raw { pub word:i64, pub fields:Option<BlockStat> }

pub(super) enum Call {
    Direct(u32,i32,Raw),
    Probe(u32,i32,i32,i64),
    At(u32,i32,Seq<u8>,u32,Raw),
    Path(u32,Seq<u8>,Raw),
}

pub(super) trait Observed:Sized + crate::native_commit::Observations {
    type Context;
    spec fn context(&self)->Self::Context;
    spec fn metadata(&self)->Seq<Call>;
}

// Only the musl fallback uses procfs. Under its stable-binding contract
// a successful status of the canonical descriptor path samples that slot.
pub(super) open spec fn procfs<K:Observed>(io:&K,path:Seq<u8>,raw:Raw) -> bool {
    forall|fd:i32| 0 <= fd && #[trigger] names_slot(path,fd as u32) ==>
        (report(raw) matches Ok(info) ==> native_metadata::matches(io,fd,info.stat))
}

// Both families of metadata reads use one actor. Only the operation's
// own log advances. The other keeps all prior calls, even on error.
pub(super) open spec fn frame<K:History + Observed>(before:&K,after:&K)->bool {
    &&& native_path_status::unchanged(before,after)
    &&& before.status_history()==after.status_history()
    &&& before.context()==after.context()
}

pub(super) trait Kernel:Observed+History+Utf8 {
    // A successful reply exposes one initialized kernel status record.
    fn fstat(&mut self,number:u32,fd:i32)->(raw:Raw)
        ensures valid(raw), frame(old(self),final(self)),
            report(raw) matches Ok(info) ==> native_metadata::matches(old(self),fd,info.stat),
            final(self).metadata()==old(self).metadata().push(Call::Direct(number,fd,raw));
    fn probe(&mut self,number:u32,fd:i32,cmd:i32)->(raw:i64)
        requires cmd==1,
        ensures -4095<=raw<=1, frame(old(self),final(self)),
            final(self).metadata()==old(self).metadata().push(Call::Probe(number,fd,cmd,raw));
    fn statat(&mut self,number:u32,fd:i32,path:&[u8],flags:u32)->(raw:Raw)
        ensures valid(raw), frame(old(self),final(self)),
            report(raw) matches Ok(info) ==> (path@.len()==0 && flags==AT_EMPTY_PATH) ==>
                native_metadata::matches(old(self),fd,info.stat),
            fd==AT_FDCWD && flags==0 ==> procfs(old(self),path@,raw),
            final(self).metadata()==old(self).metadata().push(Call::At(number,fd,path@,flags,raw));
    fn stat(&mut self,number:u32,path:&[u8])->(raw:Raw)
        ensures valid(raw), frame(old(self),final(self)),
            procfs(old(self),path@,raw),
            final(self).metadata()==old(self).metadata().push(Call::Path(number,path@,raw));
}

pub(super) open spec fn valid(raw:Raw)->bool {
    -4095<=raw.word<=0 && (raw.fields is Some)==(raw.word==0)
}

pub(super) open spec fn report(raw:Raw)->Result<BlockStat,i32> {
    if raw.word<0 {Err((-raw.word) as i32)} else {Ok(raw.fields->Some_0)}
}

pub(super) open spec fn direct(abi:Abi)->u32 {if abi is Arm {80} else {5}}
pub(super) open spec fn at(abi:Abi)->u32 {if abi is Arm {79} else {262}}

pub(super) open spec fn tested(abi:Abi,fd:i32,word:i64)->Call {
    let call=native_fcntl::call(abi,fd,1,0);
    Call::Probe(call.opcode,fd,1,word)
}

pub(super) closed spec fn observed(target:Target,fd:i32,calls:Seq<Call>,r:Result<BlockStat,i32>)->bool {
    &&& calls.len()>0
    &&& match calls[0] {
        Call::Direct(number,slot,raw) if number==direct(target.abi()) && slot==fd => {
            if target is Gnu || raw.word!=-(EBADF as int) {calls.len()==1 && r==report(raw)}
            else {
                &&& calls.len()>1
                &&& match calls[1] {
                    Call::Probe(_,_,_,flag) if calls[1]==tested(target.abi(),fd,flag) => {
                        if flag<0 {calls.len()==2 && r==report(raw)}
                        else {
                            &&& calls.len()>2
                            &&& match calls[2] {
                                Call::At(number,slot,path,flags,next) if number==at(target.abi()) &&
                                    slot==fd && flags==AT_EMPTY_PATH && path.len()==0 => {
                                    if next.word!=-(EINVAL as int) {calls.len()==3 && r==report(next)}
                                    else {
                                        &&& calls.len()==4
                                        &&& match calls[3] {
                                            Call::At(number,base,name,0,last) if target.abi() is Arm =>
                                                number==79 && base==AT_FDCWD && names_slot(name,fd as u32) && r==report(last),
                                            Call::Path(number,name,last) if target.abi() is X86 =>
                                                number==4 && names_slot(name,fd as u32) && r==report(last),
                                            _=>false,
                                        }
                                    }
                                },
                                _=>false,
                            }
                        }
                    },
                    _=>false,
                }
            }
        },
        _=>false,
    }
}

fn done(target:Target,raw:Raw)->(r:Result<BlockStat,i32>)
    requires valid(raw),
    ensures r==report(raw),
{
    let (status,error)=match target {
        Target::Gnu(_)=>gnu_return(raw.word), Target::Musl(_)=>musl_return(raw.word),
    };
    if status<0 {Err(error)} else {Ok(raw.fields.unwrap())}
}

pub(super) fn read<K:Kernel>(io:&mut K,target:Target,fd:i32)->(r:Result<BlockStat,i32>)
    requires fd>=0,
    ensures frame(old(io),final(io)), old(io).metadata().is_prefix_of(final(io).metadata()),
        r matches Ok(info) ==> native_metadata::matches(old(io),fd,info.stat),
        observed(target,fd,final(io).metadata().skip(old(io).metadata().len() as int),r),
{
    let abi=target.architecture();
    let fstat=match abi {Abi::Arm=>pinned!("aarch64-fstat"),Abi::X86=>pinned!("x86_64-fstat")};
    let fstatat=match abi {Abi::Arm=>pinned!("aarch64-fstatat"),Abi::X86=>pinned!("x86_64-fstatat")};
    let start=Ghost(old(io).metadata().len() as int);
    let first=io.fstat(fstat,fd);
    proof {assert(io.metadata().skip(start@) =~= seq![Call::Direct(fstat,fd,first)]);}
    match target {
        Target::Gnu(_)=>done(target,first),
        Target::Musl(_)=>pinned!("musl"),
    }
}

}
