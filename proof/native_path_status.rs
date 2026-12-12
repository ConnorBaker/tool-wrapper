//! Native no-follow status used by Rust pathname and directory-entry queries.
use crate::{
    native_commit::Abi,
    native_directory::{Physical, has_slot},
    native_directory_stat::{AT_EMPTY_PATH, Observed},
    native_fcntl::{self, Target},
    native_metadata::{self, Stat},
    unix_path::prefix,
};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_PATH_STATUS"), "/", $name, ".rs"))
    };
}

verus! {

pub(super) const AT_FDCWD:i32 = -100;
pub(super) const NO_FOLLOW:u32 = 256;

pub(super) struct Raw<S> {
    pub word: i64,
    pub fields: Option<S>,
}

pub(super) enum Call {
    At(u32,i32,Option<Seq<u8>>,u32),
    Lstat(u32,Seq<u8>),
}

#[derive(Clone, Copy)]
pub(super) enum Cache {Unknown,Present,Unavailable}

pub(super) struct Statx {
    pub major:u32,
    pub minor:u32,
    pub ino:u64,
    pub links:u32,
    pub uid:u32,
    pub mode:u16,
    pub size:u64,
    pub modified:(i64,u32),
    pub changed:(i64,u32),
}

pub(super) struct StatxCall {
    pub opcode:u32,
    pub base:i32,
    pub path:Option<Seq<u8>>,
    pub flags:u32,
    pub mask:u32,
}

pub(super) enum Observation {
    Legacy(Call,Raw<Stat>),
    Extended(StatxCall,Raw<Statx>),
    CacheLoad(Cache),
    CacheStore(Cache),
}


pub(super) trait History:Physical + Sized {
    spec fn status_history(&self)->Seq<Observation>;
    spec fn linked(&self)->bool;
}

pub(super) trait Kernel:History + Observed {

    // Pinned GNU dirfd loads the fd field of the same live DIR object.
    fn dirfd_field(&self,handle:usize)->(r:i32)
        requires self.allocations().contains_key(handle),
        ensures r==self.allocations()[handle];

    fn statx_is_linked(&self)->(r:bool)
        ensures r==self.linked();

    // The cache is shared by std. The atomics provide the values observed
    // by this invocation, allowing concurrent observations of prior stores.
    fn cache_load(&mut self)->(r:Cache)
        ensures frame(old(self),final(self)),
            final(self).status_history()==old(self).status_history().push(Observation::CacheLoad(r));

    fn cache_store(&mut self,value:Cache)
        ensures frame(old(self),final(self)),
            final(self).status_history()==old(self).status_history().push(Observation::CacheStore(value));

    fn statx_word(&mut self,opcode:u32,base:i32,path:Option<&[u8]>,flags:u32,mask:u32)->(r:Raw<Statx>)
        requires safe_path(path),
        ensures frame(old(self),final(self)), initialized(r),
            path is None ==> r.word<0,
            extended_reply(r) matches Ok(info) ==> (bytes(path)==Some(Seq::empty()) && flags==AT_EMPTY_PATH)
                ==> native_metadata::matches(old(self),base,info),
            final(self).status_history()==old(self).status_history().push(
                Observation::Extended(StatxCall{opcode,base,path:bytes(path),flags,mask},r));


    fn statat_word(&mut self,opcode:u32,base:i32,path:Option<&[u8]>,flags:u32)->(r:Raw<Stat>)
        requires safe_path(path),
        ensures frame(old(self),final(self)), initialized(r),
            path is None ==> r.word<0,
            raw_result(r) matches Ok(info) ==> (bytes(path)==Some(Seq::empty()) && flags==AT_EMPTY_PATH)
                ==> native_metadata::matches(old(self),base,info),
            final(self).status_history()==old(self).status_history().push(
                Observation::Legacy(Call::At(opcode,base,bytes(path),flags),r));

    fn lstat_word(&mut self,opcode:u32,path:&[u8])->(r:Raw<Stat>)
        requires !path@.contains(0u8),
        ensures frame(old(self),final(self)), initialized(r),
            final(self).status_history()==old(self).status_history().push(
                Observation::Legacy(Call::Lstat(opcode,path@),r));
}

pub(super) open spec fn preserved<K:Physical>(before:&K,after:&K)->bool {
    &&& crate::native_commit::unchanged_history(before,after)
    &&& after.frame()==before.frame()
    &&& after.slots()==before.slots()
    &&& after.allocations()==before.allocations()
    &&& after.returning_context()==before.returning_context()
}

pub(super) open spec fn unchanged<K:History>(before:&K,after:&K)->bool {
    preserved(before,after) && before.linked()==after.linked()
}

pub(super) open spec fn frame<K:History + Observed>(before:&K,after:&K)->bool {
    unchanged(before,after) && before.metadata()==after.metadata()
}

pub(super) open spec fn initialized<S>(raw:Raw<S>)->bool {
    &&& -4095<=raw.word<=0
    &&& (raw.fields is Some)==(raw.word==0)
}

pub(super) open spec fn safe_path(path:Option<&[u8]>)->bool {
    path matches Some(p) ==> !p@.contains(0u8)
}

pub(super) open spec fn bytes(path:Option<&[u8]>)->Option<Seq<u8>> {
    match path {Some(p)=>Some(p@),None=>None}
}

pub(super) open spec fn raw_result<S>(r:Raw<S>)->Result<S,i32> {
    if r.word==0 {Ok(r.fields->Some_0)} else {Err((-r.word) as i32)}
}

pub(super) open spec fn at_call(abi:Abi,base:i32,path:Option<Seq<u8>>,flags:u32)->Call {
    Call::At(if abi is Arm {79} else {262},base,path,flags)
}

pub(super) open spec fn legacy_path(target:Target,path:Seq<u8>)->Call {
    match target {
        Target::Musl(Abi::X86)=>Call::Lstat(6,path),
        _=>at_call(target.abi(),AT_FDCWD,Some(path),NO_FOLLOW),
    }
}

fn decode<S>(target:Target,raw:Raw<S>)->(r:Result<S,i32>)
    requires initialized(raw),
    ensures r==raw_result(raw),
{
    let (value,error)=native_fcntl::finish(target,raw.word);
    if value<0 {Err(error.unwrap())} else {Ok(raw.fields.unwrap())}
}

fn legacy_at<K:Kernel>(io:&mut K,target:Target,base:i32,path:Option<&[u8]>,flags:u32)
    ->(r:Result<Stat,i32>)
    requires safe_path(path),
    ensures frame(old(io),final(io)),
        r matches Ok(info) ==> (bytes(path)==Some(Seq::empty()) && flags==AT_EMPTY_PATH)
            ==> native_metadata::matches(old(io),base,info),
        final(io).status_history().last() matches Observation::Legacy(call,raw) &&
            final(io).status_history()==old(io).status_history().push(Observation::Legacy(call,raw)) &&
            call==at_call(target.abi(),base,bytes(path),flags) && r==raw_result(raw),
{
    let opcode=match target.architecture() {
        Abi::Arm=>pinned!("aarch64-fstatat"),
        Abi::X86=>pinned!("x86_64-fstatat"),
    };
    let raw=io.statat_word(opcode,base,path,flags);
    decode(target,raw)
}

fn legacy_named<K:Kernel>(io:&mut K,target:Target,path:&[u8])->(r:Result<Stat,i32>)
    requires !path@.contains(0u8),
    ensures frame(old(io),final(io)),
        final(io).status_history().last() matches Observation::Legacy(call,raw) &&
            final(io).status_history()==old(io).status_history().push(Observation::Legacy(call,raw)) &&
            call==legacy_path(target,path@) && r==raw_result(raw),
{
    match target {
        Target::Gnu(_)=>pinned!("gnu-legacy"),
        Target::Musl(Abi::Arm)=>pinned!("musl-legacy-arm"),
        Target::Musl(Abi::X86)=>pinned!("musl-legacy-x86"),
    }
}


pub(super) const BASIC_AND_BIRTH:u32=0xfff;
pub(super) const EFAULT:i32=14;
pub(super) const ENOSYS:i32=38;

pub(super) open spec fn statx_call(abi:Abi,base:i32,path:Option<Seq<u8>>,flags:u32)->StatxCall {
    StatxCall{opcode:if abi is Arm {291} else {332},base,path,flags,mask:BASIC_AND_BIRTH}
}

pub(super) open spec fn dev(major:u32,minor:u32)->u64 {
    0u64 | (((major as u64) & 0x00000fff) << 8) | (((major as u64) & 0xfffff000) << 32) |
        (((minor as u64) & 0x000000ff) << 0) | (((minor as u64) & 0xffffff00) << 12)
}

fn make_device(major:u32,minor:u32)->(r:u64)
    ensures r==dev(major,minor),
{
    pinned!("makedev")
}

pub(super) open spec fn statx_fields(raw:Statx)->Stat {
    Stat{dev:dev(raw.major,raw.minor), ino:raw.ino, uid:raw.uid, mode:raw.mode as u32,
        links:raw.links as u64, size:raw.size,
        modified:(raw.modified.0,raw.modified.1 as u64), changed:(raw.changed.0,raw.changed.1 as u64)}
}

fn to_status(raw:Statx)->(r:Stat)
    ensures r==statx_fields(raw),
{
    let dev=make_device(raw.major,raw.minor);
    pinned!("statx-fields")
}

pub(super) open spec fn emulated(raw:Stat)->Stat {
    Stat{links:(raw.links as u32) as u64, mode:(raw.mode as u16) as u32,
        modified:(raw.modified.0,(raw.modified.1 as u32) as u64),
        changed:(raw.changed.0,(raw.changed.1 as u32) as u64), ..raw}
}

fn device_parts(encoded:u64)->(parts:(u32,u32))
    ensures parts.0 == (((encoded & 0x00000000000fff00) >> 8) as u32
            | ((encoded & 0xfffff00000000000) >> 32) as u32),
        parts.1 == (((encoded & 0xff) >> 0) as u32
            | ((encoded & 0x00000ffffff00000) >> 12) as u32),
{
    pinned!("device-parts")
}

fn emulate(raw:Stat)->(r:Stat)
    ensures r==emulated(raw), raw.links<=u32::MAX ==> native_metadata::marker_stat(r)==native_metadata::marker_stat(raw),
{
    // The GNU emulation narrows nlink to the kernel kstat width and
    // keeps all file type bits in the narrowed mode.
    let ghost mode=raw.mode;
    assert((mode & 0o170000u32)==(((mode as u16) as u32) & 0o170000u32)) by(bit_vector);
    let encoded=raw.dev;
    let (major,minor)=device_parts(encoded);
    let device=make_device(major,minor);
    proof {
        assert((0u64 | (((major as u64) & 0x00000fff) << 8) | (((major as u64) & 0xfffff000) << 32) |
                (((minor as u64) & 0x000000ff) << 0) | (((minor as u64) & 0xffffff00) << 12)) == encoded)
            by(bit_vector)
            requires major == (((encoded & 0x00000000000fff00) >> 8) as u32
                     | ((encoded & 0xfffff00000000000) >> 32) as u32),
                minor == (((encoded & 0xff) >> 0) as u32
                     | ((encoded & 0x00000ffffff00000) >> 12) as u32);
        assert(device==encoded);
    }
    pinned!("emulated-fields")
}

pub(super) open spec fn extended_reply(raw:Raw<Statx>)->Result<Stat,i32> {
    match raw_result(raw) {Ok(s)=>Ok(statx_fields(s)),Err(e)=>Err(e)}
}

pub(super) open spec fn legacy_reply(visit:Seq<Observation>,call:Call,answer:Result<Stat,i32>)->bool {
    &&& visit.len()==1
    &&& visit[0] matches Observation::Legacy(actual,raw) && actual==call && answer==raw_result(raw)
}

pub(super) closed spec fn extended_call(
    visit:Seq<Observation>,abi:Abi,linked:bool,base:i32,path:Option<Seq<u8>>,flags:u32,answer:Result<Stat,i32>,
)->bool {
    &&& visit.len()>0
    &&& visit[0] matches Observation::Extended(call,raw)
    &&& call==statx_call(abi,base,path,flags)
    &&& if linked && raw.word==-(ENOSYS as int) {
        visit.len()==2 && (visit[1] matches Observation::Legacy(next,word) &&
            next==at_call(abi,base,path,flags) &&
            answer==match raw_result(word) {Ok(s)=>Ok(emulated(s)),Err(e)=>Err(e)})
    } else {
        visit.len()==1 && answer==extended_reply(raw)
    }
}

fn native_statx<K:Kernel>(io:&mut K,target:Target,base:i32,path:Option<&[u8]>,flags:u32)
    ->(r:(Result<Stat,i32>,Ghost<Seq<Observation>>))
    requires target is Gnu, safe_path(path), valid_flags(flags),
    ensures frame(old(io),final(io)), final(io).status_history()==old(io).status_history()+r.1@,
        r.0 matches Ok(info) ==> (bytes(path)==Some(Seq::empty()) && flags==AT_EMPTY_PATH)
            ==> native_metadata::matches(old(io),base,info),
        extended_call(r.1@,target.abi(),old(io).linked(),base,bytes(path),flags,r.0),
{
    let ghost start=io.status_history();
    let opcode=match target.architecture() {
        Abi::Arm=>pinned!("aarch64-statx"), Abi::X86=>pinned!("x86_64-statx"),
    };
    let linked=io.statx_is_linked();
    let raw=io.statx_word(opcode,base,path,flags,BASIC_AND_BIRTH);
    let ghost visit=seq![Observation::Extended(statx_call(target.abi(),base,bytes(path),flags),raw)];
    let word=raw.word;
    assert(io.status_history() =~= start+visit);
    let result=pinned!("gnu-statx-result");
    let ghost recorded=io.status_history().skip(start.len() as int);
    proof {
        assert(io.status_history() =~= start+recorded);
        if linked && word==-(ENOSYS as i64) {
            assert(recorded =~= visit.push(io.status_history().last()));
        } else {
            assert(recorded =~= visit);
        }
    }
    (result,Ghost(recorded))
}

pub(super) closed spec fn decision(
    after:Seq<Observation>,abi:Abi,linked:bool,first:Cache,answer:Result<Stat,i32>,r:Option<Result<Stat,i32>>,
)->bool {
    if answer is Ok {
        r==Some(answer) && after==if first is Unknown {seq![Observation::CacheStore(Cache::Present)]} else {Seq::empty()}
    } else {
        after.len()>0 && (after[0] matches Observation::CacheLoad(second) &&
        if second is Present {after.len()==1 && r==Some(answer)}
        else {
            exists|probe:Seq<Observation>,checked:Result<Stat,i32>|
                #[trigger] extended_call(probe,abi,linked,0,None,0,checked) &&
                if checked==Err(EFAULT) {
                    r==Some(answer) &&
                    after==seq![Observation::CacheLoad(second)]+probe+seq![Observation::CacheStore(Cache::Present)]
                } else {
                    r is None &&
                    after==seq![Observation::CacheLoad(second)]+probe+seq![Observation::CacheStore(Cache::Unavailable)]
                }
        })
    }
}

pub(super) open spec fn valid_flags(flags:u32)->bool { flags==0 || flags==NO_FOLLOW || flags==AT_EMPTY_PATH }

pub(super) closed spec fn statx_schedule(
    visit:Seq<Observation>,abi:Abi,linked:bool,base:i32,path:Seq<u8>,flags:u32,r:Option<Result<Stat,i32>>,
)->bool {
    &&& visit.len()>0
    &&& visit[0] matches Observation::CacheLoad(first)
    &&& if first is Unavailable {visit.len()==1 && r is None} else {
        exists|query:Seq<Observation>,after:Seq<Observation>,answer:Result<Stat,i32>|
            #[trigger] extended_call(query,abi,linked,base,Some(path),flags,answer) &&
            visit==seq![Observation::CacheLoad(first)]+query+after &&
            #[trigger] decision(after,abi,linked,first,answer,r)
    }
}

proof fn scheduled(
    visit:Seq<Observation>,abi:Abi,linked:bool,base:i32,path:Seq<u8>,flags:u32,first:Cache,
    query:Seq<Observation>,after:Seq<Observation>,answer:Result<Stat,i32>,r:Option<Result<Stat,i32>>,
)
    requires first !is Unavailable, visit==seq![Observation::CacheLoad(first)]+query+after,
        extended_call(query,abi,linked,base,Some(path),flags,answer),
        decision(after,abi,linked,first,answer,r),
    ensures statx_schedule(visit,abi,linked,base,path,flags,r),
{
    assert(visit[0]==Observation::CacheLoad(first));
    assert(exists|calls:Seq<Observation>,suffix:Seq<Observation>,what:Result<Stat,i32>|
        #[trigger] extended_call(calls,abi,linked,base,Some(path),flags,what) &&
        visit==seq![Observation::CacheLoad(first)]+calls+suffix &&
        #[trigger] decision(suffix,abi,linked,first,what,r));
}

proof fn conclude(
    initial:Seq<Observation>,now:Seq<Observation>,abi:Abi,linked:bool,base:i32,path:Seq<u8>,flags:u32,
    first:Cache,query:Seq<Observation>,after:Seq<Observation>,answer:Result<Stat,i32>,r:Option<Result<Stat,i32>>,
)
    requires now==initial+seq![Observation::CacheLoad(first)]+query+after,
        first !is Unavailable,extended_call(query,abi,linked,base,Some(path),flags,answer),
        decision(after,abi,linked,first,answer,r),
    ensures initial.is_prefix_of(now),
        statx_schedule(now.skip(initial.len() as int),abi,linked,base,path,flags,r),
{
    let suffix=seq![Observation::CacheLoad(first)]+query+after;
    assert(now.skip(initial.len() as int) =~= suffix);
    scheduled(suffix,abi,linked,base,path,flags,first,query,after,answer,r);
}


pub(super) fn try_statx<K:Kernel>(io:&mut K,target:Target,base:i32,path:&[u8],flags:u32)->(r:Option<Result<Stat,i32>>)
    requires target is Gnu, !path@.contains(0u8), valid_flags(flags),
    ensures frame(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        r matches Some(Ok(info)) ==> (path@.len()==0 && flags==AT_EMPTY_PATH)
            ==> native_metadata::matches(old(io),base,info),
        statx_schedule(final(io).status_history().skip(old(io).status_history().len() as int),target.abi(),old(io).linked(),base,path@,flags,r),
{
    let ghost initial=io.status_history();
    let ghost linkage=io.linked();
    proof { if path@.len()==0 { assert(path@ =~= Seq::empty()); } }
    pinned!("rust-try-statx")
}


pub(super) open spec fn legacy_for(target:Target,base:Option<i32>,path:Seq<u8>)->Call {
    match base {Some(fd)=>at_call(target.abi(),fd,Some(path),NO_FOLLOW),None=>legacy_path(target,path)}
}

pub(super) closed spec fn at_observed(
    target:Target,linked:bool,base:Option<i32>,path:Seq<u8>,visit:Seq<Observation>,r:Result<Stat,i32>,
)->bool {
    let fallback=legacy_for(target,base,path);
    let dir=if base is Some {base->Some_0} else {AT_FDCWD};
    if target is Musl {legacy_reply(visit,fallback,r)}
    else {
        statx_schedule(visit,target.abi(),linked,dir,path,NO_FOLLOW,Some(r)) ||
        (visit.len()>0 && statx_schedule(visit.drop_last(),target.abi(),linked,dir,path,NO_FOLLOW,None) &&
            legacy_reply(visit.skip((visit.len()-1) as int),fallback,r))
    }
}

pub(super) open spec fn observed(
    target:Target,linked:bool,path:Seq<u8>,visit:Seq<Observation>,r:Result<Stat,i32>,
)->bool {
    at_observed(target,linked,None,path,visit,r)
}

pub(super) open spec fn successful_named(target:Target,path:Seq<u8>,event:Observation,info:Stat)->bool {
    match event {
        Observation::Extended(call,raw)=>target is Gnu &&
            call==statx_call(target.abi(),AT_FDCWD,Some(path),NO_FOLLOW) && extended_reply(raw)==Ok(info),
        Observation::Legacy(call,raw)=>call==legacy_path(target,path) &&
            (raw_result(raw) matches Ok(fields) &&
                (info==fields || (target is Gnu && info==emulated(fields)))),
        _=>false,
    }
}

pub(super) proof fn named_source(
    target:Target,linked:bool,path:Seq<u8>,visit:Seq<Observation>,info:Stat,
) -> (index:int)
    requires observed(target,linked,path,visit,Ok(info)),
    ensures 0<=index<visit.len(), successful_named(target,path,visit[index],info),
{
    if target is Gnu && statx_schedule(visit,target.abi(),linked,AT_FDCWD,path,NO_FOLLOW,Some(Ok(info))) {
        assert(visit[0] matches Observation::CacheLoad(first) && first !is Unavailable);
        let first=visit[0]->CacheLoad_0;
        let (query,tail,reply)=choose|query:Seq<Observation>,tail:Seq<Observation>,reply:Result<Stat,i32>|
            #[trigger] extended_call(query,target.abi(),linked,AT_FDCWD,Some(path),NO_FOLLOW,reply) &&
            visit==seq![Observation::CacheLoad(first)]+query+tail &&
            #[trigger] decision(tail,target.abi(),linked,first,reply,Some(Ok(info)));
        assert(reply==Ok(info));
        let index=query.len() as int;
        assert(visit[index]==query.last());
        index
    } else {
        let index=visit.len() as int-1;
        assert(visit.skip(index) =~= seq![visit[index]]);
        index
    }
}

fn status<K:Kernel>(io:&mut K,target:Target,base:Option<i32>,path:&[u8])->(r:Result<Stat,i32>)
    requires !path@.contains(0u8), base is Some ==> target is Gnu,
    ensures frame(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        at_observed(target,old(io).linked(),base,path@,final(io).status_history().skip(old(io).status_history().len() as int),r),
{
    let ghost initial=io.status_history();
    if matches!(target,Target::Gnu(_)) {
        let dir=base.unwrap_or(AT_FDCWD);
        let ext=try_statx(io,target,dir,path,NO_FOLLOW);
        if let Some(report)=ext { return report; }
    }
    let ghost before=io.status_history();
    let result=match base {
        Some(fd)=>legacy_at(io,target,fd,Some(path),NO_FOLLOW),
        None=>legacy_named(io,target,path),
    };
    proof {
        let trace=io.status_history().skip(initial.len() as int);
        let last=io.status_history().last();
        assert(io.status_history() =~= before.push(last));
        assert(trace.drop_last() =~= before.skip(initial.len() as int));
        assert(trace.skip((trace.len()-1) as int) =~= seq![last]);
    }
    result
}

pub(super) fn lstat<K:Kernel>(io:&mut K,target:Target,path:&[u8])->(r:Result<Stat,i32>)
    requires !path@.contains(0u8),
    ensures frame(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        observed(target,old(io).linked(),path@,final(io).status_history().skip(old(io).status_history().len() as int),r),
{
    status(io,target,None,path)
}

pub(super) fn joined(root:&[u8],name:&[u8])->(path:Vec<u8>)
    requires !root@.contains(0u8), crate::native_reservation::component(name@), !name@.contains(0u8),
    ensures path@==prefix(root@)+name@, !path@.contains(0u8),
{
    let path=pinned!("joined-entry-path");
    proof {
        let base=prefix(root@);
        if path@.contains(0u8) {
            let i=choose|i:int| 0<=i<path@.len() && path@[i]==0u8;
            if i>=base.len() {
                assert(name@.contains(0u8));
            } else if i>=root@.len() {
                assert(base[i]==b'/');
            } else {
                assert(root@.contains(0u8));
            }
        }
    }
    path
}

pub(super) open spec fn entry_observed(
    target:Target,linked:bool,slot:i32,root:Seq<u8>,name:Seq<u8>,visit:Seq<Observation>,r:Result<Stat,i32>,
)->bool {
    match target {
        Target::Gnu(_)=>at_observed(target,linked,Some(slot),name,visit,r),
        Target::Musl(_)=>observed(target,linked,prefix(root)+name,visit,r),
    }
}

pub(super) fn entry<K:Kernel>(io:&mut K,target:Target,handle:usize,root:&[u8],name:&[u8])->(r:Result<Stat,i32>)
    requires !root@.contains(0u8), crate::native_reservation::component(name@), !name@.contains(0u8),
        old(io).allocations().contains_key(handle), has_slot(old(io).slots(),old(io).allocations()[handle]),
    ensures frame(old(io),final(io)), old(io).status_history().is_prefix_of(final(io).status_history()),
        entry_observed(target,old(io).linked(),old(io).allocations()[handle],root@,name@,
            final(io).status_history().skip(old(io).status_history().len() as int),r),
{
    match target {
        Target::Gnu(_)=>pinned!("gnu-entry"),
        Target::Musl(_)=>pinned!("musl-entry"),
    }
}

}
