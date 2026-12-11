//! Returning Linux unlink effects used by standard-library cleanup.
use crate::native_commit::{Abi, musl_return};
use crate::native_directory::{self, Physical};
use crate::native_pipes::gnu_return;
pub(crate) use crate::{native_commit::Call, native_fcntl::Target};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_UNLINK"), "/", $name, ".rs"))
    };
}

verus! {

// A resolved binding contains the native parent identity and final name.
pub(crate) type Name = (nat,Seq<u8>);
pub(crate) type Entries = Map<Name,nat>;

pub(crate) struct UnlinkObservation {
    pub(crate) request:Call,
    pub(crate) raw:i64,
    pub(crate) selection:Option<Name>,
    pub(crate) before:Entries,
    pub(crate) after:Entries,
    pub(crate) stable:bool,
}

impl UnlinkObservation {
    pub(crate) open spec fn authoritative(self) -> bool {
        &&& self.stable
        &&& name_effect(self.before,self.after,self.selection,result(self.raw))
        &&& (result(self.raw) == Err(2i32) && self.selection is Some) ==>
            !self.after.contains_key(self.selection.unwrap())
    }
}

pub(crate) open spec fn unlink_call(abi:Abi, path:Seq<u8>) -> Call {
    match abi {
        Abi::Arm => at_call(abi,-100i32,path,0),
        Abi::X86 => Call::UnlinkPath(87,path),
    }
}

pub(crate) open spec fn at_call(abi:Abi, base:i32, path:Seq<u8>, flags:u32) -> Call {
    Call::Unlink(if abi is Arm { 35 } else { 263 },base,path,flags)
}

pub(crate) open spec fn operands(number:u32,path:Seq<u8>,at:Option<(i32,u32)>) -> Call {
    match at {
        Some((base,flags)) => Call::Unlink(number,base,path,flags),
        None => Call::UnlinkPath(number,path),
    }
}

pub(crate) open spec fn result(raw:i64) -> Result<(),i32> {
    if raw == 0 { Ok(()) } else { Err((-(raw as int)) as i32) }
}

pub(crate) open spec fn name_effect(
    before:Entries,after:Entries,selected:Option<Name>,report:Result<(),i32>,
) -> bool {
    match report {
        Ok(()) => selected matches Some(key) &&
            before.contains_key(key) && after == before.remove(key),
        Err(_) => after == before,
    }
}

pub(crate) struct NamespaceFrame<S> {
    pub entries: Entries,
    pub unlinks: Seq<UnlinkObservation>,
    pub stable: bool,
    pub scope: S,
    pub listing: crate::native_listing::ListingContext,
}

pub(crate) trait Kernel: Physical<Frame=NamespaceFrame<Self::Scope>> {
    type Scope;
    // The kernel resolves the live base and its final component.
    spec fn resolves(&self, call:Call) -> Option<Name>;

    fn unlink_syscall(&mut self, number:u32, path:&[u8], at:Option<(i32,u32)>) -> (raw:i64)
        requires !path@.contains(0u8),
        ensures -4095 <= raw <= 0,
            crate::native_commit::unchanged_history(old(self),final(self)),
            final(self).slots() == old(self).slots(),
            final(self).allocations() == old(self).allocations(),
            final(self).returning_context() == old(self).returning_context(),
            final(self).frame().scope == old(self).frame().scope,
            final(self).frame().listing == old(self).frame().listing,
            final(self).frame().stable == old(self).frame().stable,
            final(self).frame().unlinks == old(self).frame().unlinks.push(UnlinkObservation {
                request:operands(number,path@,at), raw,
                selection:old(self).resolves(operands(number,path@,at)),
                before:old(self).frame().entries, after:final(self).frame().entries, stable:old(self).frame().stable,
            }),
            old(self).frame().stable ==> final(self).frame().unlinks.last().authoritative();
}

pub(crate) open spec fn bindings<K:Kernel + ?Sized>(io:&K) -> Map<i32,nat> {
    native_directory::bindings(io.slots())
}

pub(crate) open spec fn raw_events<K:Kernel + ?Sized>(io:&K)->Seq<(Call,i64)> {
    io.frame().unlinks.map_values(|e:UnlinkObservation| (e.request,e.raw))
}

pub(crate) open spec fn observed<K:Kernel + ?Sized>(
    before:&K, after:&K, call:Call, report:Result<(),i32>,
) -> bool {
    let raw=match report { Ok(()) => 0i64, Err(errno) => (-(errno as int)) as i64 };
    &&& crate::native_commit::unchanged_history(before,after)
    &&& after.slots() == before.slots()
    &&& after.allocations() == before.allocations()
    &&& after.returning_context() == before.returning_context()
    &&& after.frame().scope == before.frame().scope
    &&& after.frame().listing == before.frame().listing
    &&& after.frame().stable == before.frame().stable
    &&& after.frame().unlinks == before.frame().unlinks.push(UnlinkObservation {
        request:call, raw, selection:before.resolves(call), before:before.frame().entries, after:after.frame().entries, stable:before.frame().stable,
    })
    &&& raw_events(after) == raw_events(before).push((call,raw))
    &&& result(raw)==report
    &&& before.frame().stable ==> after.frame().unlinks.last().authoritative()
}

fn cvt(value:i32, errno:i32) -> (r: Result<(),i32>)
    ensures r == if value == -1 { Err(errno) } else { Ok(()) },
{
    pinned!("std-cvt")
}

fn decode(target:Target, raw:i64) -> (r:Result<(),i32>)
    requires -4095 <= raw <= 0,
    ensures r == result(raw),
{
    let (value,errno) = match target { Target::Gnu(_) => gnu_return(raw), Target::Musl(_) => musl_return(raw) };
    cvt(value,errno)
}

pub(crate) fn unlink<K:Kernel>(io:&mut K, target:Target, path:&[u8]) -> (r:Result<(),i32>)
    requires !path@.contains(0u8),
    ensures observed(old(io),final(io),unlink_call(target.abi(),path@),r),
{
    let ghost old_events = raw_events(io);
    let raw = match target {
        Target::Gnu(Abi::Arm) => pinned!("gnu-unlink-arm"),
        Target::Gnu(Abi::X86) => pinned!("gnu-unlink-x86"),
        Target::Musl(Abi::Arm) => pinned!("musl-unlink-arm"),
        Target::Musl(Abi::X86) => pinned!("musl-unlink-x86"),
    };
    assert(raw_events(io) =~= old_events.push((io.frame().unlinks.last().request,raw)));
    decode(target,raw)
}

pub(crate) fn unlinkat<K:Kernel>(io:&mut K, target:Target, base:i32, path:&[u8], flags:u32)
    -> (r:Result<(),i32>)
    requires !path@.contains(0u8),
    ensures observed(old(io),final(io),at_call(target.abi(),base,path@,flags),r),
{
    let number = match target.architecture() { Abi::Arm => pinned!("arm-unlinkat"), Abi::X86 => pinned!("x86-unlinkat") };
    let ghost old_events = raw_events(io);
    let raw = match target {
        Target::Gnu(_) => pinned!("gnu-unlinkat"),
        Target::Musl(_) => pinned!("musl-unlinkat"),
    };
    assert(raw_events(io) =~= old_events.push((io.frame().unlinks.last().request,raw)));
    decode(target,raw)
}

pub(crate) enum PathError { InvalidInput, Native(i32) }

pub(crate) open spec fn removal<K:Kernel>(
    before:&K,after:&K,abi:Abi,path:Seq<u8>,r:Result<(),PathError>,
) -> bool {
    match r {
        Err(PathError::InvalidInput) => path.contains(0u8) &&
            after.frame().unlinks == before.frame().unlinks && after.frame().entries == before.frame().entries &&
            after.slots() == before.slots() && after.allocations() == before.allocations(),
        Ok(()) => !path.contains(0u8) && observed(before,after,unlink_call(abi,path),Ok(())),
        Err(PathError::Native(errno)) => !path.contains(0u8) &&
            observed(before,after,unlink_call(abi,path),Err(errno)),
    }
}

fn native_path<K:Kernel>(io:&mut K, target:Target, path:&[u8]) -> (r:Result<(),PathError>)
    ensures removal(old(io),final(io),target.abi(),path@,r),
{
    // Both pinned C path routes copy the byte slice and add a terminal NUL.
    if path.contains(&0u8) { return Err(PathError::InvalidInput); }
    match unlink(io,target,path) {
        Ok(()) => Ok(()),
        Err(errno) => Err(PathError::Native(errno)),
    }
}

pub(crate) fn remove_file<K:Kernel>(io:&mut K, target:Target, path:&[u8]) -> (r:Result<(),PathError>)
    ensures removal(old(io),final(io),target.abi(),path@,r),
{
    pinned!("std-remove-file")
}

}
