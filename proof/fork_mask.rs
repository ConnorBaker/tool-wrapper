//! Derive the returning parent mask from the pinned libc fork scopes.

use crate::native_commit::Abi;
use crate::native_fcntl::Target;
use crate::raw_signals::{MaskCall, RawMask, changed};
use crate::signals::Mask;
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub(crate) enum Argument { Zero, Flags(u64), ChildTid }

#[derive(Clone,Copy)]
pub(crate) struct BirthCall {
    pub(crate) number: u32,
    pub(crate) arguments: [Option<Argument>;5],
}

#[derive(Clone,Copy)]
enum Op {
    Save(u32,i32,u64,usize),
    Fork(BirthCall),
    Restore(u32,i32,usize),
}

spec fn number(target:Target) -> u32 {
    if target.abi() is Arm { 135 } else { 14 }
}

spec fn all() -> u64 { u64::MAX }
spec fn app() -> u64 { 0xfffffffc7fffffffu64 }

spec fn birth(target:Target) -> BirthCall {
    let zero = Some(Argument::Zero);
    let tid = Some(Argument::ChildTid);
    let flags = Some(Argument::Flags(0x01200011u64));
    match target {
        Target::Gnu(Abi::Arm) => BirthCall { number:220, arguments:[flags,zero,zero,zero,tid] },
        Target::Gnu(Abi::X86) => BirthCall { number:56, arguments:[flags,zero,zero,tid,zero] },
        Target::Musl(Abi::Arm) => BirthCall { number:220, arguments:[Some(Argument::Flags(17)),zero,None,None,None] },
        Target::Musl(Abi::X86) => BirthCall { number:57, arguments:[None,None,None,None,None] },
    }
}

spec fn route(target:Target) -> Seq<Op> {
    let nr = number(target);
    let inner = seq![Op::Save(nr,0,all(),8),Op::Fork(birth(target)),Op::Restore(nr,2,8)];
    if target is Musl {
        seq![Op::Save(nr,0,app(),8)] + inner + seq![Op::Restore(nr,2,8)]
    } else { inner }
}

// The source extractor keeps the order of the save, native fork and restore.
fn native_route(target:Target) -> (ops:Vec<Op>)
    ensures ops@ =~= route(target),
{
    let nr = match target.architecture() {
        Abi::Arm => include!(concat!(env!("RAW_SIGNALS"),"/arm-mask-number.rs")),
        Abi::X86 => include!(concat!(env!("RAW_SIGNALS"),"/x86-mask-number.rs")),
    };
    let fork = match target {
        Target::Gnu(Abi::Arm) => include!(concat!(env!("FORK_MASK"),"/gnu-arm.rs")),
        Target::Gnu(Abi::X86) => include!(concat!(env!("FORK_MASK"),"/gnu-x86.rs")),
        Target::Musl(Abi::Arm) => include!(concat!(env!("FORK_MASK"),"/musl-arm.rs")),
        Target::Musl(Abi::X86) => include!(concat!(env!("FORK_MASK"),"/musl-x86.rs")),
    };
    let mut ops = Vec::new();
    match target {
        Target::Gnu(_) => { include!(concat!(env!("FORK_MASK"),"/gnu.rs")); },
        Target::Musl(_) => { include!(concat!(env!("FORK_MASK"),"/musl.rs")); },
    }
    ops
}

pub(crate) struct Scope {
    pub(crate) save: (MaskCall,RawMask),
    pub(crate) restore: (MaskCall,RawMask),
}

// A nested receipt records both native calls even when libc ignored an error.
pub(crate) struct Receipt {
    pub(crate) target: Target,
    pub(crate) fork: (BirthCall,Result<i32,i32>),
    pub(crate) entry: Mask,
    pub(crate) outer: Option<Scope>,
    pub(crate) inner: Scope,
    pub(crate) returned: Mask,
}

spec fn path(scope:Scope, middle:Seq<Op>) -> Seq<Op> {
    let (input,_) = scope.save;
    let (output,_) = scope.restore;
    seq![Op::Save(input.number,input.how,input.input.word,input.bytes)] + middle
        + seq![Op::Restore(output.number,output.how,output.bytes)]
}

spec fn entered(entry:Mask,scope:Scope) -> Mask {
    if scope.save.1.word == 0 { changed(entry,scope.save.0.how,scope.save.0.input) } else { entry }
}

spec fn left(middle:Mask,scope:Scope) -> Mask {
    if scope.restore.1.word == 0 { changed(middle,scope.restore.0.how,scope.restore.0.input) } else { middle }
}

spec fn scoped(entry:Mask,scope:Scope) -> bool {
    &&& scope.save.0.copy_previous
    &&& -4095 <= scope.save.1.word <= 0
    &&& scope.save.1.previous == if scope.save.1.word == 0 { Some(entry) } else { None }
    &&& !scope.restore.0.copy_previous
    &&& -4095 <= scope.restore.1.word <= 0 && scope.restore.1.previous is None
    &&& (scope.save.1.previous matches Some(prior) ==> scope.restore.0.input == prior)
}

spec fn inner_entry(receipt:Receipt) -> Mask {
    match receipt.outer {
        Some(outer) => entered(receipt.entry,outer),
        None => receipt.entry,
    }
}

pub(crate) closed spec fn protects_notification(receipt:Receipt) -> bool {
    let entry = inner_entry(receipt);
    let blocked = entered(entry,receipt.inner);
    &&& receipt.entry.members().contains(17)
    &&& entry.members().contains(17)
    &&& blocked.members().contains(17)
    &&& left(blocked,receipt.inner).members().contains(17)
    &&& receipt.returned.members().contains(17)
}

pub(crate) closed spec fn captured(receipt:Receipt) -> bool {
    let inner = path(receipt.inner,seq![Op::Fork(receipt.fork.0)]);
    let before_fork = inner_entry(receipt);
    let after_fork = left(entered(before_fork,receipt.inner),receipt.inner);
    &&& scoped(before_fork,receipt.inner)
    &&& match receipt.outer {
        Some(outer) => scoped(receipt.entry,outer) && path(outer,inner) =~= route(receipt.target)
            && receipt.returned == left(after_fork,outer),
        None => inner =~= route(receipt.target) && receipt.returned == after_fork,
    }
}

pub(crate) open spec fn saved(receipt:Receipt) -> bool {
    receipt.inner.save.1.word == 0 &&
        (receipt.outer matches Some(scope) ==> scope.save.1.word == 0)
}

pub(crate) open spec fn normalized(mask:Mask) -> bool {
    mask.word & 0x40100u64 == 0
}

pub(crate) open spec fn successful_restore(receipt:Receipt) -> bool {
    match receipt.outer {
        Some(outer) => outer.restore.1.word == 0,
        None => receipt.inner.restore.1.word == 0,
    }
}

proof fn preserve_scope(entry:Mask,scope:Scope,inside:Mask)
    requires scoped(entry,scope), scope.save.1.word == 0,
        scope.save.0.how == 0, scope.restore.0.how == 2,
        entry.members().contains(17) ==> inside.members().contains(17),
    ensures normalized(entry) ==> normalized(entered(entry,scope)),
        normalized(entry) ==> left(inside,scope) == if scope.restore.1.word == 0 { entry } else { inside },
        entry.members().contains(17) ==> entered(entry,scope).members().contains(17)
            && left(inside,scope).members().contains(17),
{
    let prior = entry.word;
    let add = scope.save.0.input.word;
    let next = entered(entry,scope).word;
    assert(prior & 0x40100u64 == 0 ==> next & 0x40100u64 == 0) by(bit_vector)
        requires next == prior | (add & !0x40100u64);
    assert((prior & 0x10000u64 != 0) ==> (next & 0x10000u64 != 0)) by(bit_vector)
        requires next == prior | (add & !0x40100u64);
    assert((1u64 << 16u32) == 0x10000u64) by(bit_vector);
    let restored = left(inside,scope).word;
    if scope.restore.1.word == 0 {
        assert(restored == prior & !0x40100u64);
        assert((prior & 0x10000u64 != 0) == (restored & 0x10000u64 != 0)) by(bit_vector)
            requires restored == prior & !0x40100u64;
        assert(prior & 0x40100u64 == 0 ==> restored == prior) by(bit_vector)
            requires restored == prior & !0x40100u64;
    }
}

pub(crate) proof fn parent_mask(receipt:Receipt)
    requires captured(receipt), saved(receipt),
    ensures receipt.entry.members().contains(17) ==> receipt.returned.members().contains(17)
            && protects_notification(receipt),
        successful_restore(receipt) && normalized(receipt.entry) ==> receipt.returned == receipt.entry,
{
    let inner = receipt.inner;
    match receipt.outer {
        Some(outer) => {
            let seen = path(outer,path(inner,seq![Op::Fork(receipt.fork.0)]));
            let expected = route(receipt.target);
            assert(seen.len() == 5);
            assert(receipt.target is Musl);
            assert(seen =~= expected);
            assert(seen[0] == expected[0] && seen[4] == expected[4]);
            assert(seen[1] == expected[1] && seen[3] == expected[3]);
            assert(outer.save.0.how == 0 && outer.restore.0.how == 2);
            assert(inner.save.0.how == 0 && inner.restore.0.how == 2);
            let first = entered(receipt.entry,outer);
            preserve_scope(receipt.entry,outer,receipt.entry);
            let middle = entered(first,inner);
            preserve_scope(first,inner,first);
            preserve_scope(first,inner,middle);
            let after = left(middle,inner);
            preserve_scope(receipt.entry,outer,after);
        },
        None => {
            assert(path(inner,seq![Op::Fork(receipt.fork.0)]).len() == 3);
            assert(!(receipt.target is Musl));
            assert(inner.save.0.how == 0 && inner.restore.0.how == 2);
            preserve_scope(receipt.entry,inner,receipt.entry);
            preserve_scope(receipt.entry,inner,entered(receipt.entry,inner));
        },
    }
}

// When an inner save failed, a successful outer restore can hide its
// earlier interruption of the guard from a post-fork mask observation.
proof fn lost_before_restore(target:Target)
    ensures exists|e:Receipt| #[trigger] captured(e) && !saved(e)
        && e.fork.1 == Ok(2i32) && e.entry.members().contains(17)
        && !protects_notification(e)
        && !left(e.entry,e.inner).members().contains(17)
        && (target is Musl ==> e.returned == e.entry),
{
    let nr = number(target);
    let empty = Mask { word:0 };
    let entry = Mask { word:0x10000 };
    let inner = Scope {
        save:(MaskCall { number:nr,how:0,input:Mask { word:all() },copy_previous:true,bytes:8 },
            RawMask { word:(-1int) as i64,previous:None }),
        restore:(MaskCall { number:nr,how:2,input:empty,copy_previous:false,bytes:8 },
            RawMask { word:0,previous:None }),
    };
    let outer = Scope {
        save:(MaskCall { number:nr,how:0,input:Mask { word:app() },copy_previous:true,bytes:8 },
            RawMask { word:0,previous:Some(entry) }),
        restore:(MaskCall { number:nr,how:2,input:entry,copy_previous:false,bytes:8 },
            RawMask { word:0,previous:None }),
    };
    let fuse = seq![Op::Fork(birth(target))];
    let e = Receipt {
        target,
        fork:(birth(target),Ok(2i32)),
        entry,
        outer:if target is Musl { Some(outer) } else { None },
        inner,
        returned:if target is Musl { entry } else { empty },
    };
    empty.empty();
    assert((17i32 - 1) as u32 == 16u32);
    assert((1u64 << 16u32) == 0x10000u64) by(bit_vector);
    assert((0x10000u64 & 0x10000u64) != 0) by(bit_vector);
    assert(entry.members().contains(17));
    assert((0u64 & !0x40100u64) == 0u64) by(bit_vector);
    assert forall|mask:Mask| #[trigger] left(mask,inner) == empty by {
        assert(left(mask,inner).word == 0u64 & !0x40100u64);
    }
    assert(left(entry,inner) == empty);
    assert(left(entered(entry,inner),inner) == empty);
    assert(left(entered(entered(entry,outer),inner),inner) == empty);
    assert(left(empty,outer) == entry) by {
        assert((0x10000u64 & !0x40100u64) == 0x10000u64) by(bit_vector);
    };
    assert(scoped(entry,inner));
    assert(scoped(entered(entry,outer),inner));
    assert(scoped(entry,outer));
    if target is Musl {
        assert(path(outer,path(inner,fuse)) =~= route(target));
    } else {
        assert(path(inner,fuse) =~= route(target));
    }
    assert(captured(e));
    assert(!saved(e));
    assert(e.fork.1 == Ok(2i32) && e.entry.members().contains(17)
        && !left(e.entry,e.inner).members().contains(17)
        && (target is Musl ==> e.returned == e.entry));
}

// Only the outermost restore fails. Its changed mask survives on a rejected
// fork as well as on a parent return with a new child.
pub(crate) proof fn failed_restore(target:Target,rejected:bool) -> (e:Receipt)
    ensures captured(e) && e.target == target
        && e.entry == crate::native_delivery::watched_mask() && normalized(e.entry)
        && e.fork.1 == (if rejected { Err(11i32) } else { Ok(2i32) })
        && saved(e) && protects_notification(e) && !successful_restore(e)
        && e.returned != e.entry,
{
    use crate::native_delivery::watched_mask;
    let entry = watched_mask();
    let scope = |prior:Mask,word:u64,r:i64| Scope {
        save:(crate::raw_signals::raw_call(target,0,Mask { word },true),
            RawMask { word:0,previous:Some(prior) }),
        restore:(crate::raw_signals::raw_call(target,2,prior,false),
            RawMask { word:r,previous:None }),
    };
    let failed = (-1int) as i64;
    let outer = scope(entry,app(),failed);
    let inner = if target is Musl { scope(entered(entry,outer),all(),0) } else { scope(entry,all(),failed) };
    let e = Receipt {
        target,
        fork:(birth(target),if rejected { Err(11i32) } else { Ok(2i32) }),
        entry,
        outer:if target is Musl { Some(outer) } else { None },
        inner,
        returned:entered(entry,if target is Musl {outer} else {inner}),
    };
    crate::native_delivery::watched_mask_members();
    assert(normalized(watched_mask())) by(compute);
    let fuse = seq![Op::Fork(birth(target))];
    if target is Musl {
        assert(path(outer,path(inner,fuse)) =~= route(target));
        preserve_scope(entry,outer,entry);
        preserve_scope(entered(entry,outer),inner,entered(entry,outer));
        preserve_scope(entered(entry,outer),inner,entered(entered(entry,outer),inner));
        assert(changed(watched_mask(),0,Mask { word:app() }) != watched_mask()) by(compute);
    } else {
        assert(path(inner,fuse) =~= route(target));
        assert(changed(watched_mask(),0,Mask { word:all() }) != watched_mask()) by(compute);
    }
    assert(captured(e));
    parent_mask(e);
    assert(e.returned != e.entry);
    e
}

}
