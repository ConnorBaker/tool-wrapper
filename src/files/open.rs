//! Returning Linux opens establish the live owner used by filesystem operations.

use crate::file_identity::{Entry, StatusSource, status};
use crate::staged::{self, OpenFile};
use rustix::{
    fs::{AtFlags, CWD, MemfdFlags, Mode, OFlags, unlinkat},
    io::{self as rx, retry_on_intr},
};
use std::{
    ffi::CStr,
    fs::File,
    io,
    os::fd::{AsRawFd, IntoRawFd, OwnedFd},
    os::unix::fs::FileExt,
    path::Path,
};

#[cfg(any(feature = "publish", verus_keep_ghost))]
use rustix::fs::{RenameFlags, renameat, renameat_with};

#[cfg(verus_keep_ghost)]
use crate::{
    artifact_exact_write as write,
    inheritance::{self, Descriptor},
    native_commit::{
        Abi, Call, Reply, allocated, borrowed, duplicate_slots, finished, memfd_call, open_call,
        released, rename_call, sync_call, unit_reply,
    },
    native_direct_output::{close_call, direct_open, opened_trace, unlink_call},
    native_directory::{Slot, Slots, descriptors, has_slot},
    native_fcntl::Target,
    response_stage::{copy_call, fresh, snapshot, write_result},
    std_path::spelling,
    std_wait::{errno, io_errno},
};
#[cfg(verus_keep_ghost)]
use {std::ffi::CString, vstd::prelude::*};

// Each returning operation borrows the actor's original descriptor timeline.
macro_rules! file_trace {
    ($actor:ident, $law:ident, $operation:path, $($arg:expr),+) => {{
        proof_decl! { let ghost input = *$actor; }
        #[cfg(verus_keep_ghost)]
        let trace = $actor.file_trace();
        proof_decl! { let ghost before = trace@; }
        let reply = $operation($($arg,)+ #[cfg(verus_keep_ghost)] trace);
        proof_decl! { let ghost after = trace@; }
        proof! { crate::native_publication_io::installed_files::$law(&input,$actor,before,after); }
        reply
    }};
}
pub(crate) use file_trace;

#[cfg_attr(verus_keep_ghost, verus_spec(ensures bits(BASE) == 0o2004000u32,))]
const BASE: OFlags = {
    proof! { assert((0o4000u32 | 0o2000000u32) == 0o2004000u32) by (bit_vector); }
    OFlags::NONBLOCK.union(OFlags::CLOEXEC)
};

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    close_on_exec(OPEN_GENERATED),
    forall|path:Seq<u8>| #[trigger] request(OPEN_GENERATED,path) == direct_open(abi(),path),
))]
pub(crate) const OPEN_GENERATED: OFlags = {
    proof! {
        let nofollow = if cfg!(target_arch = "aarch64") { 0o100000u32 } else { 0o400000u32 };
        let large_file = if cfg!(target_arch = "aarch64") { 0o400000u32 } else { 0o100000u32 };
        let word = ((0o2004000u32 | 2u32) | nofollow) | 0o400u32;
        assert((word & 0o2000000u32) != 0 && word | large_file == 0o2504402u32)
            by (bit_vector) requires word == ((0o2004000u32 | 2u32) | nofollow) | 0o400u32,
                (nofollow == 0o100000u32 && large_file == 0o400000u32) ||
                    (nofollow == 0o400000u32 && large_file == 0o100000u32);
    }
    BASE.union(OFlags::RDWR)
        .union(OFlags::NOFOLLOW)
        .union(OFlags::NOCTTY)
};

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    close_on_exec(OPEN_DIRECTORY),
    forall|path:Seq<u8>| #[trigger] request(OPEN_DIRECTORY,path) == crate::native_commit::directory(abi(),path),
))]
pub(crate) const OPEN_DIRECTORY: OFlags = {
    proof! {
        let directory = if cfg!(target_arch = "aarch64") { 0o40000u32 } else { 0o200000u32 };
        let large_file = if cfg!(target_arch = "aarch64") { 0o400000u32 } else { 0o100000u32 };
        let word = (0o2004000u32 | 0u32) | directory;
        let expected = if cfg!(target_arch = "aarch64") { 0o2444000u32 } else { 0o2304000u32 };
        assert((word & 0o2000000u32) != 0 && word | large_file == expected)
            by (bit_vector) requires word == (0o2004000u32 | 0u32) | directory,
                (directory == 0o40000u32 && large_file == 0o400000u32 && expected == 0o2444000u32) ||
                    (directory == 0o200000u32 && large_file == 0o100000u32 && expected == 0o2304000u32);
    }
    BASE.union(OFlags::RDONLY).union(OFlags::DIRECTORY)
};

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    close_on_exec(OPEN_INPUT),
    forall|path:Seq<u8>| #[trigger] request(OPEN_INPUT,path) == open_call(abi(),path,0o2004400,0),
))]
pub(crate) const OPEN_INPUT: OFlags = {
    proof! {
        assert((((0o2004000u32 | 0u32) | 0o400u32) & 0o2000000u32) != 0 &&
            ((0o2004000u32 | 0u32) | 0o400u32) == 0o2004400u32) by (bit_vector);
    }
    BASE.union(OFlags::RDONLY).union(OFlags::NOCTTY)
};

#[cfg_attr(verus_keep_ghost, verus_verify)]
const EINTR: i32 = 4;

#[cfg(not(verus_keep_ghost))]
const _: () = {
    assert!(OPEN_INPUT.bits() == 0o2004400);
    assert!(MIN_COPY == libc::STDERR_FILENO + 1);
    assert!(EINTR == libc::EINTR && MemfdFlags::CLOEXEC.bits() == 1);
    if cfg!(target_arch = "aarch64") {
        assert!(OPEN_GENERATED.bits() == 0o2104402 && OPEN_DIRECTORY.bits() == 0o2044000);
    } else if cfg!(target_arch = "x86_64") {
        assert!(OPEN_GENERATED.bits() == 0o2404402 && OPEN_DIRECTORY.bits() == 0o2204000);
    }
};

verus! {
    pub(crate) open spec fn request(flags:OFlags,path:Seq<u8>) -> Call {
        open_call(abi(),path,bits(flags),0)
    }

    pub(crate) open spec fn close_on_exec(flags:OFlags) -> bool {
        bits(flags) & 0o2000000u32 != 0
    }

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExOwnedFd(OwnedFd);

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExFile(File);

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExFlags(OFlags);

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExCStr(CStr);

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExCString(CString);

    #[verus::trusted]
    pub assume_specification[<CStr as ToOwned>::to_owned](name:&CStr) -> CString;

    #[verus::trusted]
    pub uninterp spec fn label(name:&CStr) -> Seq<u8>;

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExFromBytesWithNulError(std::ffi::FromBytesWithNulError);

    #[verus::trusted]
    pub assume_specification[CStr::from_bytes_with_nul](bytes:&[u8]) -> (r:Result<&CStr,std::ffi::FromBytesWithNulError>)
        ensures (r is Ok) == (bytes@.len()>0 && bytes@.last()==0 && !bytes@.drop_last().contains(0u8)),
            r matches Ok(name) ==> label(name)==bytes@.drop_last();

    #[verus::trusted]
    pub assume_specification[CStr::to_bytes](name:&CStr) -> (bytes:&[u8])
        ensures bytes@ == label(name);

    #[verus::trusted]
    pub uninterp spec fn slot<T>(file:&T) -> i32;

    #[verus::trusted]
    pub uninterp spec fn description<T>(file:&T) -> int;

    #[verus::trusted]
    pub uninterp spec fn bits(flags:OFlags) -> u32;

    #[verus::trusted]
    mod flag_values {
        use super::*;

        pub assume_specification[OFlags::RDONLY] -> (r:OFlags) ensures bits(r) == 0;
        pub assume_specification[OFlags::RDWR] -> (r:OFlags) ensures bits(r) == 2;
        pub assume_specification[OFlags::APPEND] -> (r:OFlags)
            ensures bits(r) == crate::native_artifact::APPEND;
        pub assume_specification[OFlags::contains](flags:&OFlags,other:OFlags) -> (present:bool)
            ensures present == (bits(*flags) & bits(other) == bits(other));
        pub assume_specification[OFlags::NOCTTY] -> (r:OFlags) ensures bits(r) == 0o400;
        pub assume_specification[OFlags::NONBLOCK] -> (r:OFlags) ensures bits(r) == 0o4000;
        pub assume_specification[OFlags::CLOEXEC] -> (r:OFlags) ensures bits(r) == 0o2000000;
        pub assume_specification[OFlags::NOFOLLOW] -> (r:OFlags)
            ensures bits(r) == if cfg!(target_arch = "aarch64") {0o100000u32} else {0o400000u32};
        pub assume_specification[OFlags::DIRECTORY] -> (r:OFlags)
            ensures bits(r) == if cfg!(target_arch = "aarch64") {0o40000u32} else {0o200000u32};
        pub assume_specification[OFlags::union](left:OFlags,right:OFlags) -> (r:OFlags)
            ensures bits(r) == bits(left) | bits(right);
    }

    #[verus::trusted]
    pub assume_specification[<File as From<OwnedFd>>::from](fd: OwnedFd) -> (r:File)
        ensures slot(&r) == slot(&fd), description(&r) == description(&fd), snapshot(&r)==snapshot(&fd);

    #[verus::trusted]
    pub assume_specification[<File as AsRawFd>::as_raw_fd](file: &File) -> (r:i32)
        ensures r == slot(file), r >= 0;

    #[verus::trusted]
    pub assume_specification[<OwnedFd as AsRawFd>::as_raw_fd](file: &OwnedFd) -> (r:i32)
        ensures r == slot(file), r >= 0;

    #[verus::trusted]
    pub assume_specification[<File as IntoRawFd>::into_raw_fd](file: File) -> (r:i32)
        ensures r == slot(&file);

    pub(super) open spec fn abi() -> Abi { crate::native_task::HOST }

    pub(super) tracked struct State(pub(super) ghost Seq<(Call,Reply)>,pub(super) ghost Seq<Slots>);

    pub(super) open spec fn well_formed(state:State) -> bool {
        state.1.len() == state.0.len() + 1
    }

    pub(super) open spec fn preserves(before:State,after:State) -> bool {
        well_formed(before) && well_formed(after) && before.0.is_prefix_of(after.0)
            && before.1.is_prefix_of(after.1)
    }

    pub(super) open spec fn stable_slots(before:State,after:State) -> bool {
        &&& preserves(before,after)
        &&& forall|i:int| before.0.len() <= i <= after.0.len() ==>
            #[trigger] after.1[i] == before.1.last()
    }

    pub(super) open spec fn owns<T>(state:State,file:&T) -> bool {
        borrowed(state.1.last(),slot(file),description(file))
    }

    pub(super) open spec fn open_reply<T>(result:Result<T,i32>) -> Reply {
        match result { Ok(file) => Reply::Opened(slot(&file)), Err(code) => Reply::Error(code) }
    }

    pub(super) open spec fn opened<T>(path:Seq<u8>,call:Call,before:State,after:State,result:Result<T,i32>) -> bool {
        &&& preserves(before,after)
        &&& if path.contains(0u8) { after == before && result == Err(22) }
            else { finished(call,before.0,after.0,open_reply(result))
                && allocated(before.1.last(),after.1.last(),call,open_reply(result))
                && (forall|i:int| before.0.len() <= i < after.0.len() ==>
                    #[trigger] after.1[i] == before.1.last()) }
        &&& result matches Ok(file) ==> owns(after,&file)
    }

    pub(super) proof fn record(tracked state:&mut State,call:Call,attempts:nat,reply:Reply,end:Slots)
        requires well_formed(*old(state)),
        ensures preserves(*old(state),*final(state)), final(state).1.last() == end,
            final(state).0.len() == old(state).0.len() + attempts + 1,
            attempts == 0 ==> final(state).0 == old(state).0.push((call,reply)),
            reply != Reply::Error(4) ==> finished(call,old(state).0,final(state).0,reply),
            forall|i:int| old(state).0.len() <= i < final(state).0.len() ==>
                #[trigger] final(state).1[i] == old(state).1.last(),
    {
        let before = *state;
        let errors = Seq::new(attempts, |_:int| (call,Reply::Error(4)));
        let frames = Seq::new(attempts, |_:int| before.1.last());
        let prefix = before.0 + errors;
        *state = State(prefix.push((call,reply)),(before.1 + frames).push(end));
        assert(state.0.drop_last() =~= prefix);
        assert forall|i:int| before.0.len() <= i < prefix.len()
            implies #[trigger] prefix[i] == (call,Reply::Error(4)) by {
            assert(prefix[i] == errors[i - before.0.len()]);
        }
        assert forall|i:int| before.0.len() <= i < state.0.len()
            implies #[trigger] state.1[i] == before.1.last() by {
            if i == before.0.len() { assert(state.1[i] == before.1.last()); }
            else { assert(state.1[i] == frames[i - before.1.len()]); }
        }
        if attempts == 0 {
            assert(errors =~= Seq::empty());
        }
    }

    pub(super) proof fn record_close(tracked state:&mut State,fd:i32,error:Option<i32>)
        requires well_formed(*old(state)), has_slot(old(state).1.last(),fd) <==> error != Some(9),
        ensures preserves(*old(state),*final(state)),
            final(state).0 == old(state).0.push((close_call(abi(),fd),final(state).0.last().1)),
            final(state).0.last().1 == match error { Some(code) => Reply::Error(code), None => Reply::Done },
            released(old(state).1.last(),final(state).1.last(),fd,final(state).0.last().1),
    {
        let slots = state.1.last();
        let end = if has_slot(slots,fd) { slots.remove(fd as u32) } else { slots };
        let reply = match error { Some(code) => Reply::Error(code), None => Reply::Done };
        record(state,close_call(abi(),fd),0,reply,end);
    }

    pub(super) open spec fn convert<T>(result:io::Result<T>) -> Result<T,i32> {
        match result { Ok(file) => Ok(file), Err(error) => Err(io_errno(&error).unwrap()) }
    }

    #[verus::trusted]
    type RelativeName = (i32, Seq<u8>, bool);

    #[verus::trusted]
    type EntryChange = Option<(Seq<u8>, Option<RelativeName>)>;

    #[verus::trusted]
    pub(super) open spec fn entry_change(source:Seq<u8>,dest:Option<RelativeName>) -> EntryChange {
        if source.contains(0u8) || (dest matches Some((_,name,_)) && name.contains(0u8)) {
            None
        } else {
            Some((source,dest))
        }
    }

    pub(super) open spec fn entry_call(abi:Abi,change:EntryChange) -> Option<Call> {
        match change {
            Some((path,None)) => Some(unlink_call(abi,-100i32,path,0)),
            Some((path,Some((fd,name,exclusive)))) => Some(rename_call(abi,-100i32,path,fd,name,
                if exclusive { Some(1u32) } else { None })),
            None => None,
        }
    }

    pub(super) open spec fn changed_entry(abi:Abi,source:Seq<u8>,dest:Option<RelativeName>,
        before:Seq<(Call,Reply)>,after:Seq<(Call,Reply)>,result:Result<(),i32>) -> bool {
        match entry_call(abi,entry_change(source,dest)) {
            None => after == before && result == Err(22),
            Some(call) => after == before.push((call,unit_reply(result))),
        }
    }

    proof fn record_entry(tracked state:&mut State,receipt:EntryChange,answer:rx::Result<()>)
        requires well_formed(*old(state)),
        ensures stable_slots(*old(state),*final(state)),
            match entry_call(abi(),receipt) {
                None => *final(state) == *old(state),
                Some(call) => final(state).0 == old(state).0.push((call,match answer {
                    Ok(()) => Reply::Done, Err(error) => Reply::Error(errno(error)),
                })),
            },
    {
        if let Some(request) = entry_call(abi(),receipt) {
            let reply = match answer { Ok(()) => Reply::Done, Err(error) => Reply::Error(errno(error)) };
            let slots = state.1.last();
            record(state,request,0,reply,slots);
        }
    }
}

// Each Rustix call returns EINVAL without a syscall when its path conversion fails.
// The receipt distinguishes that case from a kernel error and identifies the request.
macro_rules! entry_primitive {
    ($(#[$cfg:meta])* fn $name:ident($path:ident $(, $arg:ident: $ty:ty)*) => $destination:expr, $call:expr) => {
        $(#[$cfg])*
        #[cfg_attr(verus_keep_ghost, verifier::external_body)]
        #[cfg_attr(verus_keep_ghost, verus::trusted)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            with -> receipt: Ghost<EntryChange>
            ensures receipt@ == entry_change($path@,$destination),
                if receipt@ is None { r matches Err(e) && errno(e) == 22 } else { true },
        ))]
        #[inline]
        fn $name($path: &[u8], $($arg: $ty),*) -> rx::Result<()> {
            proof_decl! { let ghost receipt = entry_change($path@,$destination); }
            proof_with! { |= Ghost(receipt) }
            $call
        }
    };
}

entry_primitive!(
    #[cfg(any(feature = "publish", verus_keep_ghost))]
    fn replace_entry(path, parent: &File, name: &[u8]) => Some((slot(parent), name.view(), false)),
    renameat(CWD, path, parent, name)
);
entry_primitive!(
    #[cfg(any(feature = "publish", verus_keep_ghost))]
    fn claim_entry(path, parent: &File, name: &[u8]) => Some((slot(parent), name.view(), true)),
    renameat_with(CWD, path, parent, name, RenameFlags::NOREPLACE)
);
entry_primitive!(fn remove_entry(path) => None, unlinkat(CWD, path, AtFlags::empty()));

#[cfg(any(feature = "publish", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures r matches Err(e) ==> io_errno(&e) is Some,
        stable_slots(old(state)@,final(state)@),
        changed_entry(abi(),path@,Some((slot(parent),name@,exclusive)),old(state)@.0,final(state)@.0,convert(r)),
))]
#[inline]
pub(crate) fn rename_file(
    path: &[u8],
    parent: &File,
    name: &[u8],
    exclusive: bool,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<()> {
    proof_decl! { let ghost mut receipt:EntryChange = None; }
    let answer = if exclusive {
        proof_with! { => Ghost(receipt) }
        claim_entry(path, parent, name)
    } else {
        proof_with! { => Ghost(receipt) }
        replace_entry(path, parent, name)
    };
    proof! { record_entry(state.borrow_mut(),receipt,answer); }
    answer.map_err(io::Error::from)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures r matches Err(e) ==> io_errno(&e) is Some,
        stable_slots(old(state)@,final(state)@),
        changed_entry(abi(),path@,None,old(state)@.0,final(state)@.0,convert(r)),
))]
#[inline]
pub(crate) fn unlink_file(
    path: &[u8],
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<()> {
    proof_decl! { let ghost mut receipt:EntryChange = None; }
    proof_with! { => Ghost(receipt) }
    let answer = remove_entry(path);
    proof! { record_entry(state.borrow_mut(),receipt,answer); }
    answer.map_err(io::Error::from)
}

// Rustix retries identical native opens; its receipt records the absorbed
// interruptions and any fresh owned slot returned by the terminal request.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with live: Ghost<Slots> -> receipt: Ghost<(nat, Option<Slot>)>
    requires bits(flags) & 0o2000000u32 != 0,
    ensures match r {
        Ok(fd) => receipt@.1 matches Some(entry) && !spelling(path).contains(0u8)
            && slot(&fd) >= 0 && !live@.contains_key(slot(&fd) as u32)
            && entry.descriptor.description == description(&fd) && entry.descriptor.close_on_exec
            && forall|i:u32| #[trigger] live@.contains_key(i) ==> live@[i].descriptor.description != description(&fd),
        Err(error) => receipt@.1 is None && errno(error) != 4
            && (spelling(path).contains(0u8) ==> receipt@.0 == 0 && errno(error) == 22),
    },
))]
fn returning_open(path: &Path, flags: OFlags) -> rx::Result<OwnedFd> {
    proof_with! { |= Ghost((0nat, None)) }
    retry_on_intr(|| rustix::fs::open(path, flags, Mode::empty()))
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@), close_on_exec(flags),
    ensures r matches Err(error) ==> io_errno(&error) is Some,
        opened(spelling(path),request(flags,spelling(path)),old(state)@,final(state)@,convert(r)),
))]
pub(crate) fn open_file(
    path: &Path,
    flags: OFlags,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<File> {
    proof_decl! { let ghost before = state@.1.last(); }
    proof_with! { Ghost(before) => Ghost(receipt) }
    let result = returning_open(path, flags);
    proof! {
        if !spelling(path).contains(0u8) {
            let request = request(flags,spelling(path));
            let answer = match &result { Ok(fd) => Reply::Opened(slot(fd)), Err(e) => Reply::Error(errno(*e)) };
            let next = match (&result,receipt.1) {
                (Ok(fd),Some(entry)) => before.insert(slot(fd) as u32,entry),
                _ => before,
            };
            let word = bits(flags);
            assert(((word | 0o400000u32) & 0o2000000u32) != 0 && ((word | 0o100000u32) & 0o2000000u32) != 0)
                by (bit_vector) requires word & 0o2000000u32 != 0;
            assert(allocated(before,next,request,answer));
            let start = state@.0.len();
            record(state.borrow_mut(),request,receipt.0,answer,next);
            assert(state@.0.len() == start + receipt.0 + 1);
        }
    }
    Ok(File::from(result?))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures r matches Err(error) ==> io_errno(&error) is Some,
        preserves(old(state)@,final(state)@),
        opened_trace(abi(),spelling(path),old(state)@.0,final(state)@.0,
            old(state)@.1.last(),final(state)@.1.last(),convert(r)),
))]
pub(crate) fn open_generated(
    path: &Path,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<(File, Entry)> {
    let file = open_file(
        path,
        OPEN_GENERATED,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    proof_decl! { let ghost acquired = state@; let ghost fd = slot(&file); }
    match status(
        StatusSource::Descriptor(&file),
        #[cfg(verus_keep_ghost)]
        state,
    ) {
        Ok(entry) => {
            proof! {
                assert(state@.0.drop_last() =~= acquired.0);
                assert(state@.1.last() == acquired.1.last());
            }
            Ok((file, entry))
        }
        Err(error) => {
            proof_decl! { let ghost inspected = state@; }
            retire_file(
                file,
                #[cfg(verus_keep_ghost)]
                state,
            );
            proof! {
                assert(state@.0.drop_last() =~= inspected.0);
                assert(inspected.0.drop_last() =~= acquired.0);
                assert(inspected.1.last() == acquired.1.last());
                assert(state@.1.last() =~= old(state)@.1.last());
                assert(finished(direct_open(abi(),spelling(path)),old(state)@.0,
                    state@.0.drop_last().drop_last(),Reply::Opened(fd)));
            }
            Err(error)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OpenFile for File {
    #[cfg(verus_keep_ghost)]
    verus_trait_impl! {
        open spec fn slot(&self) -> u32 { slot(self) as u32 }
        open spec fn description(&self) -> int { description(self) }
        open spec fn bytes(&self) -> Seq<u8> { snapshot(self).image }
        open spec fn offset(&self) -> int { snapshot(self).offset }
        open spec fn close_on_exec(&self) -> bool { snapshot(self).cloexec }
    }

    fn raw_slot(&self) -> u32 {
        staged::raw_slot(self.as_raw_fd())
    }
}

// Rustix returns the fresh close-on-exec slot or the original Linux errno.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with before: Ghost<Slots> -> receipt: Ghost<Option<Slot>>
    ensures match r {
        Ok(fd) => receipt@ matches Some(entry)
            && fresh(&fd) && slot(&fd) >= 0 && !before@.contains_key(slot(&fd) as u32)
            && entry.descriptor.description == description(&fd) && entry.descriptor.close_on_exec
            && entry.directory is None
            && forall|i:u32| #[trigger] before@.contains_key(i) ==> before@[i].descriptor.description != description(&fd),
        Err(error) => receipt@ is None && 1 <= errno(error) <= 4095,
    },
))]
fn returning_memfd(name: &CStr) -> rx::Result<OwnedFd> {
    proof_with! { |= Ghost(None) }
    rustix::fs::memfd_create(name, MemfdFlags::CLOEXEC)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures preserves(old(state)@,final(state)@),
        final(state)@.0 == old(state)@.0.push((memfd_call(abi(),label(name)),open_reply(convert(r)))),
        allocated(old(state)@.1.last(),final(state)@.1.last(),memfd_call(abi(),label(name)),open_reply(convert(r))),
        match r {
            Ok(file) => fresh(&file) && slot(&file)>=0 && owns(final(state)@,&file)
                && final(state)@.1.last()[slot(&file) as u32].directory is None,
            Err(error) => io_errno(&error) matches Some(code) && 1 <= code <= 4095,
        },
))]
pub(crate) fn memfd_file(
    name: &CStr,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<File> {
    proof_decl! { let ghost before = state@.1.last(); }
    proof_with! { Ghost(before) => Ghost(receipt) }
    let result = returning_memfd(name);
    proof! {
        let reply = match &result { Ok(fd) => Reply::Opened(slot(fd)), Err(error) => Reply::Error(errno(*error)) };
        let next = match (&result,receipt) {
            (Ok(fd),Some(entry)) => before.insert(slot(fd) as u32,entry),
            _ => before,
        };
        assert((1u32 & 1u32) == 1u32) by (bit_vector);
        record(state.borrow_mut(),memfd_call(abi(),label(name)),0,reply,next);
    }
    Ok(File::from(result?))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const MIN_COPY: i32 = 3;

// F_DUPFD_CLOEXEC supplies the first available slot at or above the
// requested minimum. Both handles name the same open file description.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with before: Ghost<Slots>
    requires minimum>=0,
    ensures match r {
        Ok(copy) => {
            &&& slot(file)>=0 && before@.contains_key(slot(file) as u32)
            &&& before@[slot(file) as u32].descriptor.description==description(file)
            &&& slot(&copy)>=minimum && !before@.contains_key(slot(&copy) as u32)
            &&& forall|fd:u32| minimum<=fd<slot(&copy) ==> #[trigger] before@.contains_key(fd)
            &&& description(&copy)==description(file) && snapshot(&copy).cloexec
            &&& snapshot(&copy).image==snapshot(file).image && snapshot(&copy).offset==snapshot(file).offset
        },
        Err(error) => 1<=errno(error)<=4095,
    },
))]
fn returning_duplicate(file: &File, minimum: i32) -> rx::Result<OwnedFd> {
    rustix::io::fcntl_dupfd_cloexec(file, minimum)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures preserves(old(state)@,final(state)@),
        final(state)@.0==old(state)@.0.push((copy_call(file.slot()),open_reply(convert(r)))),
        match r {
            Ok(copy) => staged::duplicate_of(file,&copy) && copy.slot()<=i32::MAX &&
                borrowed(old(state)@.1.last(),slot(file),description(file)) &&
                inheritance::first_vacancy(descriptors(old(state)@.1.last()),3,copy.slot()) &&
                duplicate_slots(old(state)@.1.last(),final(state)@.1.last(),slot(file),3,true,copy.slot() as i64),
            Err(error) => (io_errno(&error) matches Some(code) && 1<=code<=4095)
                && old(state)@.1.last()==final(state)@.1.last(),
        },
))]
pub(crate) fn duplicate_file(
    file: &File,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<File> {
    proof_decl! { let ghost before = state@.1.last(); }
    proof_with! { Ghost(before) }
    let result = returning_duplicate(file, MIN_COPY);
    proof! {
        let (reply,next) = match &result {
            Err(e) => (Reply::Error(errno(*e)),before),
            Ok(copy) => {
                let source=before[file.slot()];
                let entry=Slot { descriptor:Descriptor { close_on_exec:true, ..source.descriptor }, ..source };
                assert(!before.contains_key(slot(copy) as u32));
                (Reply::Opened(slot(copy)),before.insert(slot(copy) as u32,entry))
            },
        };
        record(state.borrow_mut(),copy_call(file.slot()),0,reply,next);
    }
    Ok(File::from(result?))
}

// The fresh memfd is private to the writer. As with positioned reads,
// the FileExt contract records each attempt, including short transfers.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot(old(file))>=0, snapshot(old(file)).buffered,
        offset<=snapshot(old(file)).image.len(), offset+bytes.len()<=u64::MAX,
    ensures slot(final(file))==slot(old(file)), description(final(file))==description(old(file)),
        ({
            let before=snapshot(old(file));
            let after=snapshot(final(file));
            &&& after.offset==before.offset && after.cloexec==before.cloexec && after.buffered
            &&& crate::transfers::recorded((before.calls,before.errno_reads),(after.calls,after.errno_reads),
                slot(old(file)) as int,|s:Seq<u8>| s.len())
            &&& write::write_receipt((before.image,after.image),offset,bytes@,
                (before.calls.len(),after.calls),before.buffered,write_result(r))
        }),
        r matches Err(e) ==> io_errno(&e) is Some || crate::response_diagnostic::simple_message(&e)
            == Some((io::ErrorKind::WriteZero,b"failed to write whole buffer"@)),
))]
pub(crate) fn write_at(file: &mut File, bytes: &[u8], offset: u64) -> io::Result<()> {
    file.write_all_at(bytes, offset)
}

// The standard library absorbs EINTR from libc fsync on this borrowed
// descriptor. Returning sync has no descriptor-table effect.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with -> attempts: Ghost<nat>
    ensures r matches Err(error) ==> io_errno(&error) matches Some(code) && code != 4,
))]
#[cfg(any(feature = "publish", verus_keep_ghost))]
fn returning_sync(file: &File) -> io::Result<()> {
    proof_with! { |= Ghost(0nat) }
    file.sync_all()
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures r matches Err(error) ==> io_errno(&error) is Some,
        stable_slots(old(state)@,final(state)@),
        finished(sync_call(abi(),slot(file)),old(state)@.0,final(state)@.0,
            crate::native_commit::unit_reply(convert(r))),
))]
#[cfg(any(feature = "publish", verus_keep_ghost))]
pub(crate) fn sync_file(
    file: &File,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<()> {
    proof_with! { => Ghost(attempts) }
    let reply = returning_sync(file);
    proof! {
        let end = state@.1.last();
        let start = state@.0.len();
        record(state.borrow_mut(),sync_call(abi(),slot(file)),attempts,crate::native_commit::unit_reply(convert(reply)),end);
        assert(state@.0.len() == start + attempts + 1);
    }
    reply
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with occupied: Ghost<bool> -> error: Ghost<Option<i32>>
    ensures occupied@ <==> error@ != Some(9),
        error@ matches Some(code) ==> 1 <= code <= 4095,
))]
fn drop_file(file: File) {
    proof_with! { |= Ghost(None) }
    drop(file)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures preserves(old(state)@,final(state)@),
        final(state)@.0 == old(state)@.0.push((close_call(abi(),slot(&file)),final(state)@.0.last().1)),
        released(old(state)@.1.last(),final(state)@.1.last(),slot(&file),final(state)@.0.last().1),
        final(state)@.0.last().1 == Reply::Done || (final(state)@.0.last().1 matches Reply::Error(code) && 1 <= code <= 4095),
))]
pub(crate) fn retire_file(file: File, #[cfg(verus_keep_ghost)] state: &mut Tracked<State>) {
    proof_decl! {
        let ghost fd = slot(&file);
        let ghost error: Option<i32>;
    }
    proof_with! { Ghost(has_slot(state@.1.last(),fd)) => Ghost(error) }
    drop_file(file);
    proof! { record_close(state.borrow_mut(),fd,error); }
}

// The linked libc reports the physical close errno. Musl absorbs EINTR.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with occupied: Ghost<bool>, musl: Ghost<bool> -> observed: Ghost<Option<i32>>
    ensures occupied@ <==> observed@ != Some(9),
        match observed@ {
            None => r == Ok(()),
            Some(4) if musl@ => r == Ok(()),
            Some(code) => r matches Err(error) && io_errno(&error) == Some(code),
        },
))]
fn close_descriptor(fd: i32) -> io::Result<()> {
    proof_with! { |= Ghost(None) }
    // SAFETY: The caller consumed the unique File and transferred its descriptor.
    if unsafe { libc::close(fd) } < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@), target@.abi() == abi(),
    ensures preserves(old(state)@,final(state)@),
        final(state)@.0 == old(state)@.0.push((close_call(abi(),slot(&file)),final(state)@.0.last().1)),
        released(old(state)@.1.last(),final(state)@.1.last(),slot(&file),final(state)@.0.last().1),
        match final(state)@.0.last().1 {
            Reply::Done | Reply::Error(4) => r == Ok(()),
            Reply::Error(code) => r matches Err(error) && io_errno(&error) == Some(code),
            _ => false,
        },
))]
pub(crate) fn close_output(
    file: File,
    #[cfg(verus_keep_ghost)] target: Ghost<Target>,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<()> {
    let fd = file.into_raw_fd();
    proof_with! { Ghost(has_slot(state@.1.last(),fd)), Ghost(target@ is Musl) => Ghost(observed) }
    let reply = close_descriptor(fd);
    proof! { record_close(state.borrow_mut(),fd,observed); }
    match reply {
        Err(error) if error.raw_os_error() == Some(EINTR) => Ok(()),
        result => result,
    }
}
