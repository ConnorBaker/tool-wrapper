//! Returning Linux opens establish the live owner used by filesystem operations.

use rustix::{
    fs::{MemfdFlags, Mode, OFlags},
    io::{self as rx, retry_on_intr},
};
use std::{
    ffi::CStr,
    fs::File,
    io,
    os::fd::{IntoRawFd, OwnedFd},
    path::Path,
};

#[cfg(not(verus_keep_ghost))]
use super::direct;

#[cfg(verus_keep_ghost)]
use crate::{
    direct,
    native_commit::{
        Abi, Call, Reply, allocated, borrowed, directory, finished, memfd_call, open_call,
        released, sync_call,
    },
    native_direct_output::{close_call, direct_open},
    native_directory::{Slot, Slots, has_slot},
    native_fcntl::Target,
    std_path::spelling,
    std_wait::{errno, io_errno},
};
#[cfg(verus_keep_ghost)]
use {
    std::{ffi::CString, os::fd::AsRawFd},
    vstd::prelude::*,
};

#[cfg_attr(verus_keep_ghost, verus::trusted)]
const OUTPUT: OFlags = OFlags::RDWR.union(OFlags::NOFOLLOW).union(OFlags::NOCTTY);
#[cfg_attr(verus_keep_ghost, verus::trusted)]
const PARENT: OFlags = OFlags::RDONLY.union(OFlags::DIRECTORY);
#[cfg_attr(verus_keep_ghost, verus::trusted)]
const INPUT: OFlags = OFlags::RDONLY.union(OFlags::NOCTTY);
#[cfg_attr(verus_keep_ghost, verus::trusted)]
const BASE: OFlags = OFlags::NONBLOCK.union(OFlags::CLOEXEC);

#[cfg_attr(verus_keep_ghost, verus_verify)]
const EINTR: i32 = 4;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum OpenMode {
    Input,
    Generated,
    #[cfg(any(feature = "publish", verus_keep_ghost))]
    Directory,
}

#[cfg(not(verus_keep_ghost))]
const _: () = {
    assert!(BASE.bits() == 0o2004000 && INPUT.bits() == 0o400);
    assert!(EINTR == libc::EINTR && MemfdFlags::CLOEXEC.bits() == 1);
    if cfg!(target_arch = "aarch64") {
        assert!(OUTPUT.bits() == 0o100402 && PARENT.bits() == 0o40000);
    } else if cfg!(target_arch = "x86_64") {
        assert!(OUTPUT.bits() == 0o400402 && PARENT.bits() == 0o200000);
    }
};

verus! {
    impl OpenMode {
        pub(crate) open spec fn request(self,path:Seq<u8>) -> Call {
            match self {
                Self::Input => open_call(abi(),path,0o2004400,0),
                Self::Generated => direct_open(abi(),path),
                Self::Directory => directory(abi(),path),
            }
        }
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
    pub assume_specification[CStr::to_bytes](name:&CStr) -> (bytes:&[u8])
        ensures bytes@ == label(name);

    #[verus::trusted]
    pub uninterp spec fn slot<T>(file:&T) -> i32;

    #[verus::trusted]
    pub uninterp spec fn description<T>(file:&T) -> int;

    #[verus::trusted]
    pub uninterp spec fn bits(flags:OFlags) -> u32;

    #[verus::trusted]
    pub assume_specification[<File as From<OwnedFd>>::from](fd: OwnedFd) -> (r:File)
        ensures slot(&r) == slot(&fd), description(&r) == description(&fd);

    #[verus::trusted]
    pub assume_specification[<File as AsRawFd>::as_raw_fd](file: &File) -> (r:i32)
        ensures r == slot(file);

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
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures bits(r) == if cfg!(target_arch = "aarch64") {0o100402u32} else {0o400402u32},))]
fn output_flags() -> OFlags {
    OUTPUT
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures bits(r) == 0o400u32,))]
fn input_flags() -> OFlags {
    INPUT
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures bits(r) == if cfg!(target_arch = "aarch64") {0o40000u32} else {0o200000u32},))]
#[cfg(any(feature = "publish", verus_keep_ghost))]
fn parent_flags() -> OFlags {
    PARENT
}

// Rustix retries identical native opens; its receipt records the absorbed
// interruptions and any fresh owned slot returned by the terminal request.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Ok(fd) => final(receipt)@.1 matches Some(entry) && !spelling(path).contains(0u8)
            && slot(&fd) >= 0 && !live@.contains_key(slot(&fd) as u32)
            && entry.descriptor.description == description(&fd) && entry.descriptor.close_on_exec
            && forall|i:u32| #[trigger] live@.contains_key(i) ==> live@[i].descriptor.description != description(&fd),
        Err(error) => final(receipt)@.1 is None && errno(error) != 4
            && (spelling(path).contains(0u8) ==> final(receipt)@.0 == 0 && errno(error) == 22),
    },
))]
fn returning_open(
    path: &Path,
    flags: OFlags,
    #[cfg(verus_keep_ghost)] live: Ghost<Slots>,
    #[cfg(verus_keep_ghost)] receipt: &mut Ghost<(nat, Option<Slot>)>,
) -> rx::Result<OwnedFd> {
    let flags = flags | BASE;
    retry_on_intr(|| rustix::fs::open(path, flags, Mode::empty()))
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures opened(spelling(path),open_call(abi(),spelling(path),bits(flags)|0o2004000u32,0),
        old(state)@,final(state)@,match r { Ok(fd) => Ok(fd), Err(error) => Err(errno(error)) }),
))]
fn open_owned(
    path: &Path,
    flags: OFlags,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> rx::Result<OwnedFd> {
    #[cfg(verus_keep_ghost)]
    let mut receipt = verus_exec_expr!(Ghost((0, None)));
    #[cfg(verus_keep_ghost)]
    let before = verus_exec_expr!(Ghost(state@.1.last()));
    let result = returning_open(
        path,
        flags,
        #[cfg(verus_keep_ghost)]
        before,
        #[cfg(verus_keep_ghost)]
        &mut receipt,
    );
    proof! {
        if !spelling(path).contains(0u8) {
            let request = open_call(abi(),spelling(path),bits(flags)|0o2004000u32,0);
            let answer = match &result { Ok(fd) => Reply::Opened(slot(fd)), Err(e) => Reply::Error(errno(*e)) };
            let next = match (&result,receipt@.1) {
                (Ok(fd),Some(entry)) => before@.insert(slot(fd) as u32,entry),
                _ => before@,
            };
            let word = bits(flags);
            assert(((word | 0o2004000u32 | 0o400000u32) & 0o2000000u32) != 0) by (bit_vector);
            assert(((word | 0o2004000u32 | 0o100000u32) & 0o2000000u32) != 0) by (bit_vector);
            assert(allocated(before@,next,request,answer));
            let start = state@.0.len();
            record(state.borrow_mut(),request,receipt@.0,answer,next);
            assert(state@.0.len() == start + receipt@.0 + 1);
        }
    }
    result
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures r matches Err(error) ==> io_errno(&error) is Some,
        opened(spelling(path),mode.request(spelling(path)),old(state)@,final(state)@,convert(r)),
))]
pub(crate) fn open_file(
    path: &Path,
    mode: OpenMode,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<File> {
    let flags = match mode {
        OpenMode::Input => input_flags(),
        OpenMode::Generated => output_flags(),
        #[cfg(any(feature = "publish", verus_keep_ghost))]
        OpenMode::Directory => parent_flags(),
    };
    proof! {
        assert((0o400u32|0o2004000u32)==0o2004400u32) by (bit_vector);
        assert((0o100402u32|0o2004000u32|0o400000u32)==0o2504402u32) by (bit_vector);
        assert((0o400402u32|0o2004000u32|0o100000u32)==0o2504402u32) by (bit_vector);
        assert((0o40000u32|0o2004000u32|0o400000u32)==0o2444000u32) by (bit_vector);
        assert((0o200000u32|0o2004000u32|0o100000u32)==0o2304000u32) by (bit_vector);
    }
    let fd = open_owned(
        path,
        flags,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    Ok(File::from(fd))
}

// Rustix returns the fresh close-on-exec slot or the original Linux errno.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Ok(fd) => final(receipt)@ matches Some(entry)
            && slot(&fd) >= 0 && !before@.contains_key(slot(&fd) as u32)
            && entry.descriptor.description == description(&fd) && entry.descriptor.close_on_exec
            && entry.directory is None
            && forall|i:u32| #[trigger] before@.contains_key(i) ==> before@[i].descriptor.description != description(&fd),
        Err(error) => final(receipt)@ is None && 1 <= errno(error) <= 4095,
    },
))]
fn returning_memfd(
    name: &CStr,
    #[cfg(verus_keep_ghost)] before: Ghost<Slots>,
    #[cfg(verus_keep_ghost)] receipt: &mut Ghost<Option<Slot>>,
) -> rx::Result<OwnedFd> {
    rustix::fs::memfd_create(name, MemfdFlags::CLOEXEC)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures preserves(old(state)@,final(state)@),
        final(state)@.0 == old(state)@.0.push((memfd_call(abi(),label(name)),open_reply(convert(r)))),
        allocated(old(state)@.1.last(),final(state)@.1.last(),memfd_call(abi(),label(name)),open_reply(convert(r))),
        match r {
            Ok(file) => owns(final(state)@,&file)
                && final(state)@.1.last()[slot(&file) as u32].directory is None,
            Err(error) => io_errno(&error) matches Some(code) && 1 <= code <= 4095,
        },
))]
pub(crate) fn memfd_file(
    name: &CStr,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<File> {
    #[cfg(verus_keep_ghost)]
    let before = verus_exec_expr!(Ghost(state@.1.last()));
    #[cfg(verus_keep_ghost)]
    let mut receipt = verus_exec_expr!(Ghost(None));
    let result = returning_memfd(
        name,
        #[cfg(verus_keep_ghost)]
        before,
        #[cfg(verus_keep_ghost)]
        &mut receipt,
    );
    proof! {
        let reply = match &result { Ok(fd) => Reply::Opened(slot(fd)), Err(error) => Reply::Error(errno(*error)) };
        let next = match (&result,receipt@) {
            (Ok(fd),Some(entry)) => before@.insert(slot(fd) as u32,entry),
            _ => before@,
        };
        assert((1u32 & 1u32) == 1u32) by (bit_vector);
        record(state.borrow_mut(),memfd_call(abi(),label(name)),0,reply,next);
    }
    Ok(File::from(result?))
}

// The standard library absorbs EINTR from libc fsync on this borrowed
// descriptor. Returning sync has no descriptor-table effect.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(error) ==> io_errno(&error) matches Some(code) && code != 4,
))]
#[cfg(any(feature = "publish", verus_keep_ghost))]
fn returning_sync(
    file: &File,
    #[cfg(verus_keep_ghost)] attempts: &mut Ghost<nat>,
) -> io::Result<()> {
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
    #[cfg(verus_keep_ghost)]
    let mut attempts = verus_exec_expr!(Ghost(0));
    let reply = returning_sync(
        file,
        #[cfg(verus_keep_ghost)]
        &mut attempts,
    );
    proof! {
        let end = state@.1.last();
        let start = state@.0.len();
        record(state.borrow_mut(),sync_call(abi(),slot(file)),attempts@,crate::native_commit::unit_reply(convert(reply)),end);
        assert(state@.0.len() == start + attempts@ + 1);
    }
    reply
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures occupied@ <==> final(error)@ != Some(9),
        final(error)@ matches Some(code) ==> 1 <= code <= 4095,
))]
fn drop_file(
    file: File,
    #[cfg(verus_keep_ghost)] occupied: Ghost<bool>,
    #[cfg(verus_keep_ghost)] error: &mut Ghost<Option<i32>>,
) {
    drop(file);
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures preserves(old(state)@,final(state)@),
        final(state)@.0 == old(state)@.0.push((close_call(abi(),slot(&file)),final(state)@.0.last().1)),
        released(old(state)@.1.last(),final(state)@.1.last(),slot(&file),final(state)@.0.last().1),
        final(state)@.0.last().1 matches Reply::Error(code) ==> 1 <= code <= 4095,
))]
pub(crate) fn retire_file(file: File, #[cfg(verus_keep_ghost)] state: &mut Tracked<State>) {
    #[cfg(verus_keep_ghost)]
    let fd = verus_exec_expr!(Ghost(slot(&file)));
    #[cfg(verus_keep_ghost)]
    let occupied = verus_exec_expr!(Ghost(has_slot(state@.1.last(),fd@)));
    #[cfg(verus_keep_ghost)]
    let mut error = verus_exec_expr!(Ghost(None));
    drop_file(
        file,
        #[cfg(verus_keep_ghost)]
        occupied,
        #[cfg(verus_keep_ghost)]
        &mut error,
    );
    proof! { record_close(state.borrow_mut(),fd@,error@); }
}

// The linked libc reports the physical close errno. Musl absorbs EINTR.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures occupied@ <==> final(observed)@ != Some(9),
        match final(observed)@ {
            None => r == Ok(()),
            Some(4) if musl@ => r == Ok(()),
            Some(code) => r matches Err(error) && io_errno(&error) == Some(code),
        },
))]
fn close_descriptor(
    fd: i32,
    #[cfg(verus_keep_ghost)] occupied: Ghost<bool>,
    #[cfg(verus_keep_ghost)] musl: Ghost<bool>,
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<Option<i32>>,
) -> io::Result<()> {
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
            Reply::Done => r is Released,
            Reply::Error(4) => if target@ is Musl { r is Released } else { r is Interrupted },
            Reply::Error(code) => r matches direct::Close::Failed(error) && io_errno(&error) == Some(code),
            _ => false,
        },
))]
pub(crate) fn close_output(
    file: File,
    #[cfg(verus_keep_ghost)] target: Ghost<Target>,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> direct::Close<io::Error> {
    let fd = file.into_raw_fd();
    #[cfg(verus_keep_ghost)]
    let occupied = verus_exec_expr!(Ghost(has_slot(state@.1.last(),fd)));
    #[cfg(verus_keep_ghost)]
    let musl = verus_exec_expr!(Ghost(target@ is Musl));
    #[cfg(verus_keep_ghost)]
    let mut observed = verus_exec_expr!(Ghost(None));
    let reply = close_descriptor(
        fd,
        #[cfg(verus_keep_ghost)]
        occupied,
        #[cfg(verus_keep_ghost)]
        musl,
        #[cfg(verus_keep_ghost)]
        &mut observed,
    );
    proof! { record_close(state.borrow_mut(),fd,observed@); }
    match reply {
        Ok(()) => direct::Close::Released,
        Err(error) if error.raw_os_error() == Some(EINTR) => direct::Close::Interrupted,
        Err(error) => direct::Close::Failed(error),
    }
}
