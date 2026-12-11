//! Directory stream ownership for the source-bound Linux remove_dir_all frame.

use crate::inheritance::{Descriptor, DescriptorTable};
use crate::native_commit::{
    self, Abi, Call, Observations, OpenRequest, extend, fd_reply, finished, interrupted,
    musl_return,
};
use crate::native_directory::{self, Physical};
use crate::native_fcntl::Target;
use crate::native_pipes::gnu_return;
use crate::native_unlink::{self, Entries, Name};
use crate::prepare::component;
use vstd::prelude::*;

#[path = "native_dirstream_close.rs"]
#[verus_verify]
pub(super) mod release;

verus! {

pub(super) const EINTR: i32 = 4;

enum Action {
    CloseRaw(u32),
    CloseStream(u32),
    Remove(Option<u32>, Seq<u8>),
}

spec fn preserves_live(actions: Seq<Action>, table: DescriptorTable) -> bool {
    forall|i: int| 0 <= i < actions.len() ==> match #[trigger] actions[i] {
        Action::CloseRaw(fd) | Action::CloseStream(fd) => !table.contains_key(fd),
        Action::Remove(_, _) => true,
    }
}

#[derive(PartialEq, Eq)]
enum Outcome {
    Return(Result<(), i32>),
    Panic(i32),
}

struct Frame {
    actions: Ghost<Seq<Action>>,
    result: Outcome,
    table: Ghost<DescriptorTable>,
}

fn adopt(dir_fd: u32, ptr: Result<(), i32>) -> (r: Result<u32, i32>)
    ensures r == match ptr { Ok(()) => Ok(dir_fd), Err(e) => Err(e) },
{
    let into_raw_fd = |fd: u32| -> (out: u32) ensures out == fd { fd };
    include!(concat!(env!("NATIVE_DIRSTREAM"), "/adopt.rs"))
}

pub(super) fn close_continues(r: i32, errno: i32) -> (yes: bool)
    ensures yes == (r == 0 || errno == EINTR),
{ include!(concat!(env!("NATIVE_DIRSTREAM"), "/close.rs")) }

fn copy_bytes(bytes: &[u8]) -> (out: Vec<u8>)
    ensures out@ == bytes@,
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), out@ == bytes@.take(i as int),
        decreases bytes.len() - i,
    {
        out.push(bytes[i]);
        i += 1;
    }
    assert(bytes@.take(bytes@.len() as int) =~= bytes@);
    out
}

fn own_name(bytes: &[u8]) -> (owned: Vec<u8>)
    requires bytes@.len() > 0, bytes@.last() == 0,
    ensures owned@ == bytes@, owned@.last() == 0,
{ include!(concat!(env!("NATIVE_DIRSTREAM"), "/name.rs")) }

// Composition with scratch_remove uses its distinction between iterator
// exhaustion and failure. The loop body owns its entry's extra Arc only for
// that iteration. The lexical ReadDir scope ends on either exit of the loop.
// The no-owner branch has already selected its open error or fall-back unlink
// reply. The final removal reply includes the native ignore_notfound policy.
fn frame(
    parent: Option<u32>, path: Ghost<Seq<u8>>, initial: Ghost<DescriptorTable>,
    open: Result<u32, Result<(), i32>>, description: Ghost<Descriptor>,
    admission: Result<(), i32>, scan: Result<(), i32>, children: Ghost<Seq<Action>>,
    close_status: i32, close_errno: i32, removal: Result<(), i32>,
) -> (r: Frame)
    requires
        parent matches Some(p) ==> initial@.contains_key(p),
        open matches Ok(fd) ==> fd <= i32::MAX && !initial@.contains_key(fd)
            && preserves_live(children@, initial@.insert(fd, description@)),
    ensures
        r.table@ == initial@,
        preserves_live(r.actions@, initial@),
        match open {
            Err(reply) => r.actions@ == Seq::<Action>::empty() && r.result == Outcome::Return(reply),
            Ok(fd) => match admission {
                Err(e) => r.actions@ == seq![Action::CloseRaw(fd)]
                    && r.result == Outcome::Return(Err(e)),
                Ok(()) => {
                    let closed = children@.push(Action::CloseStream(fd));
                    if close_status != 0 && close_errno != EINTR {
                        r.actions@ == closed && r.result == Outcome::Panic(close_errno)
                    } else {
                        match scan {
                            Err(e) => r.actions@ == closed && r.result == Outcome::Return(Err(e)),
                            Ok(()) => r.actions@ == closed.push(Action::Remove(parent, path@))
                                && r.result == Outcome::Return(removal),
                        }
                    }
                },
            },
        },
{
    let fd = match open {
        Ok(fd) => fd,
        Err(reply) => return Frame { actions: Ghost(Seq::empty()),
            result: Outcome::Return(reply), table: initial },
    };
    let ghost with_directory = initial@.insert(fd, description@);
    assert(with_directory.remove(fd) =~= initial@);
    let fd = match adopt(fd, admission) {
        Ok(fd) => fd,
        Err(error) => {
            let ghost closed = seq![Action::CloseRaw(fd)];
            return Frame { actions: Ghost(closed), result: Outcome::Return(Err(error)),
                table: Ghost(with_directory.remove(fd)) };
        }
    };

    let table = crate::native_arc::release_serial_owner(fd, Ghost(with_directory));
    let ghost closed = children@.push(Action::CloseStream(fd));
    assert(preserves_live(closed, initial@)) by {
        assert forall|i: int| 0 <= i < closed.len() implies match #[trigger] closed[i] {
            Action::CloseRaw(slot) | Action::CloseStream(slot) => !initial@.contains_key(slot),
            Action::Remove(_, _) => true,
        } by {
            if i < children@.len() {
                assert(closed[i] == children@[i]);
            }
        }
    }
    if !close_continues(close_status, close_errno) {
        return Frame { actions: Ghost(closed), result: Outcome::Panic(close_errno), table };
    }
    match scan {
        Err(e) => Frame { actions: Ghost(closed), result: Outcome::Return(Err(e)), table },
        Ok(()) => {
            let ghost removed = closed.push(Action::Remove(parent, path@));
            assert(preserves_live(removed, initial@));
            Frame { actions: Ghost(removed), result: Outcome::Return(removal), table }
        },
    }
}

pub(super) const AT_FDCWD: i32 = include!(concat!(env!("RUST_SCRATCH"), "/AT_FDCWD.rs"));

// These are the views already exposed by the native unlink kernel. The
// directory object identifies the opened location, including mount context.
// It is independent of the open-file-description identity in DescriptorTable.
pub(super) type Bindings = Map<i32, nat>;
pub(super) type RootLookup = Option<(Seq<u8>, Name)>;

pub(super) open spec fn addressed(
    table: Bindings, parent: Option<i32>, path: Seq<u8>, root: RootLookup,
) -> Option<Name> {
    match parent {
        Some(fd) => if 0 <= fd && table.contains_key(fd) && component(path) {
            Some((table[fd], path))
        } else { None },
        None => match root {
            Some((spelling, key)) if spelling == path => Some(key),
            _ => None,
        },
    }
}

// This is a contract on one returning kernel open, before fdopendir. The
// final component obeys the pinned O_DIRECTORY | O_NOFOLLOW request.
pub(super) open spec fn open_effect(
    before: Bindings, opened: Bindings, entries: Entries,
    parent: Option<i32>, path: Seq<u8>, root: RootLookup, reply: Result<i32, i32>,
) -> bool {
    match reply {
        Err(_) => opened == before,
        Ok(fd) => match addressed(before, parent, path, root) {
            Some(key) => 0 <= fd && !before.contains_key(fd)
                && entries.contains_key(key) && opened == before.insert(fd, entries[key]),
            None => false,
        },
    }
}

fn enclosing_slot(parent_fd: Option<i32>) -> (fd: i32)
    ensures fd == parent_fd.unwrap_or(AT_FDCWD),
{ include!(concat!(env!("NATIVE_DIRSTREAM"), "/base.rs")) }

pub(super) struct LiveDirectory {
    pub fd: i32,
    pub parent: Option<i32>,
    pub path: Ghost<Seq<u8>>,
    pub entry: Ghost<Name>,
    pub object: Ghost<nat>,
}

impl LiveDirectory {
    pub(super) open spec fn live(self, table: Bindings) -> bool {
        table.contains_key(self.fd) && table[self.fd] == self.object@
    }

    pub(super) open spec fn anchored(self, table: Bindings, root: RootLookup) -> bool {
        self.parent != Some(self.fd)
            && addressed(table, self.parent, self.path@, root) == Some(self.entry@)
    }

    pub(super) fn admit(
        parent: Option<i32>, path: Ghost<Seq<u8>>, root: Ghost<RootLookup>,
        entries: Ghost<Entries>, before: Ghost<Bindings>, opened: Ghost<Bindings>,
        reply: Result<i32, i32>, admission: Result<(), i32>,
    ) -> (out: (Result<Self, i32>, Ghost<Bindings>))
        requires open_effect(before@, opened@, entries@, parent, path@, root@, reply),
        ensures
            match reply {
                Err(e) => out.0 == Err(e) && out.1@ == before@,
                Ok(fd) => match admission {
                    Err(e) => out.0 == Err(e) && out.1@ == before@,
                    Ok(()) => {
                        &&& out.0 matches Ok(dir)
                        &&& dir.fd == fd && dir.parent == parent && dir.path@ == path@
                        &&& Some(dir.entry@) == addressed(before@, parent, path@, root@)
                        &&& dir.object@ == entries@[dir.entry@]
                        &&& dir.live(out.1@) && out.1@ == opened@
                        &&& dir.anchored(out.1@, root@)
                    },
                },
            },
    {
        let fd = match reply { Ok(fd) => fd, Err(error) => return (Err(error), before) };
        match adopt(fd as u32, admission) {
            Err(error) => {
                let ghost retired = opened@.remove(fd);
                assert(retired =~= before@);
                (Err(error), Ghost(retired))
            },
            Ok(adopted) => {
                let ghost key = addressed(before@, parent, path@, root@).unwrap();
                (Ok(Self { fd: adopted as i32, parent, path,
                    entry: Ghost(key), object: Ghost(entries@[key]) }), opened)
            },
        }
    }

    // The readdir observation comes from this stream and contains the
    // original d_name terminator. The returned copy can outlive the refill.
    pub(super) fn child_operand(
        &self, before: Ghost<Bindings>, observed: Ghost<(i32, Seq<u8>)>, raw: &[u8],
    ) -> (out: (i32, Vec<u8>, Ghost<Name>))
        requires self.live(before@), 0 <= self.fd, observed@ == (self.fd, raw@),
            raw@.len() > 0, raw@.last() == 0, component(raw@.drop_last()),
        ensures out.0 == self.fd, out.1@ == observed@.1, out.1@.last() == 0,
            out.2@ == (self.object@, out.1@.drop_last()),
            addressed(before@, Some(out.0), out.1@.drop_last(), None) == Some(out.2@),
    {
        let owned = own_name(raw);
        (self.fd, owned, Ghost((self.object@, raw@.drop_last())))
    }

    // The sampled close has the Linux removal effect on this live slot.
    // A source-bound close result and exhaustion together license rmdir.
    pub(super) fn retire(
        self, before: Ghost<Bindings>, closed: Ghost<Bindings>,
        root: Ghost<RootLookup>, exhausted: bool, raw: i32, errno: i32,
    ) -> (out: (bool, Ghost<Option<(i32, Seq<u8>, Name)>>))
        requires self.live(before@), closed@ == before@.remove(self.fd),
            self.anchored(before@, root@),
        ensures
            !closed@.contains_key(self.fd),
            self.anchored(closed@, root@),
            out.0 == (raw == 0 || errno == EINTR),
            out.1@ == if out.0 && exhausted {
                let base = self.parent.unwrap_or(AT_FDCWD);
                Some((base, self.path@, self.entry@))
            } else { None },
    {
        // The actual raw parent value is the saved request, including CWD
        // for the top-level path. Its slot survives the stream release.
        let continued = close_continues(raw, errno);
        if continued && exhausted {
            let base = enclosing_slot(self.parent);
            let ghost removal = Some((base, self.path@, self.entry@));
            (continued, Ghost(removal))
        } else {
            (continued, Ghost(None))
        }
    }
}

// Independent Linux request shape. GNU's LP64 O_LARGEFILE is zero.
pub(super) open spec fn directory_request(
    target: Target, parent: Option<i32>, path: Seq<u8>,
) -> Call {
    let opcode = if target.abi() is Arm { 56u32 } else { 257u32 };
    let flags = match target {
        Target::Gnu(Abi::Arm) => 0o2140000u32,
        Target::Gnu(Abi::X86) => 0o2600000u32,
        Target::Musl(Abi::Arm) => 0o2540000u32,
        Target::Musl(Abi::X86) => 0o2700000u32,
    };
    Call::Open(opcode, Some(parent.unwrap_or(AT_FDCWD)), path, flags, 0)
}

pub(super) trait DirectoryScope: Sized {
    spec fn root(self, path: Seq<u8>) -> RootLookup;
    spec fn directories(self) -> Set<nat>;
}

pub(super) trait DirectoryOpen: Observations + native_unlink::Kernel<Scope:DirectoryScope> + Sized {

    fn openat_syscall(&mut self, target: Target, request: OpenRequest<'_>,
        parent: Ghost<Option<i32>>) -> (raw: i64)
        requires
            old(self).returning_context(),
            request.call() == directory_request(target,parent@,request.path@),
            !request.path@.contains(0u8),
        ensures
            -4095 <= raw <= i32::MAX,
            crate::native_commit::retry_attempt(old(self), final(self), request.call(),
                crate::native_commit::fd_word(raw)),
            native_commit::carries_slots(old(self), final(self)),
            native_commit::current_slots(final(self)) == final(self).slots(),
            final(self).returning_context(),
            final(self).allocations() == old(self).allocations(),
            final(self).frame() == old(self).frame(),
            binds_open(old(self),final(self),parent@,request.path@,
                if raw < 0 { Err((-(raw as int)) as i32) } else { Ok(raw as i32) });
}

fn std_cvt(raw: i32, error: i32) -> (r: Result<i32, i32>)
    ensures r == if raw == -1 { Err(error) } else { Ok(raw) },
{ include!(concat!(env!("NATIVE_DIRSTREAM"), "/open-cvt.rs")) }

fn cancellation_check_after(target: Target, raw:i64, enabled:bool, pending:bool)
    -> (r:bool)
    ensures r == (raw == -(EINTR as i64) && enabled && pending),
{
    match target {
        Target::Gnu(_) => include!(concat!(env!("NATIVE_DIRSTREAM"), "/gnu-cancel.rs")),
        Target::Musl(_) => include!(concat!(env!("NATIVE_DIRSTREAM"), "/musl-cancel.rs")),
    }
}

fn absent_variadic_mode() -> u32
    requires false,
{ 0 }

fn libc_request(target: Target, fd: i32, path: &[u8], flag: u32) -> (r: OpenRequest<'_>)
    requires flag == (if target.abi() is Arm { 0o2140000u32 } else { 0o2600000u32 }),
    ensures r.call() == match directory_request(target, None, path@) {
        Call::Open(n, _, p, f, m) => Call::Open(n, Some(fd), p, f, m),
        _ => arbitrary(),
    },
{
    let arm = matches!(target.architecture(), Abi::Arm);
    let opcode = if arm { 56 } else { 257 };
    let tmpfile = if arm { 0o20040000u32 } else { 0o20200000u32 };
    assert(flag & 0o100 == 0 && flag & tmpfile != tmpfile) by (bit_vector)
        requires flag == 0o2140000u32 || flag == 0o2600000u32,
            tmpfile == 0o20040000u32 || tmpfile == 0o20200000u32;
    match target {
        Target::Gnu(_) => {
            let large = 0;
            assert(flag | large == flag) by (bit_vector) requires large == 0u32;
            include!(concat!(env!("NATIVE_DIRSTREAM"), "/gnu-open.rs"))
        },
        Target::Musl(_) => {
            let large = if arm { 0o400000 } else { 0o100000 };
            assert((flag | large) == if arm { 0o2540000u32 } else { 0o2700000u32 })
                by (bit_vector) requires
                    flag == (if arm { 0o2140000u32 } else { 0o2600000u32 }),
                    large == (if arm { 0o400000u32 } else { 0o100000u32 });
            include!(concat!(env!("NATIVE_DIRSTREAM"), "/musl-open.rs"))
        },
    }
}

pub(super) open spec fn binds_open<I:native_unlink::Kernel<Scope:DirectoryScope>>(before:&I, after:&I,
    parent: Option<i32>, path: Seq<u8>, reply: Result<i32,i32>) -> bool
{
    &&& native_directory::opened(before.slots(), after.slots(), before.frame().entries,
        parent, path, before.frame().scope.root(path), reply)
    &&& reply matches Ok(fd) ==>
        before.frame().scope.directories().contains(after.slots()[fd as u32].directory.unwrap())
}

fn try_open<I:DirectoryOpen>(
    io: &mut I, target: Target, base: i32, path: &[u8], flags: u32, parent: Ghost<Option<i32>>,
) -> (r: Result<i32,i32>)
    requires old(io).returning_context(), !path@.contains(0u8),
        base == parent@.unwrap_or(AT_FDCWD),
        flags == (if target.abi() is Arm { 0o2140000u32 } else { 0o2600000u32 }),
    ensures
        crate::native_commit::retry_attempt(old(io),final(io),directory_request(target,parent@,path@),fd_reply(r)),
        binds_open(old(io),final(io),parent@,path@,r),
        native_commit::retains(old(io), final(io)),
        native_commit::current_slots(final(io)) == final(io).slots(),
        final(io).allocations() == old(io).allocations(),
        final(io).frame() == old(io).frame(),
        final(io).returning_context(),
{
    let request = libc_request(target, base, path, flags);
    let raw = io.openat_syscall(target, request, parent);
    // The native port rules out a concurrent cancellation request while
    // allowing the enabled and disabled libc routes.
    let cancels = cancellation_check_after(target, raw, true, false);
    assert(!cancels);
    let (r, errno) = match target {
        Target::Gnu(_) => gnu_return(raw),
        Target::Musl(_) => musl_return(raw),
    };
    std_cvt(r, errno)
}

#[verifier::loop_isolation(false)]
fn retry_open<I:DirectoryOpen>(
    io: &mut I, target: Target, base: i32, path: &[u8], flags: u32, parent: Ghost<Option<i32>>,
) -> (r: Result<i32,i32>)
    requires old(io).returning_context(), !path@.contains(0u8),
        base == parent@.unwrap_or(AT_FDCWD),
        flags == (if target.abi() is Arm { 0o2140000u32 } else { 0o2600000u32 }),
    ensures
        finished(directory_request(target,parent@,path@), old(io).history(), final(io).history(), fd_reply(r)),
        binds_open(old(io),final(io),parent@,path@,r),
        native_commit::retains(old(io), final(io)),
        native_commit::current_slots(final(io)) == final(io).slots(),
        final(io).allocations() == old(io).allocations(),
        final(io).frame() == old(io).frame(),
        final(io).returning_context(),
{
    let ghost start = io.history();
    let ghost call = directory_request(target, parent@, path@);
    include!(concat!(env!("NATIVE_DIRSTREAM"), "/open-retry.rs"))
}

pub(super) fn open_directory<I:DirectoryOpen>(
    io: &mut I, target: Target, parent_fd: Option<i32>, p: &[u8],
) -> (r: Result<i32,i32>)
    requires old(io).returning_context(), !p@.contains(0u8),
    ensures
        finished(directory_request(target,parent_fd,p@), old(io).history(), final(io).history(), fd_reply(r)),
        binds_open(old(io),final(io),parent_fd,p@,r),
        native_commit::retains(old(io), final(io)),
        native_commit::current_slots(final(io)) == final(io).slots(),
        final(io).allocations() == old(io).allocations(),
        final(io).frame() == old(io).frame(),
        final(io).returning_context(),
{
    let captured_parent = Ghost(parent_fd);
    let O_RDONLY: u32 = 0;
    let O_CLOEXEC: u32 = 0o2000000;
    let arm = matches!(target.architecture(), Abi::Arm);
    let O_DIRECTORY: u32 = if arm { 0o40000 } else { 0o200000 };
    let O_NOFOLLOW: u32 = if arm { 0o100000 } else { 0o400000 };
    assert((O_CLOEXEC | O_RDONLY | O_NOFOLLOW | O_DIRECTORY)
        == if arm { 0o2140000u32 } else { 0o2600000u32 })
        by (bit_vector) requires O_CLOEXEC == 0o2000000u32, O_RDONLY == 0u32,
            O_NOFOLLOW == (if arm { 0o100000u32 } else { 0o400000u32 }),
            O_DIRECTORY == (if arm { 0o40000u32 } else { 0o200000u32 });
    include!(concat!(env!("NATIVE_DIRSTREAM"), "/std-open.rs"))
}

} // verus!
