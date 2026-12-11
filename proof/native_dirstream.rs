//! Directory stream ownership for the source-bound Linux remove_dir_all frame.

use crate::inheritance::{Descriptor, DescriptorTable};
use vstd::prelude::*;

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

} // verus!
