//! Linux getcwd syscalls and pinned libc return paths for Rust's supplied buffer.

use crate::native_commit::{Abi, musl_return};
use crate::native_pipes::gnu_return;
use crate::path_coordinates::clean_root;
use vstd::{prelude::*, slice::slice_subrange};

#[path = "public_files_ancestors.rs"]
mod ancestors;

macro_rules! pinned {
    ($fragment:literal) => {
        include!(concat!(env!("PUBLIC_FILES"), "/", $fragment, ".rs"))
    };
}

verus! {

#[derive(Clone, Copy)]
pub(super) enum Libc { Gnu(Abi), Musl(Abi) }

pub(super) struct Raw {
    pub(super) word: i64,
    pub(super) initialized: Vec<u8>,
}

type Bytes = Seq<u8>;

pub(super) enum Observation {
    Syscall(u32, usize, i64, Bytes),
    Walk(usize, Result<Bytes,i32>),
}

pub(super) open spec fn c_string(bytes: Bytes) -> bool {
    bytes.len() > 0 && bytes.last() == 0 && !bytes.drop_last().contains(0)
}

pub(super) open spec fn c_path(bytes: Bytes, capacity: usize) -> bool {
    c_string(bytes) && 2 <= bytes.len() <= capacity && bytes[0] == b'/'
        && clean_root(bytes.drop_last())
}

pub(super) open spec fn answer(result: Result<Vec<u8>,i32>) -> Result<Bytes,i32> {
    match result { Ok(bytes) => Ok(bytes@), Err(errno) => Err(errno) }
}

pub(super) open spec fn opcode(libc: Libc) -> u32 {
    match libc {
        Libc::Gnu(Abi::Arm) | Libc::Musl(Abi::Arm) => 17,
        Libc::Gnu(Abi::X86) | Libc::Musl(Abi::X86) => 79,
    }
}

pub(super) trait CwdKernel {
    spec fn libc(&self) -> Libc;
    spec fn range_errors_left(&self) -> nat;
    spec fn observations(&self) -> Seq<Observation>;

    fn target(&self) -> (target: Libc) ensures target == self.libc();

    fn allocate(&self, requested: usize) -> (capacity: usize)
        requires requested == 512,
        ensures capacity >= requested;

    fn grow(&self, capacity: usize, needed: usize) -> (next: usize)
        requires capacity < usize::MAX, needed == 1,
        ensures next > capacity;

    // Linux writes the reported number of bytes into the original live
    // buffer. On error the adapter does not read any bytes it may have written.
    fn raw(&mut self, nr: u32, capacity: usize) -> (reply: Raw)
        requires nr == opcode(old(self).libc()), capacity >= 512,
        ensures
            final(self).libc() == old(self).libc(),
            final(self).observations() == old(self).observations().push(
                Observation::Syscall(nr,capacity,reply.word,reply.initialized@)),
            -4095 <= reply.word <= i32::MAX,
            reply.word >= 0 ==> reply.initialized@.len() == reply.word <= capacity,
            reply.word > 0 ==> c_string(reply.initialized@),
            0 < reply.word && reply.initialized@[0] == b'/' ==> c_path(reply.initialized@,capacity),
            final(self).range_errors_left() <= old(self).range_errors_left(),
            reply.word == -34 ==> final(self).range_errors_left() < old(self).range_errors_left()
                && capacity < usize::MAX;

    // The pinned generic GNU walker supplies an initialized suffix of the
    // caller allocation. Its path components come from native namespace
    // observations to the sampled root; the walk can fail before selection.
    fn walk(&mut self, capacity: usize) -> (reply: Result<Vec<u8>,i32>)
        requires capacity >= 512,
        ensures
            final(self).libc() == old(self).libc(),
            final(self).observations() == old(self).observations().push(Observation::Walk(capacity,answer(reply))),
            reply matches Ok(suffix) ==> c_path(suffix@,capacity),
            final(self).range_errors_left() <= old(self).range_errors_left(),
            reply == Err(34) ==> final(self).range_errors_left() < old(self).range_errors_left()
                && capacity < usize::MAX;
}

pub(super) open spec fn resolved(
    libc: Libc, capacity: usize, added: Seq<Observation>, report: Result<Bytes,i32>,
) -> bool {
    &&& added.len() >= 1
    &&& match added[0] {
        Observation::Syscall(nr, count, word, data) => {
            &&& nr == opcode(libc) && count == capacity
            &&& if word > 0 && data[0] == b'/' {
                added.len() == 1 && report == Ok(data.drop_last())
            } else if libc is Gnu && (word >= 0 || word == -36) {
                added.len() == 2 && match added[1] {
                    Observation::Walk(walk_capacity,reply) => walk_capacity == capacity &&
                        report == match reply { Ok(bytes) => Ok(bytes.drop_last()), Err(e) => Err(e) },
                    _ => false,
                }
            } else {
                added.len() == 1 && report == Err(if word >= 0 { 2i32 } else { (-word) as i32 })
            }
        },
        _ => false,
    }
}

fn remove_nul(mut bytes: Vec<u8>) -> (path: Vec<u8>)
    requires c_string(bytes@),
    ensures path@ == bytes@.drop_last(),
{
    pinned!("cwd-strip-nul")
}

fn fall_back<K: CwdKernel>(io: &mut K, capacity: usize) -> (reply: Result<Vec<u8>,i32>)
    requires capacity >= 512,
    ensures final(io).libc() == old(io).libc(),
        old(io).observations().is_prefix_of(final(io).observations()),
        final(io).observations().len() == old(io).observations().len() + 1,
        final(io).range_errors_left() <= old(io).range_errors_left(),
        reply == Err(34) ==> final(io).range_errors_left() < old(io).range_errors_left()
            && capacity < usize::MAX,
        match final(io).observations().last() {
            Observation::Walk(size,raw) => size == capacity && match (raw,reply) {
                (Ok(suffix), Ok(path)) => c_path(suffix,capacity) && path@ == suffix.drop_last(),
                (Err(errno), Err(report)) => errno == report,
                _ => false,
            },
            _ => false,
        },
{
    let suffix = io.walk(capacity)?;
    let used = pinned!("cwd-walk-used");
    let mut buffer = Vec::new();
    pinned!("cwd-walk-move");
    Ok(remove_nul(buffer))
}

pub(super) fn getcwd<K: CwdKernel>(io: &mut K, capacity: usize) -> (reply: Result<Vec<u8>,i32>)
    requires capacity >= 512,
    ensures final(io).libc() == old(io).libc(),
        old(io).observations().is_prefix_of(final(io).observations()),
        resolved(old(io).libc(),capacity,final(io).observations().skip(old(io).observations().len() as int),answer(reply)),
        reply matches Ok(path) ==> path.len() < capacity && !path@.contains(0) && clean_root(path@),
        reply == Err(34) ==> final(io).range_errors_left() < old(io).range_errors_left() && capacity < usize::MAX,
{
    let target = io.target();
    let nr = match target {
        Libc::Gnu(Abi::Arm) | Libc::Musl(Abi::Arm) => pinned!("cwd-arm-number"),
        Libc::Gnu(Abi::X86) | Libc::Musl(Abi::X86) => pinned!("cwd-x86-number"),
    };
    let ghost before = io.observations();
    let raw = io.raw(nr, capacity);
    let ghost sample = Observation::Syscall(nr,capacity,raw.word,raw.initialized@);
    let ghost syscall = before.push(sample);
    assert(io.observations() =~= syscall);
    let inherited = match target {
        Libc::Gnu(_) => gnu_return(raw.word),
        Libc::Musl(_) => musl_return(raw.word),
    };
    let (retval,error) = inherited;
    let path = raw.initialized;
    // For a positive reply the count includes the NUL, so the first byte is initialized.
    let result = match target {
        Libc::Gnu(_) => pinned!("cwd-gnu"),
        Libc::Musl(_) => pinned!("cwd-musl"),
    };
    assert(syscall.is_prefix_of(io.observations()));
    let ghost head = io.observations().take(syscall.len() as int);
    let ghost index = before.len() as int;
    assert(head =~= syscall);
    assert(syscall.len() == index + 1);
    assert(syscall[index] == sample);
    assert(head[index] == syscall[index]);
    assert(head[index] == io.observations()[index]);
    assert(io.observations().skip(before.len() as int)[0] == sample);
    result
}

}
