//! Linux getcwd syscalls and pinned libc return paths for Rust's supplied buffer.

use crate::native_commit::{Abi, musl_return};
use crate::native_pipes::gnu_return;
use crate::path_coordinates::clean_root;
use ancestors::{Event, Hop, Native, reached, rejected, walk};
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
    Walk(usize, Result<Bytes,i32>, Seq<Event>, Seq<Hop>),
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

pub(super) trait CwdKernel: Native {
    spec fn libc() -> Libc;

    fn target(&self) -> (target: Libc) ensures target == Self::libc();

    fn allocate(&self, requested: usize) -> (capacity: usize)
        requires requested == 512,
        ensures requested <= capacity <= isize::MAX as usize;

    fn grow(&self, capacity: usize, needed: usize) -> (next: usize)
        requires capacity <= isize::MAX as usize, needed == 1,
        ensures capacity < next <= isize::MAX as usize;

    // Linux writes the reported number of bytes into the original live
    // buffer. On error the adapter does not read any bytes it may have written.
    fn raw(&mut self, nr: u32, capacity: usize) -> (reply: Raw)
        requires nr == opcode(Self::libc()), 512 <= capacity <= isize::MAX as usize,
        ensures
            final(self).live() == old(self).live(),
            -4095 <= reply.word <= i32::MAX,
            reply.word >= 0 ==> reply.initialized@.len() == reply.word <= capacity,
            reply.word > 0 ==> c_string(reply.initialized@),
            0 < reply.word && reply.initialized@[0] == b'/' ==> c_path(reply.initialized@,capacity);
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
                    Observation::Walk(walk_capacity,reply,events,hops) => walk_capacity == capacity &&
                        match reply {
                            Ok(bytes) => reached(events,hops,bytes) && report == Ok(bytes.drop_last()),
                            Err(e) => rejected(events,hops,e,capacity) && report == Err(e),
                        },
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

fn fall_back<K: CwdKernel>(io: &mut K, capacity: usize)
    -> (report:(Result<Vec<u8>,i32>,Ghost<Option<Observation>>))
    requires capacity >= 512,
    ensures final(io).live() == old(io).live(),
        report.1@ matches Some(Observation::Walk(size,raw,events,hops)) && size == capacity &&
            match (raw,report.0) {
                (Ok(suffix), Ok(path)) => c_path(suffix,capacity) &&
                    reached(events,hops,suffix) && path@ == suffix.drop_last(),
                (Err(errno), Err(projected)) => rejected(events,hops,errno,capacity) && errno == projected,
                _ => false,
            },
{
    let ghost before = io.events();
    let (reply, receipt) = walk(io,capacity);
    let ghost observed = Some(Observation::Walk(
        capacity, answer(reply), io.events().skip(before.len() as int), receipt@
    ));
    let suffix = match reply {
        Ok(bytes) => bytes,
        Err(errno) => return (Err(errno),Ghost(observed)),
    };
    let used = pinned!("cwd-walk-used");
    let mut buffer = Vec::new();
    pinned!("cwd-walk-move");
    (Ok(remove_nul(buffer)),Ghost(observed))
}

pub(super) fn getcwd<K: CwdKernel>(io: &mut K, capacity: usize)
    -> (report:(Result<Vec<u8>,i32>,Ghost<Seq<Observation>>))
    requires 512 <= capacity <= isize::MAX as usize,
    ensures resolved(K::libc(),capacity,report.1@,answer(report.0)),
        final(io).live() == old(io).live(),
        report.0 matches Ok(path) ==> path.len() < capacity && !path@.contains(0) && clean_root(path@),
{
    let target = io.target();
    let nr = match target {
        Libc::Gnu(Abi::Arm) | Libc::Musl(Abi::Arm) => pinned!("cwd-arm-number"),
        Libc::Gnu(Abi::X86) | Libc::Musl(Abi::X86) => pinned!("cwd-x86-number"),
    };
    let raw = io.raw(nr, capacity);
    let ghost sample = Observation::Syscall(nr,capacity,raw.word,raw.initialized@);
    let inherited = match target {
        Libc::Gnu(_) => gnu_return(raw.word),
        Libc::Musl(_) => musl_return(raw.word),
    };
    let (retval,error) = inherited;
    let path = raw.initialized;
    // A positive reply counts the NUL, so the first byte is initialized.
    let no_fallback = Ghost(None::<Observation>);
    let (result, observed) = match target {
        Libc::Gnu(_) => pinned!("cwd-gnu"),
        Libc::Musl(_) => (pinned!("cwd-musl"),Ghost(None::<Observation>)),
    };
    (result, Ghost(match observed@ {
        Some(fallback) => seq![sample, fallback],
        None => seq![sample],
    }))
}

}
