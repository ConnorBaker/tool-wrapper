//! Resolve the stable /proc/self/exe entry through the Unix readlink contract.

use crate::command_runtime::nul_free;
use crate::command_words;
use crate::path_coordinates::{name_bytes, parent_bytes, rooted};
use crate::unix_path::prefix;
use std::{
    fs, io,
    path::{Path, PathBuf},
};
use vstd::prelude::*;

use crate::std_command::errno;
use crate::std_path::path_bytes;

verus! {
    #[verus::trusted]
    pub type Lookup<E> = (Seq<u8>, usize, Result<Seq<u8>, E>);

    #[verus::trusted]
    spec fn filled<E>(read: Lookup<E>) -> bool {
        read.2 matches Ok(bytes) && bytes.len() == read.1
    }

    #[verus::trusted]
    pub closed spec fn ordered<E>(log: Seq<Lookup<E>>, path: Seq<u8>, target:Seq<u8>) -> bool {
        &&& (log.len() > 0 ==> log[0].1 >= 256)
        &&& forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).0 == path
        &&& forall|i: int| 0 <= i < log.len() ==> match (#[trigger] log[i]).2 {
            Ok(bytes) => bytes == target.take(if log[i].1 <= target.len() { log[i].1 as int } else { target.len() as int }),
            Err(_) => true,
        }
        &&& forall|i: int| 0 <= i < log.len() - 1 ==>
            filled(#[trigger] log[i]) && log[i].1 < log[i + 1].1
    }

    #[verus::trusted]
    pub open spec fn resolution<E>(log: Seq<Lookup<E>>, path: Seq<u8>, target: Seq<u8>, result: Result<Seq<u8>, E>) -> bool {
        &&& log.len() > 0 && ordered(log,path,target)
        &&& log.last().2 == result
        &&& match result {
            Ok(bytes) => bytes == target && bytes.len() < log.last().1,
            Err(_) => true,
        }
    }
}

verus! {
    // One stable procfs query, including retry buffers and the terminal reply.
    #[verus::trusted]
    pub uninterp spec fn observation(result: Result<PathBuf,io::Error>) -> Seq<Lookup<i32>>;

    // This target is stable within the entry being checked.
    #[verus::trusted]
    pub uninterp spec fn target() -> Seq<u8>;

    #[verus::trusted]
    pub open spec fn witnessed(result: Result<PathBuf,io::Error>) -> bool {
        let log = observation(result);
        match result {
            Ok(path) => resolution(log,b"/proc/self/exe"@,target(),Ok(path_bytes(&path))),
            Err(error) => errno(&error) matches Some(e) && resolution(log,b"/proc/self/exe"@,target(),Err(e)),
        }
    }

    pub(super) open spec fn reply(result: Result<PathBuf,i32>) -> Result<Seq<u8>,i32> {
        match result { Ok(path) => Ok(path_bytes(&path)), Err(e) => Err(e) }
    }

    #[verus::trusted]
    pub uninterp spec fn procfs_operand<P>(path:P) -> bool;

    #[verus::trusted]
    #[verifier::external_body]
    pub proof fn procfs_spelling(path:&str)
        ensures procfs_operand(path) == (path == "/proc/self/exe"),
    {}

    #[verus::trusted]
    pub assume_specification<P:AsRef<Path>>[fs::read_link::<P>](path:P) -> (r: Result<PathBuf,io::Error>)
        requires procfs_operand(path),
        ensures witnessed(r);

    pub(super) fn read_installed() -> (r: (Result<PathBuf,i32>, Ghost<Seq<Lookup<i32>>>))
        ensures resolution(r.1@,b"/proc/self/exe"@,target(),reply(r.0)),
    {
        let result = crate::entry::executable();
        let seen = Ghost(observation(result));
        let reply = match result {
            Ok(path) => Ok(path),
            Err(error) => Err(error.raw_os_error().unwrap()),
        };
        (reply,seen)
    }

    // Derive the adjacent basename and directory from the same Unix bytes
    // as the library entry. A lookup can succeed without a filename.
    pub(super) open spec fn vendor_at(path:Seq<u8>) -> Seq<u8> {
        prefix(parent_bytes(path).unwrap()).push(b'.') + name_bytes(path).unwrap() + b"-wrapped"@
    }

    pub(super) proof fn resolved(path:Seq<u8>)
        requires rooted(path), nul_free(path), name_bytes(path) is Some,
        ensures nul_free(name_bytes(path).unwrap()), nul_free(vendor_at(path)),
            vendor_at(path).contains(b'/'),
            command_words::vendor_path(command_words::tool_directory(path),name_bytes(path).unwrap()) == vendor_at(path),
    {
        crate::path_coordinates::named_parent(path);
        let dir=prefix(command_words::tool_directory(path));
        let name=name_bytes(path).unwrap();
        let program=vendor_at(path);
        reveal_byteslit(b"-wrapped");
        assert(command_words::WRAPPED@ =~= b"-wrapped"@);
        assert(program[0]==b'/');
        assert forall|i:int| 0<=i<program.len() implies #[trigger] program[i]!=0u8 by {
            if i<command_words::tool_directory(path).len() { assert(program[i]==command_words::tool_directory(path)[i]); }
            else if i<dir.len() { assert(program[i]==b'/'); }
            else if i==dir.len() { assert(program[i]==b'.'); }
            else if i<dir.len()+1+name.len() { assert(program[i]==name[i-dir.len()-1]); }
            else { assert(program[i]==b"-wrapped"@[i-dir.len()-1-name.len()]); }
        }
    }
}
