//! Resolve the stable /proc/self/exe entry through the Unix readlink contract.

use crate::command_runtime::nul_free;
use crate::command_words::{self, Location};
use crate::path_coordinates::{name_bytes, parent_bytes, rooted};
use crate::unix_path::prefix;
use vstd::prelude::*;

verus! {
    pub(super) type Lookup<E> = (Seq<u8>, usize, Result<Vec<u8>, E>);

    spec fn filled<E>(read: Lookup<E>) -> bool {
        read.2 matches Ok(bytes) && bytes@.len() == read.1
    }

    pub(super) closed spec fn ordered<E>(log: Seq<Lookup<E>>, path: Seq<u8>, target:Seq<u8>) -> bool {
        &&& (log.len() > 0 ==> log[0].1 >= 256)
        &&& forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).0 == path
        &&& forall|i: int| 0 <= i < log.len() ==> match (#[trigger] log[i]).2 {
            Ok(bytes) => bytes@ == target.take(if log[i].1 <= target.len() { log[i].1 as int } else { target.len() as int }),
            Err(_) => true,
        }
        &&& forall|i: int| 0 <= i < log.len() - 1 ==>
            filled(#[trigger] log[i]) && log[i].1 < log[i + 1].1
    }

    pub(super) open spec fn resolution<E>(log: Seq<Lookup<E>>, path: Seq<u8>, target: Seq<u8>, result: Result<Vec<u8>, E>) -> bool {
        &&& log.len() > 0 && ordered(log,path,target)
        &&& log.last().2 == result
        &&& match result {
            Ok(bytes) => bytes@ == target && bytes.len() < log.last().1,
            Err(_) => true,
        }
    }
}

proof_trait! {
    pub(super) trait Link {
        spec {
            type Frame;
            spec fn frame(&self) -> Self::Frame;
            spec fn address(&self) -> Seq<u8>;
            spec fn log(&self) -> Seq<Lookup<Self::Error>>;
            spec fn target(&self) -> Seq<u8>;
            spec fn ready(&self) -> bool;
            spec fn observed_error(&self, error: Self::Error) -> bool;
        }
        type Error;
        fn read_link(&mut self, path: &[u8]) -> (reply: Result<Vec<u8>, Self::Error>) {
            requires path@ == old(self).address(), old(self).ready(), old(self).log().len() == 0,
                old(self).target().len() < isize::MAX,
            ensures final(self).ready(), final(self).frame() == old(self).frame(),
                resolution(final(self).log(),path@,old(self).target(),reply),
                reply matches Err(e) ==> final(self).observed_error(e),
        }
    }
}

#[verus_spec(result =>
    requires old(io).log().len() == 0, old(io).address() == (b"/proc/self/exe")@, old(io).ready(),
        old(io).target().len() < isize::MAX,
    ensures resolution(final(io).log(), (b"/proc/self/exe")@, old(io).target(), result),
        final(io).log().len() > 0, final(io).log().last().2 == result, final(io).frame() == old(io).frame(),
        result matches Ok(path) ==> path@ == old(io).target(),
        final(io).ready(), result matches Err(e) ==> final(io).observed_error(e),
)]
pub(super) fn installed_executable<I: Link>(io: &mut I) -> Result<Vec<u8>, I::Error> {
    io.read_link(b"/proc/self/exe")
}

verus! {
    // Derive the adjacent basename and directory from the same Unix bytes
    // as the library entry. A lookup can succeed without a filename.
    pub(super) open spec fn vendor_at(path:Seq<u8>) -> Seq<u8> {
        prefix(parent_bytes(path).unwrap()).push(b'.') + name_bytes(path).unwrap() + b"-wrapped"@
    }

    pub(super) proof fn resolved(path:Vec<u8>)
        requires rooted(path@), nul_free(path@), path.name() is Some,
        ensures nul_free(path.name().unwrap()), nul_free(vendor_at(path@)),
            vendor_at(path@).contains(b'/'),
            command_words::vendor_path(path.base(),path.name().unwrap()) == vendor_at(path@),
    {
        crate::path_coordinates::named_parent(path@);
        let dir=prefix(path.base());
        let name=path.name().unwrap();
        let program=vendor_at(path@);
        reveal_byteslit(b"-wrapped");
        assert(command_words::WRAPPED@ =~= b"-wrapped"@);
        assert(program[0]==b'/');
        assert forall|i:int| 0<=i<program.len() implies #[trigger] program[i]!=0u8 by {
            if i<path.base().len() { assert(program[i]==path.base()[i]); }
            else if i<dir.len() { assert(program[i]==b'/'); }
            else if i==dir.len() { assert(program[i]==b'.'); }
            else if i<dir.len()+1+name.len() { assert(program[i]==name[i-dir.len()-1]); }
            else { assert(program[i]==b"-wrapped"@[i-dir.len()-1-name.len()]); }
        }
    }
}
