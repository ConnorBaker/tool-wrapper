//! Resolve the stable /proc/self/exe entry through the pinned Unix readlink loop.

use vstd::prelude::*;

verus! {
    type Lookup<E> = (Seq<u8>, usize, Result<Vec<u8>, E>);

    spec fn filled<E>(read: Lookup<E>) -> bool {
        read.2 matches Ok(bytes) && bytes@.len() == read.1
    }

    spec fn ordered<E>(log: Seq<Lookup<E>>, path: Seq<u8>) -> bool {
        &&& (log.len() > 0 ==> log[0].1 >= 256)
        &&& forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).0 == path
        &&& forall|i: int| 0 <= i < log.len() - 1 ==>
            filled(#[trigger] log[i]) && log[i].1 < log[i + 1].1
    }

    closed spec fn resolution<E>(log: Seq<Lookup<E>>, path: Seq<u8>, target: Seq<u8>, result: Result<Vec<u8>, E>) -> bool {
        &&& log.len() > 0 && ordered(log,path)
        &&& log.last().2 == result
        &&& match result {
            Ok(bytes) => bytes@ == target && bytes.len() < log.last().1,
            Err(_) => true,
        }
    }
}

proof_trait! {
    trait Link {
        spec {
            spec fn log(&self) -> Seq<Lookup<Self::Error>>;
            spec fn target(&self) -> Seq<u8>;
        }
        type Error;
        // On return, Vec provides a capacity at least as large as requested.
        fn capacity(&self, min: usize) -> (capacity: usize) {
            ensures capacity >= min,
        }
        fn grow(&self, capacity: usize, more: usize) -> (next: usize) {
            requires more > 0,
            ensures next >= capacity + more,
        }
        fn read_link(&mut self, path: &[u8], capacity: usize) -> (reply: Result<Vec<u8>, Self::Error>) {
            requires capacity > 0,
            ensures final(self).target() == old(self).target(),
                final(self).log() == old(self).log().push((path@, capacity, reply)),
                reply matches Ok(bytes) ==> bytes@ == old(self).target().take(
                    if capacity <= old(self).target().len() { capacity as int } else { old(self).target().len() as int }
                ),
        }
    }
}

#[verus_spec(result =>
    requires old(io).log().len() == 0,
    ensures resolution(final(io).log(), p@, old(io).target(), result),
)]
fn read_link<I: Link>(io: &mut I, p: &[u8]) -> Result<Vec<u8>, I::Error> {
    let mut capacity = include!(concat!(env!("RUST_EXEC_TAIL"), "/link_capacity.rs"));
    #[verus_spec(
        invariant io.target() == old(io).target(), capacity >= 256, ordered(io.log(),p@),
            io.log().len() > 0 ==> filled(io.log().last()) && io.log().last().1 < capacity,
        decreases if capacity <= io.target().len() { io.target().len() + 1 - capacity } else { 0 },
    )]
    loop {
        proof_decl! { let ghost before = io.log(); }
        let reply = include!(concat!(env!("RUST_EXEC_TAIL"), "/link_read.rs"));
        proof! {
            assert(io.log().drop_last() =~= before);
            assert forall|i: int| 0 <= i < io.log().len() - 1 implies
                filled(#[trigger] io.log()[i]) && io.log()[i].1 < io.log()[i + 1].1 by {
                if i + 1 < before.len() {
                    assert(io.log()[i] == before[i] && io.log()[i+1] == before[i+1]);
                } else {
                    assert(io.log()[i] == before.last() && io.log()[i+1] == io.log().last());
                }
            }
        }
        let buf = reply?;
        let buf_read = buf.len();
        if include!(concat!(env!("RUST_EXEC_TAIL"), "/link_complete.rs")) {
            proof! { assert(buf@ =~= io.target()); }
            include!(concat!(env!("RUST_EXEC_TAIL"), "/link_return.rs"));
        }
        proof! { assert(capacity <= io.target().len()); }
        capacity = include!(concat!(env!("RUST_EXEC_TAIL"), "/link_grow.rs"));
    }
}

#[verus_spec(result =>
    requires old(io).log().len() == 0,
    ensures resolution(final(io).log(), (b"/proc/self/exe")@, old(io).target(), result),
)]
fn installed_executable<I: Link>(io: &mut I) -> Result<Vec<u8>, I::Error> {
    read_link(
        io,
        include!(concat!(env!("RUST_EXEC_TAIL"), "/self_exe.rs")),
    )
}
