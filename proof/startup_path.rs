//! Resolve the stable /proc/self/exe entry through the pinned Unix readlink loop.

use crate::command_runtime::nul_free;
use crate::command_words::{self, Location};
use vstd::prelude::*;

verus! {
    pub(super) type Lookup<E> = (Seq<u8>, usize, Result<Vec<u8>, E>);

    spec fn filled<E>(read: Lookup<E>) -> bool {
        read.2 matches Ok(bytes) && bytes@.len() == read.1
    }

    spec fn ordered<E>(log: Seq<Lookup<E>>, path: Seq<u8>, target:Seq<u8>) -> bool {
        &&& (log.len() > 0 ==> log[0].1 >= 256)
        &&& forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).0 == path
        &&& forall|i: int| 0 <= i < log.len() ==> match (#[trigger] log[i]).2 {
            Ok(bytes) => bytes@ == target.take(if log[i].1 <= target.len() { log[i].1 as int } else { target.len() as int }),
            Err(_) => true,
        }
        &&& forall|i: int| 0 <= i < log.len() - 1 ==>
            filled(#[trigger] log[i]) && log[i].1 < log[i + 1].1
    }

    pub(super) closed spec fn resolution<E>(log: Seq<Lookup<E>>, path: Seq<u8>, target: Seq<u8>, result: Result<Vec<u8>, E>) -> bool {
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
        // On return, Vec provides a capacity at least as large as requested.
        fn capacity(&self, min: usize) -> (capacity: usize) {
            requires min <= isize::MAX,
            ensures min <= capacity <= isize::MAX,
        }
        fn grow(&self, capacity: usize, more: usize) -> (next: usize) {
            requires more > 0, capacity + more <= isize::MAX,
            ensures capacity + more <= next <= isize::MAX,
        }
        fn read_link(&mut self, path: &[u8], capacity: usize) -> (reply: Result<Vec<u8>, Self::Error>) {
            requires 0 < capacity <= isize::MAX, path@ == old(self).address(), old(self).ready(),
            ensures final(self).target() == old(self).target(),
                final(self).ready(),
                final(self).address() == old(self).address(),
                final(self).frame() == old(self).frame(),
                final(self).log() == old(self).log().push((path@, capacity, reply)),
                reply matches Err(e) ==> final(self).observed_error(e),
                reply matches Ok(bytes) ==> bytes@ == old(self).target().take(
                    if capacity <= old(self).target().len() { capacity as int } else { old(self).target().len() as int }
                ),
        }
    }
}

#[verus_spec(result =>
    requires old(io).log().len() == 0, p@ == old(io).address(), old(io).ready(), old(io).target().len() < isize::MAX,
    ensures resolution(final(io).log(), p@, old(io).target(), result), final(io).frame() == old(io).frame(),
        final(io).ready(), result matches Err(e) ==> final(io).observed_error(e),
)]
fn read_link<I: Link>(io: &mut I, p: &[u8]) -> Result<Vec<u8>, I::Error> {
    let mut capacity = include!(concat!(env!("RUST_EXEC_TAIL"), "/link_capacity.rs"));
    #[verus_spec(
        invariant io.target() == old(io).target(), io.frame() == old(io).frame(), io.address() == p@, io.ready(),
            256 <= capacity <= isize::MAX, io.target().len() < isize::MAX, ordered(io.log(),p@,io.target()),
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
    requires old(io).log().len() == 0, old(io).address() == (b"/proc/self/exe")@, old(io).ready(),
        old(io).target().len() < isize::MAX,
    ensures resolution(final(io).log(), (b"/proc/self/exe")@, old(io).target(), result),
        final(io).log().len() > 0, final(io).log().last().2 == result, final(io).frame() == old(io).frame(),
        final(io).ready(), result matches Err(e) ==> final(io).observed_error(e),
)]
pub(super) fn installed_executable<I: Link>(io: &mut I) -> Result<Vec<u8>, I::Error> {
    read_link(
        io,
        include!(concat!(env!("RUST_EXEC_TAIL"), "/self_exe.rs")),
    )
}

verus! {
    enum Component<'a> { Normal(&'a [u8]), ParentDir }

    spec fn ordinary(name: Seq<u8>) -> bool {
        name.len() > 0 && !(name.len() == 1 && name[0] == b'.')
            && !(name.len() == 2 && name[0] == b'.' && name[1] == b'.')
    }

    spec fn final_component(path: Seq<u8>, name: int) -> bool {
        &&& 1 <= name < path.len() && path[0] == b'/' && path[name - 1] == b'/'
        &&& forall|i:int| name <= i < path.len() ==> #[trigger] path[i] != b'/'
        &&& ordinary(path.skip(name))
    }

    spec fn directory_end(name: int) -> int {
        if name == 1 { 1 } else { name - 1 }
    }

    // The kernel supplied an absolute pathname with ordinary last and
    // penultimate components. Earlier bytes are kept by both Rust slices.
    pub(super) closed spec fn installed_name(path: Seq<u8>, name: int, parent: int) -> bool {
        &&& final_component(path,name)
        &&& name != 1 ==> final_component(path.take(directory_end(name)),parent)
    }

    fn last_separator(path: &[u8]) -> (last: Option<usize>)
        ensures match last {
            Some(i) => i < path.len() && path@[i as int] == b'/' &&
                forall|j: int| i < j < path.len() ==> #[trigger] path@[j] != b'/',
            None => !path@.contains(b'/'),
        },
    {
        let mut n = path.len();
        while n > 0
            invariant n <= path.len(), forall|j: int| n <= j < path.len() ==> #[trigger] path@[j] != b'/',
            decreases n,
        {
            n -= 1;
            if path[n] == b'/' { return Some(n); }
        }
        None
    }

    fn parse_component(comp: &[u8]) -> (result: Option<Component<'_>>)
        ensures ordinary(comp@) ==> result == Some(Component::Normal(comp)),
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/path_component.rs"))
    }

    fn right_separator(path: &[u8], Ghost(split): Ghost<int>) -> (result: Option<usize>)
        requires final_component(path@,split),
        ensures match result {Some(i) => split > 1 && i as int + 2 == split && split < path.len(), None => split == 1},
    {
        let relative = &path[1..];
        let result = last_separator(relative);
        proof {
            assert(relative@ =~= path@.skip(1));
            if let Some(i) = result {
                assert(path@[i + 1] == b'/');
                if i + 2 < split {
                    assert(relative@[split - 2] == b'/');
                }
            } else if split > 1 {
                assert(relative@[split - 2] == b'/');
            }
        }
        result
    }

    fn parse_back(path: &[u8], Ghost(split): Ghost<int>) -> (read: (usize,Option<Component<'_>>))
        requires final_component(path@,split),
        ensures read.0 == path.len() - directory_end(split),
            read.1 matches Some(Component::Normal(bytes)) && bytes@ == path@.skip(split),
    {
        // The leading root is still present in the pinned Components cursor.
        let start: usize = 1;
        let result = include!(concat!(env!("RUST_EXEC_TAIL"), "/path_back.rs"));
        result
    }

    fn location(path: &[u8], Ghost(name): Ghost<int>, Ghost(parent): Ghost<int>)
        -> (r:(Option<&[u8]>,Option<&[u8]>))
        requires installed_name(path@,name,parent),
        ensures r.0 matches Some(directory) && directory@ == path@.take(directory_end(name)),
            r.1 matches Some(base) && base@ == path@.skip(name),
    {
        let (size,component) = parse_back(path,Ghost(name));
        let rest = include!(concat!(env!("RUST_EXEC_TAIL"), "/path_pop.rs"));
        proof { assert(rest@ =~= path@.take(directory_end(name))); }
        // as_path's trim_right stops at the first ordinary component or
        // at the preserved leading root.
        if rest.len() > 1 {
            let (_,last) = parse_back(rest,Ghost(parent));
            assert(last is Some);
        }
        (
            include!(concat!(env!("RUST_EXEC_TAIL"), "/path_parent.rs")),
            include!(concat!(env!("RUST_EXEC_TAIL"), "/path_name.rs")),
        )
    }

    struct Resolved<'a> {
        directory: &'a [u8],
        basename: &'a [u8],
    }

    impl Location for Resolved<'_> {
        closed spec fn base(&self) -> Seq<u8> { self.directory@ }
        closed spec fn name(&self) -> Option<Seq<u8>> { Some(self.basename@) }

        fn directory(&self) -> &[u8] { self.directory }
        fn basename(&self) -> Option<&[u8]> { Some(self.basename) }
    }

    fn resolved(path: &[u8], Ghost(name): Ghost<int>, Ghost(parent): Ghost<int>) -> (value:Resolved<'_>)
        requires installed_name(path@,name,parent),
        ensures value.name() == Some(path@.skip(name)),
            command_words::vendor_path(value.base(),path@.skip(name)) ==
                path@.take(name).push(b'.') + path@.skip(name) + command_words::WRAPPED@,
            nul_free(path@) ==> nul_free(value.base()) && nul_free(path@.skip(name))
                && nul_free(command_words::vendor_path(value.base(),path@.skip(name))),
            value.base().len() > 0 && value.base()[0] == b'/',
    {
        let (directory, basename) = location(path,Ghost(name),Ghost(parent));
        let result = Resolved { directory:directory.unwrap(), basename:basename.unwrap() };
        proof {
            assert(crate::unix_path::prefix(result.base()) =~= path@.take(name)) by {
                if name > 1 {
                    assert(path@[name - 1] == b'/');
                    assert(result.base()[name - 2] != b'/');
                }
            }
            if nul_free(path@) {
                assert(!result.base().contains(0u8) && !path@.skip(name).contains(0u8));
                let program = command_words::vendor_path(result.base(),path@.skip(name));
                assert forall|i:int| 0 <= i < program.len() implies #[trigger] program[i] != 0u8 by {
                    if i < name { assert(program[i] == path@[i]); }
                    else if i == name { assert(program[i] == b'.'); }
                    else if i < path.len() + 1 { assert(program[i] == path@[i - 1]); }
                    else {
                        let suffix = command_words::WRAPPED@;
                        assert(suffix =~= seq![b'-', b'w', b'r', b'a', b'p', b'p', b'e', b'd']);
                        assert(program[i] == suffix[i - path.len() - 1]);
                    }
                }
            }
        }
        result
    }

    pub(super) fn adjacent<I: Link>(io: &mut I, original: Option<Vec<u8>>,
        Ghost(name): Ghost<int>, Ghost(parent): Ghost<int>,
    ) -> (reply:Result<(Vec<u8>,Vec<u8>,Vec<u8>),I::Error>)
        requires old(io).log().len() == 0, old(io).address() == (b"/proc/self/exe")@, old(io).ready(),
            old(io).target().len() < isize::MAX, installed_name(old(io).target(),name,parent),
        ensures final(io).frame() == old(io).frame(), final(io).ready(), final(io).log().len() > 0,
            resolution(final(io).log(),(b"/proc/self/exe")@,old(io).target(),final(io).log().last().2),
            match reply {
            Ok((basename,vendor,argv0)) => {
                let target = old(io).target();
                &&& basename@ == target.skip(name)
                &&& vendor@ == target.take(name).push(b'.') + target.skip(name) + command_words::WRAPPED@
                &&& argv0@ == match original { Some(word) => word@, None => target.skip(name) }
                &&& vendor@.contains(b'/')
                &&& nul_free(target) ==> nul_free(vendor@)
                    && (original matches Some(word) ==> nul_free(word@) ==> nul_free(argv0@))
                    && (original is None ==> nul_free(argv0@))
                &&& final(io).log().last().2 matches Ok(bytes) && bytes@ == target
            },
            Err(e) => final(io).log().last().2 == Err(e) && final(io).observed_error(e),
        },
    {
        let path = installed_executable(io)?;
        let parts = resolved(&path,Ghost(name),Ghost(parent));
        let selected = command_words::tool_names(&parts,None,original).unwrap();
        proof { assert(selected.vendor@[0] == b'/'); }
        Ok((crate::exec_runtime::copy_word(selected.name),selected.vendor,selected.argv0))
    }
}
