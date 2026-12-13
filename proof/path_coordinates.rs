//! Unix component coordinates for commands, response files and output adapters.

use crate::{
    native_reservation::{copy_path, join},
    reservation::{child_named, chosen, directory_spelling},
    unix_path::{entry_spelling, prefix},
};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_RESERVATION"), "/", $name))
    };
}

verus! {
    const ROOT: [u8;1] = [b'/'];
    const DOUBLE_ROOT: [u8;2] = [b'/', b'/'];

    pub(super) open spec fn rooted(path: Seq<u8>) -> bool {
        path.len() > 0 && path[0] == b'/'
    }

    proof fn root_bytes()
        ensures rooted(ROOT@), rooted(DOUBLE_ROOT@),
    {
        assert(ROOT@ =~= seq![b'/']);
        assert(DOUBLE_ROOT@ =~= seq![b'/',b'/']);
    }

    spec fn double_root(path: Seq<u8>) -> bool {
        path.len() >= 2 && path[0] == b'/' && path[1] == b'/'
            && (path.len() == 2 || path[2] != b'/')
    }

    spec fn separator(path: Seq<u8>, end: int) -> bool {
        &&& 0 <= end <= path.len()
        &&& end < path.len() ==> path[end] == b'/'
        &&& forall|i: int| 0 <= i < end ==> #[trigger] path[i] != b'/'
    }

    spec fn first(path: Seq<u8>) -> int {
        if exists|end: int| #[trigger] separator(path,end) {
            choose|end: int| separator(path,end)
        } else { path.len() as int }
    }

    spec fn consume(path: Seq<u8>, end: int) -> int {
        if end < path.len() { end + 1 } else { end }
    }

    spec fn dot(name: Seq<u8>) -> bool { name.len() == 1 && name[0] == b'.' }
    spec fn dotdot(name: Seq<u8>) -> bool { name.len() == 2 && name[0] == b'.' && name[1] == b'.' }

    spec fn component(name: Seq<u8>) -> bool {
        name.len() > 0 && !name.contains(b'/') && !dot(name)
    }

    enum Component<'a> { Normal(&'a [u8]), ParentDir }

    // Fold the sequence of nonempty slash-delimited components into an
    // anchored spelling, retaining '..' and all ordinary component bytes.
    spec fn normalized(base: Seq<u8>, spelling: Seq<u8>) -> Seq<u8>
        decreases spelling.len(),
    {
        if spelling.len() == 0 { base } else {
            let end = first(spelling);
            let name = spelling.take(end);
            let next = consume(spelling,end);
            let joined = if component(name) { prefix(base) + name } else { base };
            if 0 < next <= spelling.len() { normalized(joined,spelling.skip(next)) } else { base }
        }
    }

    spec fn absolute_spelling(base: Seq<u8>, input: Seq<u8>) -> Seq<u8> {
        let out = normalized(base,input);
        if input.len() > 0 && input.last() == b'/' { prefix(out) } else { out }
    }

    pub(crate) enum ResolveError<E> { EmptyPath, CurrentDirectory(E) }

    pub(crate) trait WorkingDirectory: Sized {
        spec fn observations(&self) -> Seq<Result<Seq<u8>,Self::Error>>;
        spec fn sampled(before:Self, after:Self) -> bool;
        type Error;
        fn current_dir(&mut self) -> (r: Result<Vec<u8>,Self::Error>)
            ensures final(self).observations() == old(self).observations().push(
                match r { Ok(path) => Ok(path@), Err(e) => Err(e) }),
                r matches Ok(path) ==> clean_root(path@), Self::sampled(*old(self), *final(self));
    }

    pub(crate) open spec fn cwd_effect<I:WorkingDirectory>(before:I,after:I) -> bool {
        let reports = after.observations();
        after == before || (reports.len() > 0 &&
            reports == before.observations().push(reports.last()) && I::sampled(before,after))
    }

    pub(crate) closed spec fn resolution<E>(input: Seq<u8>, observations: Seq<Result<Seq<u8>,E>>,
        result: Result<Vec<u8>,ResolveError<E>>) -> bool {
        resolved_bytes(input,observations) == Some(match result {
            Ok(path) => Ok(path@),
            Err(error) => Err(error),
        })
    }

    pub(super) closed spec fn resolved_bytes<E>(input:Seq<u8>,observations:Seq<Result<Seq<u8>,E>>)
        -> Option<Result<Seq<u8>,ResolveError<E>>>
    {
        if input.len() == 0 {
            if observations.len() == 0 { Some(Err(ResolveError::EmptyPath)) } else { None }
        } else if rooted(input) {
            let base = if double_root(input) { DOUBLE_ROOT@ } else { ROOT@ };
            if observations.len() == 0 { Some(Ok(absolute_spelling(base,input))) } else { None }
        } else if observations.len() == 1 {
            Some(match observations[0] {
                Ok(cwd) => Ok(absolute_spelling(cwd,input)),
                Err(e) => Err(ResolveError::CurrentDirectory(e)),
            })
        } else { None }
    }

    proof fn first_is(path: Seq<u8>, end: int)
        requires separator(path,end),
        ensures first(path) == end,
    {
        assert(exists|e:int| separator(path,e)) by { assert(separator(path,end)); }
        let other = first(path);
        if end < other { assert(path[end] != b'/'); }
        if other < end { assert(path[other] != b'/'); }
    }

    fn first_slash(path: &[u8]) -> (r: Option<usize>)
        ensures match r {
            Some(i) => i < path.len() && separator(path@,i as int),
            None => separator(path@,path.len() as int),
        },
    {
        let mut i = 0;
        while i < path.len()
            invariant i <= path.len(), forall|j: int| 0 <= j < i ==> #[trigger] path@[j] != b'/',
            decreases path.len() - i,
        {
            if path[i] == b'/' { return Some(i); }
            i += 1;
        }
        None
    }
}

#[verus_spec(r => requires !comp@.contains(b'/'), ensures
    match r {
        Some(Component::Normal(bytes)) => component(bytes@) && !dotdot(bytes@) && bytes@ == comp@,
        Some(Component::ParentDir) => component(comp@) && dotdot(comp@),
        None => !component(comp@),
    },)]
fn component_bytes(comp: &[u8]) -> Option<Component<'_>> {
    pinned!("component-bytes.rs")
}

#[verus_spec(r => requires path.len() != 0, ensures
    0 < r.0 <= path.len(),
    r.0 as int == consume(path@,first(path@)), separator(path@,first(path@)),
    match r.1 {
        Some(comp) => component(comp@) && comp@ == path@.take(first(path@)),
        None => !component(path@.take(first(path@))),
    },
)]
fn parse_next(path: &[u8]) -> (usize, Option<&[u8]>) {
    let slash = first_slash(path);
    proof! { first_is(path@,slash.unwrap_or(path.len()) as int); }
    pinned!("front-component.rs")
}

verus! {
    spec fn body_parts(path: Seq<u8>) -> Seq<Seq<u8>>
        decreases path.len(),
    {
        let end = first(path);
        let size = consume(path,end);
        if 0 < size <= path.len() {
            let name = path.take(end);
            let rest = body_parts(path.skip(size));
            if component(name) { seq![name] + rest } else { rest }
        } else { Seq::empty() }
    }

    spec fn leading_dot(path: Seq<u8>) -> bool {
        path.len() > 0 && path[0] == b'.' && (path.len() == 1 || path[1] == b'/')
    }

    pub(crate) closed spec fn path_parts(path: Seq<u8>) -> Seq<Seq<u8>> {
        if rooted(path) || leading_dot(path) { seq![path.take(1)] + body_parts(path.skip(1)) }
        else { body_parts(path) }
    }

    pub(crate) struct Forward<'a> { path: &'a [u8], leading: bool }

    impl<'a> Forward<'a> {
        pub(crate) closed spec fn remaining(&self) -> Seq<Seq<u8>> {
            if self.leading { path_parts(self.path@) } else { body_parts(self.path@) }
        }

        pub(crate) fn components(path: &'a [u8]) -> (r: Self)
            ensures r.remaining() == path_parts(path@),
        {
            pinned!("components-forward.rs")
        }

        #[verifier::loop_isolation(false)]
        pub(crate) fn next(&mut self) -> (r: Option<&'a [u8]>)
            ensures match r {
                Some(part) => old(self).remaining() == seq![part@] + final(self).remaining(),
                None => old(self).remaining().len() == 0 && final(self).remaining().len() == 0,
            },
        {
            let ghost original = self.remaining();
            let mut path = self.path;
            if self.leading {
                self.leading = false;
                if is_absolute(path) || has_leading_dot(path) {
                    let head = &path[..1];
                    self.path = &path[1..];
                    assert(head@ =~= path@.take(1));
                    assert(self.path@ =~= path@.skip(1));
                    return Some(head);
                }
            }
            while !path.is_empty()
                invariant body_parts(path@) == original,
                decreases path.len(),
            {
                let (size, comp) = parse_next(path);
                let ghost prior = path@;
                include!(concat!(env!("NATIVE_RESERVATION"), "/front-consume.rs"));
                assert(path@ =~= prior.skip(size as int));
                reveal_with_fuel(body_parts,2);
                if comp.is_some() {
                    self.path = path;
                    return comp;
                }
            }
            self.path = path;
            None
        }
    }
}

#[verus_spec(r => ensures r == leading_dot(path@),)]
fn has_leading_dot(path: &[u8]) -> bool {
    pinned!("component-leading-dot.rs")
}

#[verus_spec(r => requires clean_root(base@), path.len() > 0,
    terminal(path@,at_arg@),
    ensures r@ == normalized(base@,path@), rooted(r@),
        bare_name(path@.skip(at_arg@)) ==> final_name(r@,path@.skip(at_arg@)),)]
fn extend(mut base: Vec<u8>, mut path: &[u8], at_arg: Ghost<int>) -> Vec<u8> {
    proof_decl! {
        let ghost target = normalized(base@,path@);
        let ghost name = path@.skip(at_arg@);
        let ghost mut at = at_arg@;
    }
    #[verus_spec(invariant normalized(base@,path@) == target, clean_root(base@),
        bare_name(name) ==> (if path.len() == 0 { final_name(base@,name) } else {
            terminal(path@,at) && path@.skip(at) == name
        }), decreases path.len(),)]
    while !path.is_empty() {
        let (size, component) = parse_next(path);
        proof_decl! { let ghost previous_base = base@; let ghost previous_path = path@; }
        pinned!("front-consume.rs");
        if let Some(piece) = component {
            base = join(base.as_slice(), piece);
            proof! { appended(previous_base,piece@,base@); }
        }
        proof! {
            assert(path@ =~= previous_path.skip(size as int));
            if bare_name(name) {
                consumed_name(previous_path,size as int,at);
                if path.len() == 0 {
                    assert(previous_path.take(first(previous_path)) =~= name);
                    assert(component matches Some(piece) && piece@ == name);
                } else {
                    at = at - size as int;
                }
            }
            reveal_with_fuel(normalized,2);
        }
    }
    base
}

#[verus_spec(r => ensures r == rooted(path@),)]
fn is_absolute(path: &[u8]) -> bool {
    !path.is_empty() && path[0] == b'/'
}

#[verus_spec(r => ensures r == double_root(path@),)]
fn has_double_root(path: &[u8]) -> bool {
    path.len() >= 2 && path[0] == b'/' && path[1] == b'/' && (path.len() == 2 || path[2] != b'/')
}

#[verus_spec(r => requires
    terminal(path@,at_arg@),
    ensures resolution(path@,final(io).observations().skip(old(io).observations().len() as int),r), cwd_effect(*old(io),*final(io)),
        r matches Ok(p) ==> (rooted(p@) &&
            (bare_name(path@.skip(at_arg@)) ==> final_name(p@,path@.skip(at_arg@)))),)]
fn absolute<I: WorkingDirectory>(
    io: &mut I,
    path: &[u8],
    at_arg: Ghost<int>,
) -> Result<Vec<u8>, ResolveError<I::Error>> {
    pinned!("absolute-wrapper.rs")
}

#[verus_spec(r => requires path.len() > 0,
    terminal(path@,at_arg@),
    ensures resolution(path@,final(io).observations().skip(old(io).observations().len() as int),r), cwd_effect(*old(io),*final(io)),
        r matches Ok(p) ==> (rooted(p@) &&
            (bare_name(path@.skip(at_arg@)) ==> final_name(p@,path@.skip(at_arg@)))),)]
fn absolute_unix<I: WorkingDirectory>(
    io: &mut I,
    path: &[u8],
    at_arg: Ghost<int>,
) -> Result<Vec<u8>, ResolveError<I::Error>> {
    proof! {
        root_bytes();
        if bare_name(path@.skip(at_arg@)) {
            assert(at_arg@ < path.len());
            assert(path@[path.len()-1] != b'/');
        }
    }
    pinned!("absolute-unix.rs")
}

#[verus_spec(r => requires old(io).observations().len() == 0,
    terminal(input@,at_arg@), input.len() == 0 || bare_name(input@.skip(at_arg@)),
    ensures resolution(input@,final(io).observations(),r), cwd_effect(*old(io),*final(io)),
        r matches Ok(p) ==> final_name(p@,input@.skip(at_arg@)),)]
fn resolve<I: WorkingDirectory>(
    io: &mut I,
    input: &[u8],
    at_arg: Ghost<int>,
) -> Result<Vec<u8>, ResolveError<I::Error>> {
    pinned!("resolve.rs")
}

verus! {
    spec fn terminal(path: Seq<u8>, start: int) -> bool {
        &&& 0 <= start <= path.len()
        &&& start == 0 || path[start - 1] == b'/'
        &&& forall|i: int| start <= i < path.len() ==> #[trigger] path[i] != b'/'
    }

    spec fn clean_parent(path: Seq<u8>) -> bool {
        rooted(path) && (path.len() == 1 ||
            exists|i:int| #[trigger] terminal(path,i) && component(path.skip(i)))
    }

    spec fn parent_end(start: int) -> int { if start <= 1 { 1 } else { start - 1 } }

    spec fn name_at(path: Seq<u8>, start: int) -> bool {
        &&& rooted(path)
        &&& terminal(path,start)
        &&& component(path.skip(start))
        &&& !dotdot(path.skip(start))
        &&& clean_parent(path.take(parent_end(start)))
    }

    pub(crate) closed spec fn clean_root(path: Seq<u8>) -> bool {
        path == DOUBLE_ROOT@ || clean_parent(path)
    }

    spec fn bare_name(name: Seq<u8>) -> bool { component(name) && !dotdot(name) }

    pub(crate) proof fn absolute_prepend(name: Seq<u8>, tail: Seq<u8>, out: Seq<u8>)
        requires name.len() > 0, !name.contains(b'/'), !(name.len() == 1 && name[0] == b'.'),
            tail.len() == 0 || (clean_root(tail) && tail.len() >= 2 && tail[1] != b'/'),
            out == seq![b'/'] + name + tail,
        ensures clean_root(out),
    {
        let n = name.len() as int + 1;
        let start = if tail.len() == 0 { 1 } else {
            let j = choose|i:int| #[trigger] terminal(tail,i) && component(tail.skip(i));
            assert(out.skip(n+j) =~= tail.skip(j));
            n+j
        };
        assert(out.skip(start) =~= if tail.len() == 0 { name } else { tail.skip(start-n) });
        assert(component(out.skip(start)));
        assert(terminal(out,start)) by {
            assert(out[start-1] == b'/');
            assert forall|i:int| start <= i < out.len() implies #[trigger] out[i] != b'/' by {
                assert(out[i] == out.skip(start)[i-start]);
            }
        }
    }

    pub(crate) proof fn clean_slash()
        ensures clean_root(seq![b'/']),
    {}

    pub(crate) closed spec fn final_name(path: Seq<u8>, name: Seq<u8>) -> bool {
        exists|i:int| #[trigger] name_at(path,i) && name == path.skip(i)
    }

    proof fn terminal_exists(path: Seq<u8>)
        ensures exists|i:int| #[trigger] terminal(path,i),
        decreases path.len(),
    {
        if path.len() == 0 || path.last() == b'/' {
            assert(terminal(path,path.len() as int));
        } else {
            let head = path.drop_last();
            terminal_exists(head);
            let i = choose|i:int| #[trigger] terminal(head,i);
            assert forall|j:int| i <= j < path.len() implies #[trigger] path[j] != b'/' by {
                if j < head.len() { assert(path[j] == head[j]); }
            }
            assert(terminal(path,i));
        }
    }

    proof fn directory_or_name(path: Seq<u8>, i:int)
        requires path.len() > 0, terminal(path,i), !directory_spelling(path),
        ensures bare_name(path.skip(i)),
    {
        let suffix = path.skip(i);
        if i == path.len() { assert(path.skip(path.len()-1) =~= seq![b'/']); }
        if dot(suffix) {
            if i == 0 { assert(path =~= seq![b'.']); }
            else { assert(path.skip(i-1) =~= seq![b'/', b'.']); }
        }
        if dotdot(suffix) {
            if i == 0 { assert(path =~= seq![b'.', b'.']); }
            else { assert(path.skip(i-1) =~= seq![b'/', b'.', b'.']); }
        }
        assert(!suffix.contains(b'/'));
    }

    // A normalized output and a shim with this spelling select the same
    // name and parent through their respective Rust path operations.
    proof fn named_actual_entry(path: Seq<u8>, i: int)
        requires name_at(path,i),
        ensures entry_spelling(path,path.take(parent_end(i)),path.skip(i)),
            name_bytes(path)==Some(path.skip(i)), parent_bytes(path)==Some(path.take(parent_end(i))),
    {
        let parent = path.take(parent_end(i));
        prior_ends(path,i);
        highest_end(parent);
        assert(path.take(path.len() as int) =~= path);
        last_name(path,path,i);
        if i <= 2 {
            assert(parent.len() == 1 && parent[0] == b'/');
            if i == 1 { assert(path =~= parent + path.skip(i)); }
            else { assert(path =~= parent + parent + path.skip(i)); }
        } else {
            let terminal_start = choose|j:int| #[trigger] terminal(parent,j) && component(parent.skip(j));
            assert(parent.last() != b'/');
            assert(prefix(parent) =~= path.take(i));
            assert(path =~= prefix(parent) + path.skip(i));
        }
    }

    proof fn appended(base: Seq<u8>, name: Seq<u8>, out: Seq<u8>)
        requires clean_root(base), component(name), out == prefix(base) + name,
        ensures clean_parent(out), bare_name(name) ==> final_name(out,name),
    {
        root_bytes();
        let at = prefix(base).len() as int;
        assert(rooted(out));
        assert(out.skip(at) =~= name);
        assert(terminal(out,at)) by {
            assert(out[at-1] == b'/');
            assert forall|i:int| at <= i < out.len() implies #[trigger] out[i] != b'/' by {
                assert(out[i] == name[i-at]);
            }
        }
        assert(clean_parent(out));
        if bare_name(name) {
            if base == DOUBLE_ROOT@ || base.len() == 1 {
                assert(out.take(parent_end(at)) =~= ROOT@);
                assert(clean_parent(ROOT@));
            } else {
                let tail = choose|i:int| #[trigger] terminal(base,i) && component(base.skip(i));
                assert(base[base.len()-1] != b'/');
                assert(out.take(parent_end(at)) =~= base);
            }
            assert(name_at(out,at));
        }
    }

    proof fn consumed_name(path: Seq<u8>, size: int, at: int)
        requires separator(path,first(path)), size == consume(path,first(path)),
            0 < size <= path.len(), terminal(path,at), bare_name(path.skip(at)),
        ensures if size == path.len() { at == 0 && first(path) == path.len() } else {
            terminal(path.skip(size),at-size) && path.skip(size).skip(at-size) == path.skip(at)
        },
    {
        let cut = first(path);
        if cut < path.len() {
            assert(path[cut] == b'/');
            assert(cut < at);
        } else {
            if at > 0 { assert(path[at-1] != b'/'); }
        }
        if size < path.len() {
            assert(path.skip(size).skip(at-size) =~= path.skip(at));
            assert forall|i:int| at-size <= i < path.skip(size).len()
                implies #[trigger] path.skip(size)[i] != b'/' by {
                assert(path.skip(size)[i] == path[i+size]);
            }
        }
    }

    fn last_slash(path: &[u8]) -> (r: Option<usize>)
        ensures match r {
            Some(i) => i < path.len() && path@[i as int] == b'/' && terminal(path@,i as int + 1),
            None => terminal(path@,0),
        },
    {
        let mut i = path.len();
        while i > 0
            invariant i <= path.len(), forall|j: int| i <= j < path.len() ==> #[trigger] path@[j] != b'/',
            decreases i,
        {
            i -= 1;
            if path[i] == b'/' { return Some(i); }
        }
        None
    }

    proof fn terminal_unique(path: Seq<u8>, i: int, j: int)
        requires terminal(path,i), terminal(path,j),
        ensures i == j,
    {
        if i < j { assert(path[j-1] != b'/'); }
        if j < i { assert(path[i-1] != b'/'); }
    }

    // Unix keeps an initial slash or a leading "." as a separate
    // component until the body has been exhausted.
    spec fn anchor(path:Seq<u8>)->int {
        if rooted(path) || (path.len()>0 && path[0]==b'.' && (path.len()==1 || path[1]==b'/')) { 1 } else { 0 }
    }

    fn include_cur_dir(path:&[u8])->(r:bool)
        ensures r==(!rooted(path@) && anchor(path@)==1),
    { pinned!("leading-dot.rs") }

    fn start_dir(path:&[u8])->(r:usize)
        ensures r==anchor(path@), r<=path.len(),
    { pinned!("start-dir.rs") }

    spec fn rest_end(at:int)->int { if at==0 { 0 } else { parent_end(at) } }

    fn reverse_separator(path: &[u8], start:usize, Ghost(at): Ghost<int>) -> (r: Option<usize>)
        requires start==anchor(path@), path.len()>start, terminal(path@,at),
        ensures match r { Some(i) => start + i + 1 == at, None => at == start },
    {
        let rest = &path[start..];
        let result = last_slash(rest);
        proof {
            assert(rest@ =~= path@.skip(start as int));
            let i = if result is Some { start as int + result.unwrap() as int + 1 } else { start as int };
            assert(terminal(path@,i)) by {
                assert forall|j:int| i <= j < path.len() implies #[trigger] path@[j] != b'/' by {
                    assert(path@[j] == rest@[j-start]);
                }
            }
            terminal_unique(path@,i,at);
        }
        result
    }
}

verus! {
fn parse_back(path: &[u8], Ghost(at): Ghost<int>) -> (r: (usize,Option<Component<'_>>))
    requires path.len()>anchor(path@), terminal(path@,at),
    ensures r.0 as int == path.len() - rest_end(at),
        match r.1 {
            Some(Component::Normal(bytes)) => bytes@ == path@.skip(at) && component(bytes@) && !dotdot(bytes@),
            Some(Component::ParentDir) => dotdot(path@.skip(at)) && component(path@.skip(at)),
            None => !component(path@.skip(at)),
        },
{
    let start = start_dir(path);
    let slash = reverse_separator(path,start,Ghost(at));
    proof {
        if let Some(i) = slash {
            assert(start as int + i as int + 1 <= path.len());
        }
    }
    pinned!("back-component.rs")
}

// Significant ends of components in the original spelling. Keep
// the initial directory (possibly empty) and every ".." or normal word.
spec fn settled(path:Seq<u8>)->bool {
    path.len()==anchor(path) || exists|i:int| #[trigger] terminal(path,i) && component(path.skip(i))
}

spec fn ends(path:Seq<u8>)->ISet<int> {
    ISet::new(|i:int| anchor(path)<=i<=path.len() && (i==anchor(path) || i==path.len() || path[i]==b'/')
        && settled(path.take(i)))
}

spec fn highest(cuts:ISet<int>)->int {
    choose|i:int| cuts.contains(i) && forall|j:int| #[trigger] cuts.contains(j) ==> j<=i
}

pub(super) closed spec fn parent_bytes(path:Seq<u8>)->Option<Seq<u8>> {
    let cuts=ends(path);
    let last=highest(cuts);
    if last==anchor(path) {None} else {Some(path.take(highest(cuts.remove(last))))}
}

pub(super) closed spec fn name_bytes(path:Seq<u8>)->Option<Seq<u8>> {
    let last=path.take(highest(ends(path)));
    let word=last.skip(choose|i:int| terminal(last,i));
    if bare_name(word) {Some(word)} else {None}
}

spec fn view(c:Option<Component>)->Option<Seq<u8>> {
    match c { Some(Component::Normal(bytes))=>Some(bytes@), _=>None }
}

proof fn highest_end(path:Seq<u8>)
    requires settled(path),
    ensures highest(ends(path))==path.len(),
{
    let cuts=ends(path);
    let n=path.len() as int;
    assert(path.take(n) =~= path);
    assert(cuts.contains(n) && forall|i:int| #[trigger] cuts.contains(i) ==> i<=n);
}

proof fn last_name(path:Seq<u8>,last:Seq<u8>,i:int)
    requires settled(last), terminal(last,i), ends(path)==ends(last), last==path.take(last.len() as int),
    ensures name_bytes(path)==(if bare_name(last.skip(i)) {Some(last.skip(i))} else {None}),
{
    highest_end(last);
    terminal_unique(last,i,choose|j:int| terminal(last,j));
}

proof fn prior_ends(path:Seq<u8>,at:int)
    requires path.len()>anchor(path), terminal(path,at),
    ensures ({
        let rest=path.take(rest_end(at));
        let cuts=ends(path);
        &&& rooted(rest)==rooted(path) && anchor(rest)==anchor(path)
        &&& if component(path.skip(at)) {
            settled(path) && highest(cuts)==path.len() && ends(rest)==cuts.remove(path.len() as int)
        } else {ends(rest)==cuts}
    }),
{
    let rest=path.take(rest_end(at));
    let n=path.len() as int;
    assert(rooted(rest)==rooted(path) && anchor(rest)==anchor(path));
    if settled(path) {
        let other=choose|i:int| #[trigger] terminal(path,i) && component(path.skip(i));
        terminal_unique(path,at,other);
    }
    if component(path.skip(at)) { highest_end(path); }
    assert(path.take(n) =~= path);
    assert(ends(rest) =~= ends(path).remove(n)) by {
        assert forall|i:int| ends(rest).contains(i) == #[trigger] ends(path).remove(n).contains(i) by {
            if anchor(path)<=i<=rest.len() {
                assert(rest.take(i) =~= path.take(i));
            } else if rest.len()<i<n {assert(path[i]!=b'/');}
        }
    }
    if !component(path.skip(at)) { assert(ends(path).remove(n) =~= ends(path)); }
}

// The root is always a cut. A named path therefore has both a final
// component and a rooted parent even with redundant separators or dots.
proof fn root_cut(cuts:ISet<int>,limit:int)
    requires cuts.contains(1), forall|i:int| #[trigger] cuts.contains(i) ==> 1<=i<=limit,
    ensures exists|i:int| cuts.contains(i) && forall|j:int| #[trigger] cuts.contains(j) ==> j<=i,
    decreases limit,
{
    if cuts.contains(limit) {
        assert(cuts.contains(limit) && forall|j:int| #[trigger] cuts.contains(j) ==> j<=limit);
    } else { root_cut(cuts,limit-1); }
}

pub(super) proof fn named_parent(path:Seq<u8>)
    requires rooted(path), !path.contains(0), name_bytes(path) is Some,
    ensures !name_bytes(path).unwrap().contains(0),
        parent_bytes(path) matches Some(dir) && rooted(dir) && !dir.contains(0)
            && dir.len()<path.len() && dir==path.take(dir.len() as int),
{
    let cuts=ends(path);
    root_cut(cuts,path.len() as int);
    let n=highest(cuts);
    let last=path.take(n);
    terminal_exists(last);
    let at=choose|i:int| terminal(last,i);
    if n==1 { assert(last[0]==b'/'); assert(terminal(last,1)); terminal_unique(last,at,1); }
    if last.skip(at).contains(0) {
        let i=choose|i:int| 0<=i<last.skip(at).len() && last.skip(at)[i]==0;
        assert(path[at+i]==0);
    }
    let prior=cuts.remove(n);
    root_cut(prior,n-1);
    let dir=path.take(highest(prior));
    assert(dir[0]==path[0]);
    if dir.contains(0) {
        let i=choose|i:int| 0<=i<dir.len() && dir[i]==0;
        assert(path[i]==0);
    }
}

// next_back and trim_right use the same body parser. The former consumes
// the first returned component. The latter leaves that component in place.
#[verifier::loop_isolation(false)]
fn reverse(mut path:&[u8], trim:bool)->(r:(&[u8],Option<Component<'_>>))
    ensures view(r.1)==name_bytes(path@),
        rooted(r.0@)==rooted(path@), r.0.len()<=path.len(), r.0@==path@.take(r.0.len() as int),
        if trim {settled(r.0@) && ends(r.0@)==ends(path@)}
        else { (r.1 is None)==(highest(ends(path@))==anchor(path@)) &&
            (r.1 is Some ==> r.0.len()<path.len() && ends(r.0@)==ends(path@).remove(highest(ends(path@)))) },
{
    let ghost original=path@;
    let start=start_dir(path);
    while pinned!("body-left.rs")
        invariant rooted(path@)==rooted(original), start==anchor(path@), start==anchor(original), path.len()>=start,
            path.len()<=original.len(), path@==original.take(path.len() as int), ends(path@)==ends(original),
        decreases path.len(),
    {
        proof {terminal_exists(path@);}
        let ghost at=choose|i:int| #[trigger] terminal(path@,i);
        let (size,comp)=parse_back(path,Ghost(at));
        proof {
            prior_ends(path@,at);
            if comp is Some { last_name(original,path@,at); }
            let rest=path@.take(rest_end(at));
            assert(rest =~= original.take(rest_end(at)));
        }
        if trim { pinned!("trim-right.rs"); }
        else { pinned!("next-back.rs"); }
    }
    proof {
        let i=if rooted(path@) { 1int } else { 0 };
        highest_end(path@);
        last_name(original,path@,i);
        assert(!bare_name(path@.skip(i)));
    }
    (path,None)
}

fn trim_parent(rest: &[u8]) -> (r: &[u8])
    ensures rooted(r@)==rooted(rest@), r.len()==highest(ends(rest@)), r.len()<=rest.len(),
        r@==rest@.take(highest(ends(rest@))), clean_parent(rest@) ==> r@==rest@,
{
    let (trimmed,_)=reverse(rest,true);
    proof {
        highest_end(trimmed@);
        if clean_parent(rest@) {
            highest_end(rest@);
            assert(rest@.take(rest@.len() as int) =~= rest@);
        }
    }
    trimmed
}

pub(super) fn file_name(path:&[u8])->(r:Option<&[u8]>)
    ensures match r { Some(p)=>Some(p@), None=>None }==name_bytes(path@),
{
    let (_,component)=reverse(path,false);
    pinned!("path-name.rs")
}

pub(super) fn parent(path:&[u8])->(r:Option<&[u8]>)
    requires rooted(path@) || name_bytes(path@) is Some,
    ensures match r {Some(p)=>Some(p@),None=>None} == parent_bytes(path@),
        r matches Some(p) ==> p.len()<path.len() && rooted(p@)==rooted(path@) && p@==path@.take(p.len() as int),
{
    let (rest,component)=reverse(path,false);
    let result=pinned!("path-parent.rs");
    proof {
        if let Some(p)=result {
            assert(p@ =~= path@.take(highest(ends(rest@))));
        }
    }
    result
}

fn split(path: &[u8], Ghost(at): Ghost<int>) -> (r: Option<(&[u8],&[u8])>)
    requires name_at(path@,at),
    ensures r matches Some((parent,name)) && parent@ == path@.take(parent_end(at))
        && name@ == path@.skip(at) && entry_spelling(path@,parent@,name@)
        && parent_bytes(path@)==Some(parent@) && name_bytes(path@)==Some(name@),
{
    let (size, component) = parse_back(path,Ghost(at));
    let rest = pinned!("back-consume.rs");
    proof {
        assert(rest@ =~= path@.take(parent_end(at)));
        named_actual_entry(path@,at);
    }
    let parent = pinned!("path-parent.rs");
    let name = pinned!("path-name.rs");
    pinned!("split.rs")
}

pub(super) closed spec fn same_name(input:Seq<u8>,path:Seq<u8>) -> bool {
    exists|i:int| #[trigger] terminal(input,i) && final_name(path,input.skip(i))
}

pub(super) closed spec fn coordinates(path:Seq<u8>) -> (Seq<u8>,Seq<u8>) {
    let j = choose|j:int| #[trigger] name_at(path,j);
    (path.take(parent_end(j)),path.skip(j))
}

proof fn named_coordinates(path:Seq<u8>,name:Seq<u8>)
    requires final_name(path,name),
    ensures same_name(path,path), coordinates(path).1 == name,
        clean_parent(coordinates(path).0), bare_name(name),
{
    let at = choose|i:int| #[trigger] name_at(path,i) && name == path.skip(i);
    assert(same_name(path,path)) by { assert(terminal(path,at) && final_name(path,path.skip(at))); }
    let j = choose|i:int| #[trigger] name_at(path,i);
    terminal_unique(path,at,j);
}

#[verifier::spinoff_prover]
pub(super) proof fn staged_coordinates(input:Seq<u8>,destination:Seq<u8>,directory:Seq<u8>,staged:Seq<u8>)
    requires same_name(input,destination),
        child_named(directory,coordinates(destination).0,chosen(coordinates(destination).1)),
        staged == prefix(directory) + coordinates(destination).1,
    ensures same_name(destination,destination), same_name(staged,staged),
        coordinates(staged) == (directory,coordinates(destination).1),
{
    let at = choose|i:int| #[trigger] terminal(input,i) && final_name(destination,input.skip(i));
    named_coordinates(destination,input.skip(at));
    let (parent,name) = coordinates(destination);
    let child = directory.skip(prefix(parent).len() as int);
    assert(chosen(name).len() >= 2);
    assert(component(child));
    appended(parent,child,directory);
    appended(directory,name,staged);
    named_coordinates(staged,name);
    let j = choose|i:int| #[trigger] name_at(staged,i);
    assert(directory.len() > 1 && directory.last() == child.last() && child.last() != b'/');
    assert(j == directory.len() + 1);
    assert(staged.take(parent_end(j)) =~= directory);
}

// Response file spellings are arbitrary bytes. Each call owns only its
// suffix of the cwd history, even when the walker has previously loaded files.
#[cfg(pinned_response)]
pub(super) fn absolute_response<I:WorkingDirectory<Error=i32>>(io:&mut I,spelling:&[u8])
    -> (r:Result<Vec<u8>,ResolveError<i32>>)
    ensures cwd_effect(*old(io),*final(io)),
        ({
            let delta=final(io).observations().skip(old(io).observations().len() as int);
            &&& resolution(spelling@,delta,r)
            &&& resolved_bytes(spelling@,delta) == Some(match r {
                Ok(p) => Ok(p@), Err(e) => Err(e),
            })
            &&& if spelling.len()==0 {
                *final(io)==*old(io) && r==Err(ResolveError::EmptyPath)
            } else if spelling@[0]==b'/' {
                *final(io)==*old(io) && r is Ok
            } else {
                delta.len()==1 && match delta[0] {
                    Ok(_) => r is Ok,
                    Err(e) => r==Err(ResolveError::CurrentDirectory(e)),
                }
            }
        }),
        r matches Ok(p) ==> p.len()>0 && p@[0]==b'/',
{
    proof { terminal_exists(spelling@); }
    let ghost at=choose|i:int| #[trigger] terminal(spelling@,i);
    let at_arg=Ghost(at);
    include!(concat!(env!("RUST_RESPONSE_WALKER"), "/absolute_dispatch.rs"))
}

pub(super) fn resolve_output<I:WorkingDirectory>(io:&mut I,input:&[u8])
    -> (r:Result<Vec<u8>,ResolveError<I::Error>>)
    requires old(io).observations().len() == 0, !directory_spelling(input@),
    ensures resolution(input@,final(io).observations(),r), cwd_effect(*old(io),*final(io)),
        resolved_bytes(input@,final(io).observations()) == Some(match r {
            Ok(path) => Ok(path@), Err(e) => Err(e),
        }),
        r matches Ok(path) ==> same_name(input@,path@),
{
    proof { terminal_exists(input@); }
    let ghost at = choose|i:int| #[trigger] terminal(input@,i);
    proof { if input.len() > 0 { directory_or_name(input@,at); } }
    resolve(io,input,Ghost(at))
}

pub(super) fn split_output<'a>(path:&'a [u8],Ghost(input):Ghost<Seq<u8>>)
    -> (r:Option<(&'a [u8],&'a [u8])>)
    requires same_name(input,path@),
    ensures r matches Some((parent,name))
        && parent.len() > 0 && parent@[0] == b'/' && entry_spelling(path@,parent@,name@)
        && (parent@,name@) == coordinates(path@)
        && parent_bytes(path@)==Some(parent@) && name_bytes(path@)==Some(name@),
        r matches Some((_,name)) ==> crate::publication::component(name@),
        !path@.contains(0) ==> (r matches Some((parent,name)) && !parent@.contains(0) && !name@.contains(0)),
{
    let ghost at = choose|i:int| #[trigger] terminal(input,i) && final_name(path@,input.skip(i));
    proof { assert(exists|i:int| #[trigger] name_at(path@,i)); }
    let ghost last = choose|i:int| #[trigger] name_at(path@,i);
    let r = split(path,Ghost(last));
    proof {
        let (parent,name) = r.unwrap();
        assert(rooted(parent@));
        assert(name_at(path@,last));
        reveal_byteslit(b".");
        reveal_byteslit(b"..");
        assert(b"."@ =~= seq![b'.']);
        assert(b".."@ =~= seq![b'.',b'.']);
        assert(crate::publication::component(name@));
        if !path@.contains(0) {
            if parent@.contains(0) {
                let i = choose|i:int| 0 <= i < parent.len() && parent@[i] == 0;
                assert(path@[i] == 0);
                assert(path@.contains(0));
            }
            if name@.contains(0) {
                let i = choose|i:int| 0 <= i < name.len() && name@[i] == 0;
                assert(path@[last+i] == 0);
                assert(path@.contains(0));
            }
        }
    }
    r
}

}

// Scratch admits only a nonempty final ordinary component. That makes the
// standard library's empty-path error unreachable and preserves the cwd error.
verus! {
    pub(crate) fn absolute_entry<I:WorkingDirectory>(io:&mut I,path:&[u8],Ghost(at):Ghost<int>)->(r:Result<Vec<u8>,I::Error>)
        requires old(io).observations().len()==0,0<=at<path.len(),at==0 || path@[at-1]==b'/',
            crate::prepare::component(path@.skip(at)),
        ensures resolution(path@,final(io).observations(),match r {Ok(p)=>Ok(p),Err(e)=>Err(ResolveError::CurrentDirectory(e))}),
            cwd_effect(*old(io),*final(io)),
            r matches Ok(p) ==> final_name(p@,path@.skip(at)),
    {
        let ghost name=path@.skip(at);
        assert forall|i:int| at<=i<path.len() implies #[trigger] path@[i]!=b'/' by {
            assert(name[i-at]==path@[i]); if name[i-at]==b'/' {assert(name.contains(b'/'));}
        }
        assert(terminal(path@,at) && bare_name(name));
        match absolute(io,path,Ghost(at)) {
            Ok(resolved)=>Ok(resolved), Err(ResolveError::CurrentDirectory(e))=>Err(e),
            Err(ResolveError::EmptyPath)=>unreachable!(),
        }
    }
}
