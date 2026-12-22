//! Unix component coordinates for commands, response files and output adapters.

use crate::{
    public_files::{Cwd, CwdKernel, cwd_effect},
    reservation::directory_spelling,
    unix_path::{entry_spelling, prefix},
};
use vstd::prelude::*;

verus! {
    const ROOT: [u8;1] = [b'/'];
    const DOUBLE_ROOT: [u8;2] = [b'/', b'/'];

    #[verus::trusted]
    pub open spec fn rooted(path: Seq<u8>) -> bool {
        path.len() > 0 && path[0] == b'/'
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

    #[verus::trusted]
    spec fn dot(name: Seq<u8>) -> bool { name.len() == 1 && name[0] == b'.' }
    #[verus::trusted]
    spec fn dotdot(name: Seq<u8>) -> bool { name.len() == 2 && name[0] == b'.' && name[1] == b'.' }

    #[verus::trusted]
    spec fn component(name: Seq<u8>) -> bool {
        name.len() > 0 && !name.contains(b'/') && !dot(name)
    }

    spec fn interior_components(path: Seq<u8>) -> Seq<Seq<u8>>
        decreases path.len(),
    {
        let end = first(path);
        let next = consume(path,end);
        if 0 < next <= path.len() {
            let name = path.take(end);
            let tail = interior_components(path.skip(next));
            if component(name) { seq![name] + tail } else { tail }
        } else { Seq::empty() }
    }

    pub closed spec fn unix_components(path: Seq<u8>) -> Seq<Seq<u8>> {
        let body = interior_components(path);
        if rooted(path) { seq![b"/"@] + body }
        else if path.len() > 0 && path[0] == b'.' && (path.len() == 1 || path[1] == b'/') {
            seq![b"."@] + body
        } else { body }
    }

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

    pub(crate) closed spec fn absolute_spelling(base: Seq<u8>, input: Seq<u8>) -> Seq<u8> {
        let out = normalized(base,input);
        if input.len() > 0 && input.last() == b'/' { prefix(out) } else { out }
    }

    pub(crate) enum ResolveError<E> { EmptyPath, CurrentDirectory(E) }

    pub(crate) open spec fn resolution<E>(input: Seq<u8>, observations: Seq<Result<Seq<u8>,E>>,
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

    pub(super) proof fn resolution_samples<E>(input:Seq<u8>,observations:Seq<Result<Seq<u8>,E>>,
        answer:Result<Seq<u8>,ResolveError<E>>)
        requires resolved_bytes(input,observations)==Some(answer),
        ensures observations.len()==if input.len()==0 || rooted(input) { 0nat } else { 1nat },
            answer matches Err(ResolveError::EmptyPath) ==> input.len()==0,
            input.len()==0 ==> answer==Err(ResolveError::EmptyPath),
            answer matches Err(ResolveError::CurrentDirectory(error)) ==> observations==seq![Err(error)],
            observations.len()==1 ==> match observations[0] {
                Err(error) => answer==Err(ResolveError::CurrentDirectory(error)), Ok(_) => true,
            },
    {}

    #[verus::trusted]
    pub(crate) closed spec fn terminal(path: Seq<u8>, start: int) -> bool {
        &&& 0 <= start <= path.len()
        &&& start == 0 || path[start - 1] == b'/'
        &&& forall|i: int| start <= i < path.len() ==> #[trigger] path[i] != b'/'
    }

    spec fn clean_parent(path: Seq<u8>) -> bool {
        rooted(path) && (path.len() == 1 ||
            exists|i:int| #[trigger] terminal(path,i) && component(path.skip(i)))
    }

    spec fn parent_end(start: int) -> int { if start <= 1 { 1 } else { start - 1 } }

    spec fn rest_end(at:int)->int { if at==0 { 0 } else { parent_end(at) } }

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

    #[verus::trusted]
    pub(crate) closed spec fn bare_name(name: Seq<u8>) -> bool { component(name) && !dotdot(name) }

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
        reveal_byteslit(b"/");
        reveal_byteslit(b"/.");
        reveal_byteslit(b"/..");
        reveal_byteslit(b".");
        reveal_byteslit(b"..");
        let suffix = path.skip(i);
        if i == path.len() { assert(path.skip(path.len()-1) =~= b"/"@); }
        if dot(suffix) {
            if i == 0 { assert(path =~= b"."@); }
            else { assert(path.skip(i-1) =~= b"/."@); }
        }
        if dotdot(suffix) {
            if i == 0 { assert(path =~= b".."@); }
            else { assert(path.skip(i-1) =~= b"/.."@); }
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

    proof fn terminal_unique(path: Seq<u8>, i: int, j: int)
        requires terminal(path,i), terminal(path,j),
        ensures i == j,
    {
        if i < j { assert(path[j-1] != b'/'); }
        if j < i { assert(path[i-1] != b'/'); }
    }

    // Unix keeps an initial slash or a leading "." as a separate
    // component until the body has been exhausted.
    #[verus::trusted]
    spec fn anchor(path:Seq<u8>)->int {
        if rooted(path) || (path.len()>0 && path[0]==b'.' && (path.len()==1 || path[1]==b'/')) { 1 } else { 0 }
    }

// Significant ends of components in the original spelling. Keep
// the initial directory (possibly empty) and every ".." or normal word.
#[verus::trusted]
spec fn settled(path:Seq<u8>)->bool {
    path.len()==anchor(path) || exists|i:int| #[trigger] terminal(path,i) && component(path.skip(i))
}

#[verus::trusted]
spec fn ends(path:Seq<u8>)->ISet<int> {
    ISet::new(|i:int| anchor(path)<=i<=path.len() && (i==anchor(path) || i==path.len() || path[i]==b'/')
        && settled(path.take(i)))
}

#[verus::trusted]
spec fn highest(cuts:ISet<int>)->int {
    choose|i:int| cuts.contains(i) && forall|j:int| #[trigger] cuts.contains(j) ==> j<=i
}

#[verus::trusted]
pub closed spec fn parent_bytes(path:Seq<u8>)->Option<Seq<u8>> {
    let cuts=ends(path);
    let last=highest(cuts);
    if last==anchor(path) {None} else {Some(path.take(highest(cuts.remove(last))))}
}

#[verus::trusted]
pub closed spec fn name_bytes(path:Seq<u8>)->Option<Seq<u8>> {
    let last=path.take(highest(ends(path)));
    let word=last.skip(choose|i:int| terminal(last,i));
    if bare_name(word) {Some(word)} else {None}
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

pub(super) closed spec fn same_name(input:Seq<u8>,path:Seq<u8>) -> bool {
    exists|i:int| #[trigger] terminal(input,i) && final_name(path,input.skip(i))
}

pub(super) closed spec fn coordinates(path:Seq<u8>) -> (Seq<u8>,Seq<u8>) {
    let j = choose|j:int| #[trigger] name_at(path,j);
    (path.take(parent_end(j)),path.skip(j))
}

pub(super) proof fn spelled_parts(input:Seq<u8>,path:Seq<u8>)
    requires same_name(input,path),
    ensures rooted(path), parent_bytes(path) == Some(coordinates(path).0),
        name_bytes(path) == Some(coordinates(path).1),
        crate::publication::component(coordinates(path).1),
{
    let at = choose|i:int| #[trigger] terminal(input,i) && final_name(path,input.skip(i));
    assert(exists|j:int| #[trigger] name_at(path,j));
    let last = choose|i:int| #[trigger] name_at(path,i);
    named_actual_entry(path,last);
    reveal_byteslit(b".");
    reveal_byteslit(b"..");
}

pub(super) proof fn reserved_child(parent:Seq<u8>,path:Seq<u8>,child:Seq<u8>)
    requires rooted(parent), path == prefix(parent) + child, crate::publication::component(child),
    ensures name_bytes(path) == Some(child),
{
    reveal_byteslit(b".");
    reveal_byteslit(b"..");
    assert(b"."@ =~= seq![b'.']);
    assert(b".."@ =~= seq![b'.',b'.']);
    assert(!dot(child)) by {
        if dot(child) { assert(child =~= b"."@); }
    };
    assert(!dotdot(child)) by {
        if dotdot(child) { assert(child =~= b".."@); }
    };
    assert(bare_name(child));
    let at = prefix(parent).len() as int;
    assert(path.skip(at) =~= child);
    assert(terminal(path,at)) by {
        assert(path[at-1] == b'/');
        assert forall|i:int| at <= i < path.len() implies #[trigger] path[i] != b'/' by {
            assert(path[i] == child[i-at]);
        };
    };
    highest_end(path);
    assert(path.take(path.len() as int) =~= path);
    last_name(path,path,at);
}

pub(super) fn resolve_output<K:CwdKernel>(io:&mut Cwd<K>,input:&[u8])
    -> (r:Result<Vec<u8>,ResolveError<i32>>)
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
    let result = io.absolute(input);
    proof {
        if let Ok(path) = &result {
            assert(input.len() > 0);
            assert(same_name(input@,path@));
        }
    }
    result
}

}

// Scratch admits only a nonempty final ordinary component. That makes the
// standard library's empty-path error unreachable and preserves the cwd error.
verus! {
    pub(crate) fn absolute_entry<K:CwdKernel>(io:&mut Cwd<K>,path:&[u8],Ghost(at):Ghost<int>)->(r:Result<Vec<u8>,i32>)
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
        match io.absolute(path) {
            Ok(resolved)=>Ok(resolved), Err(ResolveError::CurrentDirectory(e))=>Err(e),
            Err(ResolveError::EmptyPath)=>unreachable!(),
        }
    }
}
