//! GNU cmp -s on two stable, freshly opened regular files. Raw descriptor
//! positions and the written slice are observable at the read boundary.
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("INSTALLER_CMP"), "/", $name, ".rs"))
    };
}

verus! {

const FILE_LIMIT: u64 = i64::MAX as u64;
enum Read { Count(u64, Ghost<Seq<u8>>), Invalid, Error }
enum Status { Match, Different, Trouble }

trait Native {
    spec fn bytes(&self, fd: i32) -> Seq<u8>;

    fn read(&self, fd: i32, position: u64, room: u64) -> (r: Read)
        requires position <= self.bytes(fd).len(), self.bytes(fd).len() < FILE_LIMIT,
        ensures match r {
            Read::Count(n,b) => n <= room && position + n <= self.bytes(fd).len()
                && (n == 0 ==> room == 0 || position == self.bytes(fd).len())
                && b@ == self.bytes(fd).subrange(position as int, (position+n) as int),
            _ => true,
        };

    // memcmp and aligned native pointer-word/byte loads on initialized buffers.
    fn memcmp(&self, a: Ghost<Seq<u8>>, b: Ghost<Seq<u8>>, n: u64) -> (equal: bool)
        requires n <= a@.len(), n <= b@.len(),
        ensures equal == (a@.take(n as int) == b@.take(n as int));
    fn word_equal(&self, a: Ghost<Seq<u8>>, b: Ghost<Seq<u8>>, i: u64, n: u64) -> (equal: bool)
        requires i < n, n <= a@.len(), n <= b@.len(),
        ensures equal ==> forall|j:int| i <= j < i+8 && j < n ==> #[trigger] a@[j] == b@[j];
    fn byte_equal(&self, a: Ghost<Seq<u8>>, b: Ghost<Seq<u8>>, i:u64) -> (equal:bool)
        requires i < a@.len(), i < b@.len(),
        ensures equal == (a@[i as int] == b@[i as int]);
}

type Block = (u64,Ghost<Seq<u8>>);

fn fill<N: Native>(io:&N, fd:i32, start:u64, want:u64) -> (r: Option<Block>)
    requires start <= io.bytes(fd).len(), io.bytes(fd).len() < FILE_LIMIT, want <= FILE_LIMIT,
    ensures match r {
        Some((n,data)) => n <= want && start+n <= io.bytes(fd).len()
            && (n < want ==> start+n == io.bytes(fd).len())
            && data@ == io.bytes(fd).subrange(start as int,(start+n) as int),
        None => true,
    }
{
    let mut got = 0u64;
    let mut limit = FILE_LIMIT;
    let ghost mut contents = Seq::<u8>::empty();
    assert(contents =~= io.bytes(fd).subrange(start as int,start as int));
    loop
        invariant got <= want, start+got <= io.bytes(fd).len(), io.bytes(fd).len() < FILE_LIMIT,
            0 < limit <= FILE_LIMIT, want <= FILE_LIMIT,
            contents == io.bytes(fd).subrange(start as int,(start+got) as int),
        decreases want-got, limit,
    {
        let room = core::cmp::min(want-got, limit);
        match io.read(fd,start+got,room) {
            Read::Count(n, bytes) => {
                if n == 0 { return Some((got,Ghost(contents))); }
                proof {
                    contents = contents + bytes@;
                    assert(contents =~= io.bytes(fd).subrange(start as int,(start+got+n) as int));
                }
                got = pinned!("advance-read");
                if got == want { return Some((got,Ghost(contents))); }
            }
            Read::Invalid => {
                // The Linux workaround for EINVAL at OFF_MAX cannot occur
                // for these file sizes. SA_RESTART is nonzero on both ABIs.
                if pinned!("minimum-read") { return None; }
                limit = pinned!("retry-limit");
            }
            Read::Error => return None,
        }
    }
}

fn block_compare<N:Native>(io:&N, a:Ghost<Seq<u8>>, b:Ghost<Seq<u8>>, n:u64) -> (first:u64)
    requires n < FILE_LIMIT, n <= a@.len(), n <= b@.len(),
        a@.take(n as int) != b@.take(n as int),
    ensures first < n, a@[first as int] != b@[first as int],
{
    proof {
        if forall |j:int| 0<=j<n ==> #[trigger] a@[j] == b@[j] {
            assert(a@.take(n as int) =~= b@.take(n as int));
        }
    }
    let ghost w = choose|j:int| 0<=j<n && a@[j] != b@[j];
    let mut i = 0u64;
    while io.word_equal(a,b,i,n)
        invariant i <= w < n, n < FILE_LIMIT, n <= a@.len(), n <= b@.len(), a@[w] != b@[w],
        decreases n-i,
    {
        assert(i+8 <= w);
        i += 8;
    }
    while io.byte_equal(a,b,i)
        invariant i <= w < n, n < FILE_LIMIT, n <= a@.len(), n <= b@.len(), a@[w] != b@[w],
        decreases n-i,
    { i += 1; }
    i
}

fn compare<N:Native>(io:&N,l:i32,r:i32,cap:u64) -> (s:Status)
    requires 0 < cap <= FILE_LIMIT, io.bytes(l).len() < FILE_LIMIT, io.bytes(r).len() < FILE_LIMIT,
    ensures s is Match ==> io.bytes(l) == io.bytes(r),
        s is Different ==> io.bytes(l) != io.bytes(r),
{
    let mut pos = 0u64;
    let mut remaining = FILE_LIMIT;
    loop
        invariant 0 < cap <= FILE_LIMIT, remaining + pos == FILE_LIMIT,
            pos <= io.bytes(l).len() < FILE_LIMIT, pos <= io.bytes(r).len() < FILE_LIMIT,
            io.bytes(l).take(pos as int) == io.bytes(r).take(pos as int),
        decreases remaining,
    {
        let want = core::cmp::min(cap,remaining);
        remaining = pinned!("budget");
        let Some((n,a)) = pinned!("read0") else { return pinned!("error0"); };
        let Some((m,b)) = pinned!("read1") else { return pinned!("error1"); };
        let smaller = core::cmp::min(n,m);
        let first = if io.memcmp(a,b,smaller) { smaller } else { block_compare(io,a,b,smaller) };
        if pinned!("different-byte") { return pinned!("byte-result"); }
        if pinned!("different-length") { return pinned!("length-result"); }
        proof {
            assert(a@.take(smaller as int) == b@.take(smaller as int));
            assert(a@ =~= a@.take(smaller as int));
            assert(b@ =~= b@.take(smaller as int));
            assert(io.bytes(l).take((pos+n) as int) =~= io.bytes(l).take(pos as int) + a@);
            assert(io.bytes(r).take((pos+m) as int) =~= io.bytes(r).take(pos as int) + b@);
        }
        if pinned!("final-block") {
            assert(n < want);
            assert(m < want);
            assert(pos+n == io.bytes(l).len());
            assert(pos+m == io.bytes(r).len());
            assert(io.bytes(l) =~= io.bytes(l).take((pos+n) as int));
            assert(io.bytes(r) =~= io.bytes(r).take((pos+m) as int));
            assert(io.bytes(l) == io.bytes(r));
            return pinned!("final-result");
        }
        pos += n;
    }
}

// Descriptor identities, bytes and sizes on a stable regular filesystem.
// A failed fstat or position query merely disables an optimization.
struct Meta { dev: u64, ino: u64, size: Option<u64> }

trait Files: Native {
    spec fn operand(&self, second: bool) -> Seq<u8>;
    spec fn identity(&self, fd:i32) -> (u64,u64);
    proof fn stable_identity(&self, left:i32, right:i32)
        requires self.identity(left) == self.identity(right),
        ensures self.bytes(left) == self.bytes(right);
    fn open(&self, second:bool) -> (r:Option<i32>)
        ensures r matches Some(fd) ==> self.bytes(fd) == self.operand(second);
    fn same_name(&self) -> (r:bool)
        ensures r ==> self.operand(false) == self.operand(true);
    fn metadata(&self, fd:i32) -> (r:Option<Meta>)
        ensures r matches Some(m) ==> (m.dev,m.ino) == self.identity(fd)
            && (m.size matches Some(n) ==> n == self.bytes(fd).len());
    fn attributes_match(&self, left:&Meta, right:&Meta) -> bool;
    // Fresh successful opens start at zero. A failed position probe yields -1.
    fn position_known(&self,fd:i32) -> bool;
    spec fn close_ok(&self,fd:i32) -> bool;
    fn close(&self,fd:i32) -> (r:bool) ensures r == self.close_ok(fd);
    fn allocate(&self) -> (r:Option<u64>)
        ensures r matches Some(cap) ==> 0 < cap <= FILE_LIMIT-16;
}

// cmp exits in its read-error branch. Otherwise either close error overrides
// the previous comparison status, even for two identical byte streams.
fn finish<F:Files>(io:&F, l:i32, r:i32, previous:Status) -> (s:Status)
    ensures s == if previous is Trouble || !io.close_ok(l) || !io.close_ok(r)
                     { Status::Trouble } else { previous },
{
    if let Status::Trouble = previous { return previous; }
    if !io.close(l) || !io.close(r) { return pinned!("close-error"); }
    previous
}

fn cmp_status<F:Files>(io:&F) -> (s:Status)
    requires io.operand(false).len() < FILE_LIMIT, io.operand(true).len() < FILE_LIMIT,
    ensures s is Match ==> io.operand(false) == io.operand(true),
        s is Different ==> io.operand(false) != io.operand(true),
{
    let Some(l) = io.open(false) else { return pinned!("open-error"); };
    let lm = io.metadata(l);
    if io.same_name() { return pinned!("same-name"); }
    let Some(r) = io.open(true) else { return pinned!("open-error"); };
    let rm = io.metadata(r);
    if let (Some(x), Some(y)) = (lm,rm) {
        if x.dev == y.dev && x.ino == y.ino && io.attributes_match(&x,&y)
            && io.position_known(l) == io.position_known(r) {
            proof { io.stable_identity(l,r); }
            return pinned!("same-file");
        }
        if let (Some(n),Some(m)) = (x.size,y.size) {
            if io.position_known(l) && io.position_known(r) && pinned!("unequal-size") {
                return pinned!("size-result");
            }
        }
    }
    let Some(cap) = io.allocate() else { return Status::Trouble; };
    let s = compare(io,l,r,cap);
    finish(io,l,r,s)
}
}
