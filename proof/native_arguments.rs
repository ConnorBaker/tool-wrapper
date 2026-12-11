//! Native Unix argument and environment words. A pointer cell and a byte
//! region are different observations; the null cell is never dereferenced.
use vstd::prelude::*;

verus! {

pub(super) const SLOT: usize = crate::musl_startup::WORD;

pub(super) struct Saved {
    pub(super) argc: isize,
    pub(super) argv: usize,
}

impl Saved {
    fn store(&mut self, argc: isize, argv: usize)
        ensures final(self).argc == argc, final(self).argv == argv,
    { include!(concat!(env!("RUST_EXEC_TAIL"), "/store_coordinates.rs")) }

    // The main runtime initializes these on both ABIs. GNU additionally
    // supplies the same two operands to its .init_array.00099 function.
    pub(super) fn rust_init(&mut self, argc: isize, argv: usize)
        ensures final(self).argc == argc, final(self).argv == argv,
    { include!(concat!(env!("RUST_EXEC_TAIL"), "/rust_coordinates.rs")) }

    fn gnu_constructor(&mut self, argc: i32, argv: usize, _envp: usize)
        ensures final(self).argc == argc, final(self).argv == argv,
    { include!(concat!(env!("RUST_EXEC_TAIL"), "/gnu_coordinates.rs")) }

    fn coordinates(&self) -> (r: (isize,usize))
        ensures r == (if self.argv == 0 { 0isize } else { self.argc },self.argv),
    { include!(concat!(env!("RUST_EXEC_TAIL"), "/load_coordinates.rs")) }

    pub(super) open spec fn count(self) -> int { if self.argv == 0 { 0 } else { self.argc as int } }
}

pub(super) trait Memory: Sized {
    spec fn slots(&self) -> Map<usize,usize>;
    // Initialized readable region at a reached non-null string pointer.
    spec fn region(&self, ptr: usize) -> Seq<u8>;
    fn pointer_at(&self, address: usize) -> (p: usize)
        requires self.slots().contains_key(address),
        ensures p == self.slots()[address];
    fn strlen(&self, ptr: usize) -> (n: usize)
        requires ptr != 0, self.region(ptr).contains(0), self.region(ptr).len() <= isize::MAX,
        ensures first_nul(self.region(ptr),n as int);
    fn slice(&self, ptr: usize, n: usize) -> (bytes: &[u8])
        requires ptr != 0, n <= self.region(ptr).len(),
        ensures bytes@ == self.region(ptr).take(n as int);
}

pub(super) open spec fn first_nul(bytes: Seq<u8>, k: int) -> bool {
    0 <= k < bytes.len() && bytes[k] == 0 &&
        forall|j: int| 0 <= j < k ==> #[trigger] bytes[j] != 0
}

fn with_nul<M: Memory>(mem: &M, ptr: usize) -> (bytes: &[u8])
    requires ptr != 0, mem.region(ptr).contains(0), mem.region(ptr).len() <= isize::MAX,
    ensures bytes.len() > 0,
        first_nul(mem.region(ptr),bytes.len() - 1),
        bytes@ == mem.region(ptr).take(bytes.len() as int),
{ include!(concat!(env!("RUST_EXEC_TAIL"), "/from_ptr.rs")) }

fn without_nul(bytes: &[u8]) -> (body: &[u8])
    requires bytes.len() > 0,
    ensures body@ == bytes@.drop_last(),
{ include!(concat!(env!("RUST_EXEC_TAIL"), "/without_nul.rs")) }

pub(super) open spec fn slot<M: Memory>(mem: &M, argv: usize, i: int) -> usize {
    mem.slots()[(argv + SLOT * i) as usize]
}

pub(super) open spec fn reached<M: Memory>(mem: &M, argv: usize, i: int) -> bool {
    forall|j:int| 0 <= j < i ==> #[trigger] slot(mem,argv,j) != 0
}

pub(super) open spec fn admitted<M: Memory>(saved: Saved, mem: &M) -> bool {
    &&& 0 <= saved.count() <= isize::MAX
    &&& saved.count() > 0 ==> saved.argv % SLOT == 0
    &&& SLOT * saved.count() <= isize::MAX
    &&& saved.argv + SLOT * saved.count() <= usize::MAX
    &&& forall|i:int| 0 <= i < saved.count() && reached(mem,saved.argv,i) ==> {
        let p = slot(mem,saved.argv,i);
        &&& #[trigger] mem.slots().contains_key((saved.argv + SLOT * i) as usize)
        &&& p != 0 ==> mem.region(p).contains(0) && mem.region(p).len() <= isize::MAX
    }
}

pub(super) open spec fn original<M: Memory>(saved: Saved, mem: &M, words: Seq<Vec<u8>>) -> bool {
    &&& words.len() <= saved.count()
    &&& words.len() < saved.count() ==> slot(mem,saved.argv,words.len() as int) == 0
    &&& entries(mem,saved.argv,byte_words(words))
}

pub(super) open spec fn byte_words(words: Seq<Vec<u8>>) -> Seq<Seq<u8>> { words.map_values(|w:Vec<u8>| w@) }

pub(super) open spec fn entries<M: Memory>(mem: &M, base: usize, words: Seq<Seq<u8>>) -> bool {
    forall|i:int| 0 <= i < words.len() ==> {
        let p = slot(mem,base,i);
        let word = #[trigger] words[i];
        &&& p != 0
        &&& first_nul(mem.region(p),word.len() as int)
        &&& word == mem.region(p).take(word.len() as int)
    }
}

// Linux receives envp as a pointer. Its successful kernel read observes this
// ordered sequence, including duplicate entries and entries without '='.
pub(super) open spec fn terminated<M: Memory>(mem: &M, base: usize, words: Seq<Seq<u8>>) -> bool {
    &&& entries(mem,base,words)
    &&& base != 0 && base % SLOT == 0 && base + SLOT * words.len() <= usize::MAX
    &&& forall|i:int| 0 <= i <= words.len() ==> #[trigger] mem.slots().contains_key((base + SLOT * i) as usize)
    &&& slot(mem,base,words.len() as int) == 0
}

pub(super) proof fn same_environment<M: Memory>(mem: &M, base: usize, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    requires terminated(mem,base,a), terminated(mem,base,b),
    ensures a == b,
{
    if a.len() < b.len() { let word = b[a.len() as int]; assert(slot(mem,base,a.len() as int) != 0); }
    if b.len() < a.len() { let word = a[b.len() as int]; assert(slot(mem,base,b.len() as int) != 0); }
    assert(a.len() == b.len());
    assert forall|i:int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        let bytes = mem.region(slot(mem,base,i));
        let left = a[i].len() as int;
        let right = b[i].len() as int;
        assert(first_nul(bytes,left) && first_nul(bytes,right));
        if left < right { assert(bytes[left] != 0); }
        if right < left { assert(bytes[right] != 0); }
    }
    assert(a =~= b);
}

// The only environment view consistent with the addressed C strings.
pub(super) open spec fn environment<M: Memory>(mem: &M, base: usize) -> Seq<Seq<u8>> {
    choose|words: Seq<Seq<u8>>| terminated(mem,base,words)
}

pub(super) proof fn observes_environment<M: Memory>(mem: &M, base: usize, words: Seq<Seq<u8>>)
    requires terminated(mem,base,words),
    ensures environment(mem,base) == words,
{
    assert(exists|xs:Seq<Seq<u8>>| terminated(mem,base,xs));
    same_environment(mem,base,words,environment(mem,base));
}

pub(super) proof fn no_nul<M: Memory>(mem: &M, base: usize, words: Seq<Seq<u8>>, i: int)
    requires entries(mem,base,words), 0 <= i < words.len(),
    ensures crate::command_runtime::nul_free(words[i]),
{
    let bytes = mem.region(slot(mem,base,i));
    assert forall|j:int| 0 <= j < words[i].len() implies #[trigger] words[i][j] != 0 by { assert(bytes[j] != 0); }
}

pub(super) fn copy<M: Memory>(saved: &Saved, mem: &M) -> (words: Vec<Vec<u8>>)
    requires admitted(*saved,mem),
    ensures original(*saved,mem,words@),
{
    let (argc,argv) = saved.coordinates();
    let mut words: Vec<Vec<u8>> = Vec::with_capacity(argc as usize);
    let mut i = 0usize;
    while i < argc as usize
        invariant argc == saved.count(), argv == saved.argv, admitted(*saved,mem),
            words.len() == i <= argc, reached(mem,argv,i as int),
            entries(mem,argv,byte_words(words@)),
        decreases argc - i,
    {
        let ghost prior = words@;
        let ghost address = (argv + SLOT * i) as usize;
        proof {
            assert(SLOT == 8) by (compute);
            assert(argv + 8 * (i as int) <= usize::MAX);
            assert(mem.slots().contains_key(address));
        }
        include!(concat!(env!("RUST_EXEC_TAIL"), "/native_argv_word.rs"));
        proof {
            let region = mem.region(slot(mem,argv,i as int));
            assert(words@.drop_last() =~= prior);
            assert(words@.last()@ =~= region.take(words@.last()@.len() as int));
            assert forall|k:int| 0 <= k < byte_words(words@).len() implies {
                let p = slot(mem,argv,k);
                let word = #[trigger] byte_words(words@)[k];
                &&& p != 0
                &&& first_nul(mem.region(p),word.len() as int)
                &&& word == mem.region(p).take(word.len() as int)
            } by {
                assert(byte_words(words@)[k] == words@[k]@);
                if k < i { assert(byte_words(prior)[k] == words@[k]@); }
            }
        }
        i += 1;
    }
    words
}

} // verus!
