//! Ordered initializers of the pinned static Linux executable entry point.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish};
use vstd::prelude::*;

#[verus_verify]
#[path = "initializer_table.rs"]
pub(super) mod initializer_table;

use initializer_table::binding;
pub(super) use initializer_table::{WORD, table};

#[verus_verify]
#[path = "musl_libc_setup.rs"]
pub(super) mod libc_setup;

#[verus_verify]
#[path = "rust_startup.rs"]
pub(crate) mod rust_startup;

verus! {
    const WIDTH: usize = 24;

    #[derive(Clone, Copy)]
    pub(super) struct Aux {
        pub(super) uid: usize,
        pub(super) euid: usize,
        pub(super) gid: usize,
        pub(super) egid: usize,
        pub(super) secure: usize,
    }

    pub(super) enum Event {
        LibcInit(usize, usize),
        SecureStdio,
        LegacyInit,
        Constructor(usize, usize),
        RustMain(u32, usize, usize),
    }

    pub(super) open spec fn ordinary_entry(aux: Aux) -> bool {
        aux.uid == aux.euid && aux.gid == aux.egid && aux.secure == 0
    }

    spec fn calls(log: Seq<Event>, image: Seq<usize>, first: usize, base: int, count: int) -> bool {
        &&& 0 <= base <= log.len()
        &&& 0 <= count <= image.len()
        &&& log.len() == base + count
        &&& forall|i: int| base <= i < base + count ==> #[trigger] log[i]
            == Event::Constructor((first + (i - base) * WORD) as usize, image[i - base])
    }

    spec fn prefix(aux: Aux, argv: usize, envp: usize) -> Seq<Event> {
        let init = seq![Event::LibcInit(envp, argv)];
        if ordinary_entry(aux) { init } else { init.push(Event::SecureStdio) }
    }

    pub(super) closed spec fn reached_rust(log: Seq<Event>, image: Seq<usize>, first: usize,
        aux: Aux, argc: u32, argv: usize, envp: usize) -> bool {
        let pre = prefix(aux, argv, envp);
        let base = pre.len() as int + 1;
        &&& first + image.len() * WORD <= usize::MAX
        &&& log.len() == base + image.len() + 1
        &&& log.take(pre.len() as int) == pre
        &&& log[pre.len() as int] == Event::LegacyInit
        &&& calls(log.drop_last(), image, first, base, image.len() as int)
        &&& log.last() == Event::RustMain(argc, argv, envp)
    }
}

proof_trait! {
    pub(super) trait Runtime {
        spec {
            spec fn image(&self) -> Seq<usize>;
            spec fn log(&self) -> Seq<Event>;
            spec fn ready(&self) -> bool;
            spec fn accepts(&self, envp:usize, aux:Aux) -> bool;
            spec fn trapped(&self) -> bool;
            type Frame;
            spec fn frame(&self) -> Self::Frame;
        }
        fn libc_init(&mut self, envp: usize, argv: usize, aux: Aux) -> (r: bool) {
            requires old(self).ready(), old(self).log().len() == 0,
                old(self).accepts(envp,aux),
            ensures final(self).image() == old(self).image(),
                if r { final(self).ready() } else { final(self).trapped() },
                final(self).frame() == old(self).frame(),
                final(self).log() == old(self).log().push(Event::LibcInit(envp, argv)),
        }
        fn secure_stdio(&mut self) -> (r: ()) {
            requires old(self).ready(), old(self).log().len() > 0,
            ensures final(self).image() == old(self).image(),
                final(self).ready(), final(self).frame() == old(self).frame(),
                final(self).log() == old(self).log().push(Event::SecureStdio),
        }
        fn legacy_init(&mut self) -> (r: ()) {
            requires old(self).ready(), old(self).log().len() > 0,
            ensures final(self).image() == old(self).image(),
                final(self).ready(), final(self).frame() == old(self).frame(),
                final(self).log() == old(self).log().push(Event::LegacyInit),
        }
        fn constructor(&mut self, address: usize, first: usize) -> (r: ()) {
            requires old(self).ready(), old(self).log().len() > 0, first <= address, (address - first) % (WORD as int) == 0,
                (address - first) / (WORD as int) < old(self).image().len(),
            ensures final(self).ready(), final(self).frame() == old(self).frame(), final(self).image() == old(self).image(), final(self).log() == old(self).log().push(
                Event::Constructor(address, old(self).image()[(address - first) / (WORD as int)])),
        }
        // This is the handoff. C invokes exit only if Rust main returns.
        fn rust_main(&mut self, argc: u32, argv: usize, envp: usize) -> (r: ()) {
            requires old(self).ready(), old(self).log().len() > 0,
            ensures final(self).image() == old(self).image(),
                final(self).ready(), final(self).frame() == old(self).frame(),
                final(self).log() == old(self).log().push(Event::RustMain(argc, argv, envp)),
        }
    }
}

#[verus_spec(r => ensures r == ordinary_entry(aux),)]
fn ordinary(aux: Aux) -> bool {
    include!(concat!(env!("MUSL_STARTUP"), "/ordinary.rs"))
}

#[verus_spec(
    requires old(io).ready(), old(io).log().len() > 0, table(first, end, old(io).image().len()),
    ensures final(io).ready(), final(io).frame() == old(io).frame(), final(io).image() == old(io).image(),
        final(io).log().take(old(io).log().len() as int) == old(io).log(),
        final(io).log()[old(io).log().len() as int] == Event::LegacyInit,
        calls(final(io).log(), old(io).image(), first, old(io).log().len() as int + 1, old(io).image().len() as int),
)]
fn libc_start_init<I: Runtime>(io: &mut I, first: usize, end: usize) {
    include!(concat!(env!("MUSL_STARTUP"), "/legacy.rs"));
    let mut a: usize = include!(concat!(env!("MUSL_STARTUP"), "/first.rs"));
    proof_decl! {
        let ghost base = old(io).log().len() as int + 1;
        let ghost mut index = 0int;
    }
    proof! { assert(io.log().take(base - 1) =~= old(io).log()); }
    #[verus_spec(
        invariant io.ready(), io.frame() == old(io).frame(), io.image() == old(io).image(), table(first, end, io.image().len()),
            base > 0, calls(io.log(), io.image(), first, base, index), a == first as int + index * WORD,
            io.log().take(base - 1) == old(io).log(), io.log()[base - 1] == Event::LegacyInit,
        decreases end as int - a,
    )]
    while include!(concat!(env!("MUSL_STARTUP"), "/range.rs")) {
        proof_decl! { let ghost before = io.log(); }
        proof! {
            assert(index < io.image().len());
            lemma_mod_multiples_vanish(index, 0, WORD as int);
            lemma_fundamental_div_mod(a - first, WORD as int);
            assert((a - first) / (WORD as int) == index);
        }
        include!(concat!(env!("MUSL_STARTUP"), "/call.rs"));
        include!(concat!(env!("MUSL_STARTUP"), "/stride.rs"));
        proof! {
            assert(io.log().drop_last() =~= before);
            assert(io.log().take(base - 1) =~= before.take(base - 1));
            index = index + 1;
        }
    }
}

#[verus_spec(
    requires old(io).ready(), argv + argc as int * WORD + WORD <= usize::MAX,
        old(io).log() == prefix(aux, argv, (argv + argc as int * WORD + WORD) as usize),
        table(first, end, old(io).image().len()),
    ensures final(io).ready(), final(io).frame() == old(io).frame(), final(io).image() == old(io).image(),
        reached_rust(final(io).log(), old(io).image(), first, aux, argc, argv, (argv + argc as int * WORD + WORD) as usize),
)]
fn libc_start_main_stage2<I: Runtime>(
    io: &mut I,
    argc: u32,
    argv: usize,
    first: usize,
    end: usize,
    aux: Aux,
) {
    include!(concat!(env!("MUSL_STARTUP"), "/stage2.rs"));
}

#[verus_spec(ok =>
    requires old(io).accepts((argv + argc as int * WORD + WORD) as usize,aux),
        old(io).ready(), old(io).log().len() == 0, argv + argc as int * WORD + WORD <= usize::MAX,
        table(first, end, old(io).image().len()),
    ensures final(io).frame() == old(io).frame(), final(io).image() == old(io).image(),
        if ok { final(io).ready() && reached_rust(final(io).log(), old(io).image(), first, aux, argc, argv, (argv + argc as int * WORD + WORD) as usize) } else {
            final(io).trapped() && final(io).log() == seq![Event::LibcInit((argv + argc as int * WORD + WORD) as usize,argv)]
        },
)]
fn libc_start_main<I: Runtime>(
    io: &mut I,
    argc: u32,
    argv: usize,
    aux: Aux,
    first: usize,
    end: usize,
) -> bool {
    include!(concat!(env!("MUSL_STARTUP"), "/libc_start.rs"))
}

#[verus_spec(ok =>
    requires old(io).accepts((p + (count as int + 2) * WORD) as usize,aux),
        old(io).ready(), old(io).log().len() == 0, count <= i32::MAX as u32,
        p + (count as int + 2) * WORD <= usize::MAX,
        table(first, end, old(io).image().len()),
    ensures final(io).frame() == old(io).frame(), final(io).image() == old(io).image(),
        if ok { final(io).ready() && reached_rust(final(io).log(), old(io).image(), first, aux, count, (p + WORD) as usize,
            (p + (count as int + 2) * WORD) as usize) } else {
            final(io).trapped() && final(io).log() == seq![Event::LibcInit((p + (count as int + 2) * WORD) as usize,(p + WORD) as usize)]
        },
)]
pub(super) fn static_start<I: Runtime>(
    io: &mut I,
    p: usize,
    count: u32,
    aux: Aux,
    first: usize,
    end: usize,
) -> bool {
    include!(concat!(env!("MUSL_STARTUP"), "/start.rs"))
}

// Static PIE uses the same libc entry after relocating the image. __dls2
// still receives the original stack pointer and passes the same coordinates.
#[verus_spec(ok =>
    requires old(io).accepts((sp + (count as int + 2) * WORD) as usize,aux),
        old(io).ready(), old(io).log().len() == 0, count <= i32::MAX as u32,
        sp + (count as int + 2) * WORD <= usize::MAX,
        table(first, end, old(io).image().len()),
    ensures final(io).frame() == old(io).frame(), final(io).image() == old(io).image(),
        if ok { final(io).ready() && reached_rust(final(io).log(), old(io).image(), first, aux, count, (sp + WORD) as usize,
            (sp + (count as int + 2) * WORD) as usize) } else {
            final(io).trapped() && final(io).log() == seq![Event::LibcInit((sp + (count as int + 2) * WORD) as usize,(sp + WORD) as usize)]
        },
)]
pub(super) fn pie_start<I: Runtime>(
    io: &mut I,
    sp: usize,
    count: u32,
    aux: Aux,
    first: usize,
    end: usize,
) -> bool {
    include!(concat!(env!("MUSL_STARTUP"), "/pie_start.rs"))
}

#[verus_spec(base =>
    requires dynv == bias + dynamic_offset,
    ensures base == bias,
)]
fn load_base(dynv: usize, dynamic_offset: usize, bias: usize) -> usize {
    include!(concat!(env!("MUSL_STARTUP"), "/load_base.rs"))
}

#[verus_spec(write =>
    requires base + offset <= usize::MAX, base + addend <= usize::MAX,
    ensures write.0 == base + offset, write.1 == base + addend,
)]
fn relative(base: usize, offset: usize, addend: usize) -> (usize, usize) {
    include!(concat!(env!("MUSL_STARTUP"), "/relative.rs"))
}

// The linked-image check establishes that every record in the immutable
// table is relative. Interpret an ELF record load through the input slice
// and the corresponding memory store as an event with its actual operands.
#[verus_spec(writes =>
    requires size == records@.len() * WIDTH,
        base + table + size <= usize::MAX,
        forall|i: int| 0 <= i < records@.len() ==> {
            let record = #[trigger] records@[i];
            base + record.0 <= usize::MAX && base + record.1 <= usize::MAX
        },
    ensures writes@.len() == records@.len(),
        forall|i: int| 0 <= i < records@.len() ==> {
            let write = #[trigger] writes@[i];
            write.0 == base + records@[i].0 && write.1 == base + records@[i].1
        },
)]
fn relocate(
    base: usize,
    table: usize,
    size: usize,
    records: &[(usize, usize)],
) -> Vec<(usize, usize)> {
    let mut rel = include!(concat!(env!("MUSL_STARTUP"), "/rela_first.rs"));
    let first = rel;
    let mut rel_size = size;
    let mut writes: Vec<(usize, usize)> = Vec::new();
    #[verus_spec(
        invariant first == base + table, base + table + size <= usize::MAX,
            size == records@.len() * WIDTH,
            writes@.len() <= records@.len(), rel_size == size - writes@.len() * WIDTH,
            rel == first + writes@.len() * WIDTH,
            forall|i: int| 0 <= i < records@.len() ==> {
                let record = #[trigger] records@[i];
                base + record.0 <= usize::MAX && base + record.1 <= usize::MAX
            },
            forall|i: int| 0 <= i < writes@.len() ==> {
                let write = #[trigger] writes@[i];
                write.0 == base + records@[i].0 && write.1 == base + records@[i].1
            },
        decreases rel_size,
    )]
    while include!(concat!(env!("MUSL_STARTUP"), "/rela_range.rs")) {
        proof! {
            assert(rel_size != 0);
            assert(writes@.len() < records@.len());
            assert(rel_size >= WIDTH);
            assert(rel + WIDTH <= first + size);
            lemma_mod_multiples_vanish(writes@.len() as int, 0, WIDTH as int);
            lemma_fundamental_div_mod(rel - first, WIDTH as int);
            assert((rel - first) / (WIDTH as int) == writes@.len());
        }
        let (offset, addend) = records[(rel - first) / WIDTH];
        writes.push(relative(base, offset, addend));
        include!(concat!(env!("MUSL_STARTUP"), "/rela_stride.rs"));
    }
    proof! {
        assert(rel_size == 0);
        assert(writes@.len() == records@.len());
    }
    writes
}

verus! {
    pub(super) struct Pie<'a> {
        pub(super) bias: usize,
        pub(super) dynamic: usize,
        pub(super) dynamic_offset: usize,
        pub(super) table_offset: usize,
        pub(super) table_size: usize,
        pub(super) records: &'a [(usize,usize)],
        pub(super) init_offset: usize,
        pub(super) targets: &'a [usize],
        pub(super) capture_offset: usize,
    }

    // The linked records and the CRT writes describe the same layout in
    // different coordinates. Nothing may rewrite a word or the input table.
    pub(super) open spec fn installs(rows:Seq<(usize,usize)>, table:int, size:usize,
        first:int, words:Seq<usize>) -> bool {
        &&& 0<=first && first + words.len()*WORD <= usize::MAX
        &&& forall|i:int| 0<=i<rows.len() ==> {
            let address = (#[trigger] rows[i]).0;
            address + WORD <= table || table + size <= address
        }
        &&& forall|i:int,j:int| 0<=i<j<rows.len() ==> {
            let a = (#[trigger] rows[i]).0;
            let b = (#[trigger] rows[j]).0;
            a + WORD <= b || b + WORD <= a
        }
        &&& forall|i:int| 0<=i<words.len() ==>
            rows.contains(((first + i*WORD) as usize, #[trigger] words[i]))
    }

    impl<'a> Pie<'a> {
        pub(super) closed spec fn linked(&self, capture:int) -> bool {
            &&& self.dynamic == self.bias + self.dynamic_offset
            &&& self.bias % WORD == 0 && self.init_offset % WORD == 0
            &&& self.table_size == self.records@.len() * WIDTH
            &&& self.bias + self.table_offset + self.table_size <= usize::MAX
            &&& self.bias + self.init_offset + self.targets@.len() * WORD <= usize::MAX
            &&& forall|i:int| 0 <= i < self.records@.len() ==> {
                let (offset,addend) = #[trigger] self.records@[i];
                &&& self.bias + offset + WORD <= usize::MAX && self.bias + addend <= usize::MAX
                &&& offset % WORD == 0
                &&& offset + WORD <= self.table_offset || self.table_offset + self.table_size <= offset
            }
            &&& forall|i:int,j:int| 0<=i<j<self.records@.len() ==>
                (#[trigger] self.records@[i]).0 != (#[trigger] self.records@[j]).0
            &&& forall|i:int| 0<=i<self.targets@.len() ==> self.records@.contains(
                ((self.init_offset + i*WORD) as usize, #[trigger] self.targets@[i]))
            &&& binding(self.targets@,capture,self.capture_offset)
        }
    }

    // Project the CRT's actual writes at the constructor slots identified
    // by the linked-image check.
    #[verifier::loop_isolation(false)]
    pub(super) fn relocated_initializers(pie:&Pie, Ghost(capture):Ghost<int>)
        -> (loaded:(Vec<usize>,usize,usize,usize,Ghost<Seq<(usize,usize)>>))
        requires pie.linked(capture),
        ensures
            loaded.0@.len() == pie.targets@.len(),
            installs(loaded.4@,pie.bias + pie.table_offset,pie.table_size,loaded.1 as int,loaded.0@),
            table(loaded.1,loaded.2,loaded.0@.len()),
            loaded.1 == pie.bias + pie.init_offset,
            loaded.3 == pie.bias + pie.capture_offset,
            binding(loaded.0@,capture,loaded.3),
            forall|i:int| 0 <= i < loaded.0@.len() ==> #[trigger] loaded.0@[i] == pie.bias + pie.targets@[i],
    {
        let base = load_base(pie.dynamic,pie.dynamic_offset,pie.bias);
        let writes = relocate(base,pie.table_offset,pie.table_size,pie.records);
        let first = base + pie.init_offset;
        let mut words = Vec::new();
        for i in 0..pie.targets.len()
            invariant
                words@.len() == i,
                forall|j:int| 0 <= j < i ==> #[trigger] words@[j] == base + pie.targets@[j],
        {
            words.push(base + pie.targets[i]);
        }
        proof {
            lemma_fundamental_div_mod(base as int,WORD as int);
            lemma_mod_multiples_vanish((base / WORD) as int, pie.init_offset as int, WORD as int);
            assert(first % WORD == 0);
            assert forall|i:int| 0<=i<words.len() implies
                writes@.contains(((first + i*WORD) as usize, #[trigger] words@[i])) by {
                let row = ((pie.init_offset + i*WORD) as usize,pie.targets@[i]);
                let k = choose|k:int| 0<=k<pie.records@.len() && pie.records@[k]==row;
                assert(writes@[k]==((first + i*WORD) as usize,words@[i]));
            }
        }
        let save = base + pie.capture_offset;
        let end = first + words.len() * WORD;
        (words,first,end,save,Ghost(writes@))
    }

    // The retained Rust pointer can occur anywhere in the linked table. The
    // law names its physical slot and orders the exact call before C main.
    pub(super) proof fn saved_invocation_order(log: Seq<Event>, image: Seq<usize>, first: usize, aux: Aux,
        argc: u32, argv: usize, envp: usize, save: usize, index: int)
        requires reached_rust(log, image, first, aux, argc, argv, envp),
            binding(image,index,save),
        ensures
            0 <= 2 + (if ordinary_entry(aux) { 0int } else { 1int }) + index < log.len(),
            log[2 + (if ordinary_entry(aux) { 0int } else { 1int }) + index]
                == Event::Constructor((first + index * WORD) as usize, save),
            log[0] == Event::LibcInit(envp,argv),
            log.last() == Event::RustMain(argc, argv, envp),
            forall|i: int| 0 <= i < log.len() && ((#[trigger] log[i]) matches Event::Constructor(_, f) && f == save)
                ==> i == 2 + (if ordinary_entry(aux) { 0int } else { 1int }) + index,
    {
        let base = prefix(aux, argv, envp).len() + 1;
        assert(log.take(base - 1)[0] == log[0]);
        assert forall|i: int| base <= i < log.len() - 1 implies #[trigger] log[i]
            == Event::Constructor((first + (i - base) * WORD) as usize, image[i - base]) by {
            assert(log.drop_last()[i] == log[i]);
        }
        assert forall|i: int| 0 <= i < base - 1 implies !((#[trigger] log[i]) is Constructor) by {
            assert(log.take(base - 1)[i] == log[i]);
        }
    }

    // Observe only the standard descriptors and SIGPIPE when interpreting the
    // primitive effects. A secure startup can change the descriptor projection.
    pub(super) proof fn inherited_at_capture<S>(log: Seq<Event>, observed: Seq<S>, image: Seq<usize>,
        first: usize, aux: Aux, argc: u32, argv: usize, envp: usize, save: usize, index: int)
        requires
            reached_rust(log, image, first, aux, argc, argv, envp), ordinary_entry(aux),
            0 <= index < image.len(), image[index] == save, observed.len() == log.len() + 1,
            forall|i: int| 0 <= i < index + 2 && !((#[trigger] log[i]) is SecureStdio)
                ==> observed[i] == observed[i + 1],
        ensures log[index + 2] == Event::Constructor((first + index * WORD) as usize, save),
            observed[index + 2] == observed[0],
    {
        assert(log.take(1) == seq![Event::LibcInit(envp, argv)]);
        assert(log[1] == Event::LegacyInit);
        assert(calls(log.drop_last(), image, first, 2, image.len() as int));
        assert forall|i: int| 0 <= i < index + 2 implies #[trigger] observed[i] == observed[i + 1] by {
            if i == 0 {
                assert(log.take(1)[0] == log[0]);
            } else if i >= 2 {
                assert(log.drop_last()[i] == log[i]);
                assert(log[i] == Event::Constructor((first + (i - 2) * WORD) as usize, image[i - 2]));
            }
            assert(!(log[i] is SecureStdio));
        }
        assert(log.drop_last()[index + 2] == log[index + 2]);
        assert(log.drop_last()[index + 2] == Event::Constructor((first + index * WORD) as usize, image[index]));
        preserved(observed, index + 2);
    }

    proof fn preserved<S>(observed: Seq<S>, target: int)
        requires 0 <= target < observed.len(),
            forall|i: int| 0 <= i < target ==> #[trigger] observed[i] == observed[i + 1],
        ensures observed[target] == observed[0],
        decreases target,
    {
        if target > 0 {
            preserved(observed, target - 1);
            assert(observed[target - 1] == observed[target]);
        }
    }
}
