//! Ordered initializers of the pinned static Linux executable entry point.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish};
use vstd::prelude::*;

verus! {
    pub(super) const WORD: usize = 8;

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

    spec fn table(first: usize, end: usize, len: nat) -> bool {
        first % WORD == 0 && end == first as int + len * WORD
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
    trait Runtime {
        spec {
            spec fn image(&self) -> Seq<usize>;
            spec fn log(&self) -> Seq<Event>;
        }
        fn libc_init(&mut self, envp: usize, argv: usize) -> (r: ()) {
            ensures final(self).image() == old(self).image(),
                final(self).log() == old(self).log().push(Event::LibcInit(envp, argv)),
        }
        fn secure_stdio(&mut self) -> (r: ()) {
            ensures final(self).image() == old(self).image(),
                final(self).log() == old(self).log().push(Event::SecureStdio),
        }
        fn legacy_init(&mut self) -> (r: ()) {
            ensures final(self).image() == old(self).image(),
                final(self).log() == old(self).log().push(Event::LegacyInit),
        }
        fn constructor(&mut self, address: usize, first: usize) -> (r: ()) {
            requires first <= address, (address - first) % (WORD as int) == 0,
                (address - first) / (WORD as int) < old(self).image().len(),
            ensures final(self).image() == old(self).image(), final(self).log() == old(self).log().push(
                Event::Constructor(address, old(self).image()[(address - first) / (WORD as int)])),
        }
        // This is the handoff. C invokes exit only if Rust main returns.
        fn rust_main(&mut self, argc: u32, argv: usize, envp: usize) -> (r: ()) {
            ensures final(self).image() == old(self).image(),
                final(self).log() == old(self).log().push(Event::RustMain(argc, argv, envp)),
        }
    }
}

#[verus_spec(r => ensures r == ordinary_entry(aux),)]
fn ordinary(aux: Aux) -> bool {
    include!(concat!(env!("MUSL_STARTUP"), "/ordinary.rs"))
}

#[verus_spec(
    requires table(first, end, old(io).image().len()),
    ensures final(io).image() == old(io).image(),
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
        invariant io.image() == old(io).image(), table(first, end, io.image().len()),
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
    requires argv + argc as int * WORD + WORD <= usize::MAX,
        old(io).log() == prefix(aux, argv, (argv + argc as int * WORD + WORD) as usize),
        table(first, end, old(io).image().len()),
    ensures final(io).image() == old(io).image(),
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

#[verus_spec(
    requires old(io).log().len() == 0, argv + argc as int * WORD + WORD <= usize::MAX,
        table(first, end, old(io).image().len()),
    ensures final(io).image() == old(io).image(),
        reached_rust(final(io).log(), old(io).image(), first, aux, argc, argv, (argv + argc as int * WORD + WORD) as usize),
)]
fn libc_start_main<I: Runtime>(
    io: &mut I,
    argc: u32,
    argv: usize,
    aux: Aux,
    first: usize,
    end: usize,
) {
    include!(concat!(env!("MUSL_STARTUP"), "/libc_start.rs"));
}

#[verus_spec(
    requires old(io).log().len() == 0, count <= i32::MAX as u32,
        p + (count as int + 2) * WORD <= usize::MAX,
        table(first, end, old(io).image().len()),
    ensures final(io).image() == old(io).image(),
        reached_rust(final(io).log(), old(io).image(), first, aux, count, (p + WORD) as usize,
            (p + (count as int + 2) * WORD) as usize),
)]
fn static_start<I: Runtime>(io: &mut I, p: usize, count: u32, aux: Aux, first: usize, end: usize) {
    include!(concat!(env!("MUSL_STARTUP"), "/start.rs"));
}

verus! {
    // The retained Rust pointer can occur anywhere in the linked table. The
    // law names its physical slot and orders the exact call before C main.
    pub(super) proof fn saved_invocation_order(log: Seq<Event>, image: Seq<usize>, first: usize, aux: Aux,
        argc: u32, argv: usize, envp: usize, save: usize, index: int)
        requires reached_rust(log, image, first, aux, argc, argv, envp),
            0 <= index < image.len(), image[index] == save,
            forall|i: int| 0 <= i < image.len() && i != index ==> #[trigger] image[i] != save,
        ensures
            log[2 + (if ordinary_entry(aux) { 0int } else { 1int }) + index]
                == Event::Constructor((first + index * WORD) as usize, save),
            log.last() == Event::RustMain(argc, argv, envp),
            forall|i: int| 0 <= i < log.len() && ((#[trigger] log[i]) matches Event::Constructor(_, f) && f == save)
                ==> i == 2 + (if ordinary_entry(aux) { 0int } else { 1int }) + index,
    {
        let base = prefix(aux, argv, envp).len() + 1;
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
