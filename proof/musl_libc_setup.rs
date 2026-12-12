//! The initial environment, auxv and ordinary TLS setup of the pinned CRT.

use super::{Aux, WORD, ordinary_entry};
use crate::native_arguments::Memory;
use vstd::prelude::*;

verus! {
    const AUX_CNT: usize = include!(concat!(env!("MUSL_STARTUP"), "/aux_cap.rs"));
    const AT_PAGESZ: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_PAGESZ.rs"));
    const AT_UID: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_UID.rs"));
    const AT_EUID: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_EUID.rs"));
    const AT_GID: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_GID.rs"));
    const AT_EGID: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_EGID.rs"));
    const AT_SECURE: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_SECURE.rs"));
    const AT_IGNORE: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_IGNORE.rs"));
    const AT_HWCAP: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_HWCAP.rs"));
    const AT_HWCAP2: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_HWCAP2.rs"));
    const AT_HWCAP3: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_HWCAP3.rs"));
    const AT_HWCAP4: usize = include!(concat!(env!("MUSL_STARTUP"), "/at_HWCAP4.rs"));

    spec fn aux_value(words: Seq<usize>, end: int, tag: usize) -> usize
        decreases end,
    {
        if end < 2 { 0 } else if words[end - 2] == tag { words[end - 1] }
        else { aux_value(words, end - 2, tag) }
    }

    spec fn credentials(words: Seq<usize>, end: int) -> Aux {
        Aux {
            uid: aux_value(words, end, AT_UID), euid: aux_value(words, end, AT_EUID),
            gid: aux_value(words, end, AT_GID), egid: aux_value(words, end, AT_EGID),
            secure: aux_value(words, end, AT_SECURE),
        }
    }

    const GAP: u64 = 16;
    const PTHREAD: u64 = 200;
    const BUILTIN: u64 = 336;

    pub(crate) enum ThreadEffect {
        TpidrEl0(u64,(usize,Seq<usize>)),
        SetFs(u64,i32),
        SetTidAddress(u64,i32,(usize,Seq<usize>)),
    }
}

#[verus_spec(addresses =>
    requires envp@.len() > stop@, envp@[stop@ as int] == 0,
        forall|i: int| 0 <= i < stop@ ==> #[trigger] envp@[i] != 0,
        env_address + (stop@ as int + 1) * WORD <= usize::MAX,
    ensures addresses.0 == env_address,
        addresses.1 == env_address + (stop@ as int + 1) * WORD,
)]
pub(super) fn environment_addresses(
    env_address: usize,
    envp: &[usize],
    stop: Ghost<usize>,
) -> (usize, usize) {
    let environ = include!(concat!(env!("MUSL_STARTUP"), "/environ.rs"));
    let mut i: usize = 0;
    #[verus_spec(
        invariant i <= stop@ < envp@.len(), envp@[stop@ as int] == 0,
            forall|j: int| 0 <= j < stop@ ==> #[trigger] envp@[j] != 0,
        decreases stop@ - i,
    )]
    while include!(concat!(env!("MUSL_STARTUP"), "/env_more.rs")) {
        include!(concat!(env!("MUSL_STARTUP"), "/env_step.rs"));
    }
    (
        environ,
        include!(concat!(env!("MUSL_STARTUP"), "/aux_at.rs")),
    )
}

#[verus_spec(aux =>
    requires stop@ < auxv@.len(), stop@ % 2 == 0, auxv@[stop@ as int] == 0,
        forall|i: int| 0 <= i < stop@ && i % 2 == 0 ==> #[trigger] auxv@[i] != 0,
    ensures forall|tag: int| 0 <= tag < AUX_CNT ==> #[trigger] aux@[tag] ==
        (if tag == 0 { 0usize } else { aux_value(auxv@, stop@ as int, tag as usize) }),
)]
fn decode_aux(auxv: &[usize], stop: Ghost<usize>) -> [usize; AUX_CNT] {
    let mut aux = [0; AUX_CNT];
    let mut i: usize = 0;
    #[verus_spec(
        invariant i <= stop@ < auxv@.len(), i % 2 == 0, stop@ % 2 == 0,
            auxv@[stop@ as int] == 0,
            forall|j: int| 0 <= j < stop@ && j % 2 == 0 ==> #[trigger] auxv@[j] != 0,
            forall|tag: int| 0 <= tag < AUX_CNT ==> #[trigger] aux@[tag] ==
                (if tag == 0 { 0usize } else { aux_value(auxv@, i as int, tag as usize) }),
        decreases stop@ - i,
    )]
    while include!(concat!(env!("MUSL_STARTUP"), "/aux_more.rs")) {
        proof_decl! { let ghost before = aux@; let ghost at = i; }
        proof! {
            assert(i < stop@);
            assert(i + 2 <= stop@);
        }
        include!(concat!(env!("MUSL_STARTUP"), "/aux_store.rs"));
        include!(concat!(env!("MUSL_STARTUP"), "/aux_step.rs"));
        proof! {
            assert forall|tag: int| 0 <= tag < AUX_CNT implies #[trigger] aux@[tag] ==
                (if tag == 0 { 0usize } else { aux_value(auxv@, i as int, tag as usize) }) by {
                assert(aux_value(auxv@, i as int, tag as usize) == (
                    if auxv@[at as int] == tag { auxv@[at + 1] }
                    else { aux_value(auxv@, at as int, tag as usize) }
                ));
                if auxv@[at as int] != tag { assert(aux@[tag] == before[tag]); }
            }
        }
    }
    aux
}

// The ordinary branch uses the snapshot even when TLS setup has modified
// capabilities in the original auxv.
#[verus_spec(report =>
    requires stop@ < auxv@.len(), stop@ % 2 == 0, auxv@[stop@ as int] == 0,
        forall|i: int| 0 <= i < stop@ && i % 2 == 0 ==> #[trigger] auxv@[i] != 0,
    ensures report.0 == ordinary_entry(credentials(auxv@, stop@ as int)),
        report.1 == aux_value(auxv@, stop@ as int, AT_PAGESZ),
)]
fn ordinary_and_page(auxv: &[usize], stop: Ghost<usize>) -> (bool, usize) {
    let aux = decode_aux(auxv, stop);
    let profile = Aux {
        uid: aux[AT_UID],
        euid: aux[AT_EUID],
        gid: aux[AT_GID],
        egid: aux[AT_EGID],
        secure: aux[AT_SECURE],
    };
    (
        super::ordinary(profile),
        include!(concat!(env!("MUSL_STARTUP"), "/aux_page.rs")),
    )
}

#[verus_spec(bits => requires lo <= hi < 64,
    ensures bits == (2u64.wrapping_mul(1u64 << hi)).wrapping_sub(1u64 << lo),
)]
fn bitrange(lo: u32, hi: u32) -> u64 {
    (2u64.wrapping_mul(1u64 << hi)).wrapping_sub(1u64 << lo)
}

verus! {
    #[verifier::opaque]
    spec fn allowed(key:usize, data:u64) -> (usize,u64) {
        if key == AT_HWCAP { (key, data & 0x03ff_ffff_ffffu64) }
        else if key == AT_HWCAP2 { (key, data & 0x81ff_f81f_807f_ffffu64) }
        else if key == AT_HWCAP3 || key == AT_HWCAP4 { (AT_IGNORE, 0u64) }
        else { (key, data) }
    }

    spec fn terminated(a:Seq<usize>) -> bool {
        &&& a.len() > 0 && (a.len()-1)%2 == 0 && a.last() == 0
        &&& forall|i:int| 0 <= i < a.len()-1 && i%2 == 0 ==> #[trigger] a[i] != 0
    }

    spec fn masked(before:Seq<usize>, after:Seq<usize>, stop:int) -> bool {
        &&& after.len() == before.len()
        &&& forall|j:int| 0 <= j < stop && j%2 == 0 ==>
            (after[j],after[j+1] as u64) == #[trigger] allowed(before[j],before[j+1] as u64)
        &&& forall|j:int| stop <= j < before.len() ==> #[trigger] after[j] == before[j]
    }
}

#[verus_spec(pair => ensures pair == allowed(key,data), pair.1 <= data,
    (pair.0 == 0) == (key == 0),
)]
fn aarch64_capability_pair(key: usize, data: u64) -> (usize, u64) {
    let mut tag = key;
    let mut value = data;
    proof! {
        reveal(allowed);
        assert(data & 0x03ff_ffff_ffffu64 <= data && data & 0x81ff_f81f_807f_ffffu64 <= data) by(bit_vector);
        assert(!((2u64.wrapping_mul(1u64 << 63u32)).wrapping_sub(1u64 << 42u32)) == 0x03ff_ffff_ffffu64) by(bit_vector);
        assert(!((2u64.wrapping_mul(1u64 << 30u32)).wrapping_sub(1u64 << 23u32)
            | (2u64.wrapping_mul(1u64 << 42u32)).wrapping_sub(1u64 << 37u32)
            | (2u64.wrapping_mul(1u64 << 62u32)).wrapping_sub(1u64 << 57u32)) == 0x81ff_f81f_807f_ffffu64) by(bit_vector);
    }
    include!(concat!(env!("MUSL_STARTUP"), "/aarch64_aux_pair.rs"));
    (tag, value)
}

#[verus_spec(
    requires terminated(old(auxv)@),
    ensures masked(old(auxv)@,final(auxv)@,old(auxv)@.len()-1),
)]
fn aarch64_capabilities(auxv: &mut [usize]) {
    let mut i = include!(concat!(env!("MUSL_STARTUP"), "/aarch64_aux_first.rs"));
    #[verus_spec(
        invariant terminated(old(auxv)@), i < auxv.len(), i%2 == 0,
            masked(old(auxv)@,auxv@,i as int),
        decreases auxv.len()-i,
    )]
    while include!(concat!(env!("MUSL_STARTUP"), "/aarch64_aux_more.rs")) {
        proof_decl! { let ghost previous = auxv@; let ghost at = i; }
        proof! {
            assert(i < auxv.len()-1);
            assert(i+2 < auxv.len());
        }
        let (tag, value) = aarch64_capability_pair(auxv[i], auxv[i + 1] as u64);
        auxv[i] = tag;
        auxv[i + 1] = value as usize;
        include!(concat!(env!("MUSL_STARTUP"), "/aarch64_aux_stride.rs"));
        proof! {
            assert forall|j:int| 0 <= j < i && j%2 == 0 implies
                (auxv@[j],auxv@[j+1] as u64) == #[trigger] allowed(old(auxv)@[j],old(auxv)@[j+1] as u64) by {
                if j != at { assert(j+1 < at); assert(previous[j] == auxv@[j]); }
            }
        }
    }
    proof! { assert(i == auxv.len()-1) by { assert(old(auxv)@[i as int] == 0); } }
}

// The exact linked PT_TLS has a zero-length template and an aligned 24-byte
// memory extent. Its aligned built-in backing outlives the initial thread.
#[verus_spec(shape =>
    requires image & 7 == 0,
    ensures shape.0 == if above { 264u64 } else { 248u64 },
        shape.1 == if above { 16u64 } else { 24u64 },
        !shape.2,
)]
fn tls_shape(image: u64, above: bool) -> (u64, u64, bool) {
    let align = 8u64;
    let size = 24u64;
    proof! {
        assert((0u64.wrapping_sub(size).wrapping_sub(image)) & 7u64 == 0) by(bit_vector)
            requires image & 7 == 0, size == 24, align == 8;
        assert(image.wrapping_sub(GAP) & 7u64 == 0) by(bit_vector)
            requires image & 7 == 0, GAP == 16, align == 8;
    }
    let size = include!(concat!(env!("MUSL_STARTUP"), "/tls_size_pad.rs"));
    let offset = if above {
        include!(concat!(env!("MUSL_STARTUP"), "/tls_offset_pad.rs"))
    } else {
        size
    };
    let above_offset = if above { offset } else { 0 };
    let tls_size = include!(concat!(env!("MUSL_STARTUP"), "/tls_size.rs"));
    proof! {
        assert((271u64 & !7u64) == 264u64) by(bit_vector);
        assert((255u64 & !7u64) == 248u64) by(bit_vector);
    }
    (
        tls_size,
        offset,
        include!(concat!(env!("MUSL_STARTUP"), "/tls_needs_mapping.rs")),
    )
}

#[verus_spec(layout =>
    requires image & 7 == 0, mem & 7 == 0, mem + BUILTIN <= u64::MAX,
    ensures
        layout.0 + PTHREAD <= mem + BUILTIN, layout.0 >= mem,
        layout.1 + 2 * WORD <= mem + BUILTIN, layout.1 >= mem,
        layout.2 + 24 <= mem + BUILTIN, layout.2 >= mem,
        if above {
            layout.0 == mem && layout.2 == mem + 216 && layout.1 == mem + 248 &&
            layout.0 + PTHREAD <= layout.2 && layout.2 + 24 <= layout.1
        } else {
            layout.1 == mem && layout.2 == mem + 24 && layout.0 == mem + 48 &&
            layout.1 + 2 * WORD <= layout.2 && layout.2 + 24 <= layout.0
        },
)]
fn tls_storage(image: u64, mem: u64, above: bool) -> (u64, u64, u64) {
    let (tls_size, offset, _) = tls_shape(image, above);
    if above {
        proof! {
            assert(0u64.wrapping_sub(mem.wrapping_add(PTHREAD)) & 7u64 == 0) by(bit_vector)
                requires mem & 7 == 0, PTHREAD == 200;
        }
        let dtv = include!(concat!(env!("MUSL_STARTUP"), "/tls_dtv_above.rs"));
        let td = include!(concat!(env!("MUSL_STARTUP"), "/tls_td_above.rs"));
        (
            td,
            dtv,
            include!(concat!(env!("MUSL_STARTUP"), "/tls_template_above.rs")),
        )
    } else {
        proof! {
            assert(mem.wrapping_add(48) & 7u64 == 0) by(bit_vector) requires mem & 7 == 0;
        }
        let td = include!(concat!(env!("MUSL_STARTUP"), "/tls_td_below.rs"));
        (
            td,
            mem,
            include!(concat!(env!("MUSL_STARTUP"), "/tls_template_below.rs")),
        )
    }
}

proof_trait! {
    pub(crate) trait ThreadSetup {
        spec {
            type Projection;
            spec fn observed(&self) -> Self::Projection;
            spec fn effects(&self) -> Seq<ThreadEffect>;
            spec fn task_tid(&self) -> i32;
            spec fn clear_tid(&self) -> Option<u64>;
            spec fn auxiliary(&self) -> (usize,Seq<usize>);
        }
        fn auxiliary_words(&mut self) -> (words:&mut [usize]) {
            ensures words@ == old(self).auxiliary().1,
                final(self).auxiliary() == (old(self).auxiliary().0,final(words)@),
                final(self).observed() == old(self).observed(),
                final(self).effects() == old(self).effects(),
                final(self).task_tid() == old(self).task_tid(),
                final(self).clear_tid() == old(self).clear_tid(),
        }
        fn thread_area(&mut self, tp: u64, above: bool) -> (r: i32) {
            ensures final(self).observed() == old(self).observed(),
                final(self).task_tid() == old(self).task_tid(),
                final(self).auxiliary() == old(self).auxiliary(),
                final(self).clear_tid() == old(self).clear_tid(),
                if above { r == 0 && final(self).effects() == old(self).effects().push(ThreadEffect::TpidrEl0(tp,old(self).auxiliary())) }
                else { r <= 0 && final(self).effects() == old(self).effects().push(ThreadEffect::SetFs(tp,r)) },
        }
        fn set_clear_tid(&mut self, lock: u64) -> (tid: i32) {
            ensures final(self).observed() == old(self).observed(),
                final(self).auxiliary() == old(self).auxiliary(),
                final(self).task_tid() == old(self).task_tid(),
                registration(old(self).clear_tid(),final(self).clear_tid(),lock,old(self).task_tid(),tid),
                final(self).effects() == old(self).effects().push(ThreadEffect::SetTidAddress(lock,tid,old(self).auxiliary())),
        }
    }
}

verus! {
    // Linux registration or an intercepted, returning errno without installation.
    pub(crate) open spec fn registration(before:Option<u64>, after:Option<u64>,
        lock:u64, task:i32, raw:i32) -> bool {
        if raw < 0 { raw >= -4095 && after == before }
        else { raw == task && raw > 0 && after == Some(lock) }
    }

    spec fn thread_effects<I:ThreadSetup>(initial:&I, result:&I,
        td:u64, above:bool, lock:u64, thread:Option<i32>) -> bool {
        let before = initial.effects();
        let after = result.effects();
        let a = initial.auxiliary();
        let b = result.auxiliary();
        &&& initial.task_tid() == result.task_tid()
        &&& a.0 == b.0
        &&& if above { masked(a.1,b.1,a.1.len()-1) } else { b.1 == a.1 }
        &&& match thread {
            None => !above && initial.clear_tid() == result.clear_tid() &&
                after == before.push(after.last()) &&
                (after.last() matches ThreadEffect::SetFs(address,r) && address == td && r < 0),
            Some(id) => registration(initial.clear_tid(),result.clear_tid(),lock,initial.task_tid(),id)
                && after == before.push(if above { ThreadEffect::TpidrEl0((td+PTHREAD) as u64,a) }
                    else { ThreadEffect::SetFs(td,0) }).push(ThreadEffect::SetTidAddress(lock,id,b)),
        }
    }
}

#[verus_spec(thread =>
    requires td + PTHREAD <= u64::MAX, terminated(old(io).auxiliary().1),
    ensures final(io).observed() == old(io).observed(), above ==> thread is Some,
        thread_effects(old(io),final(io),td,above,lock,thread),
)]
fn install_tp<I: ThreadSetup>(io: &mut I, td: u64, above: bool, lock: u64) -> Option<i32> {
    let tp = if above { td + PTHREAD } else { td };
    let r = include!(concat!(env!("MUSL_STARTUP"), "/thread_area.rs"));
    if above {
        aarch64_capabilities(io.auxiliary_words());
    }
    if include!(concat!(env!("MUSL_STARTUP"), "/thread_error.rs")) {
        return None;
    }
    let id = include!(concat!(env!("MUSL_STARTUP"), "/clear_tid.rs"));
    Some(id)
}

// A failed TLS installation traps before the ordinary return. Valid local
// memory accesses around the calls preserve the same external projection.
#[verus_spec(report =>
    requires image & 7 == 0, mem & 7 == 0, mem + BUILTIN <= u64::MAX,
        terminated(old(io).auxiliary().1),
        stop@ == old(io).auxiliary().1.len()-1,
        ordinary_entry(credentials(old(io).auxiliary().1, old(io).auxiliary().1.len()-1)),
    ensures final(io).observed() == old(io).observed(), above ==> report.0 is Some,
        report.1 == aux_value(old(io).auxiliary().1, old(io).auxiliary().1.len()-1, AT_PAGESZ),
        thread_effects(old(io),final(io),if above { mem } else { (mem+48) as u64 },above,lock,report.0),
)]
fn ordinary_libc_setup<I: ThreadSetup>(
    io: &mut I,
    stop: Ghost<usize>,
    image: u64,
    mem: u64,
    above: bool,
    lock: u64,
) -> (Option<i32>, usize) {
    let auxv = io.auxiliary_words();
    let (ordinary, page) = ordinary_and_page(auxv, stop);
    let (td, _, _) = tls_storage(image, mem, above);
    let installed = include!(concat!(env!("MUSL_STARTUP"), "/tls_install.rs"));
    proof! { assert(ordinary); }
    (installed, page)
}

verus! {
    // The stack frame is an entry snapshot. ThreadSetup lends the live auxv.
    #[derive(Clone,Copy)]
    pub(crate) struct Loader<'a> {
        pub(crate) environment: &'a [usize],
        pub(crate) image: u64,
        pub(crate) mem: u64,
        pub(crate) lock: u64,
    }

    spec fn at<M:Memory>(memory:&M, base:int, words:Seq<usize>) -> bool {
        &&& base + words.len() * WORD <= usize::MAX
        &&& forall|i:int| 0 <= i < words.len() ==> {
            let p = (base + i * WORD) as usize;
            memory.slots().contains_key(p) && memory.slots()[p] == #[trigger] words[i]
        }
    }

    impl Loader<'_> {
        pub(crate) closed spec fn valid<M:Memory>(self, memory:&M, envp:usize, aux:Aux, live:(usize,Seq<usize>)) -> bool {
            let e = self.environment@;
            let a = live.1;
            &&& live.0 == envp + e.len()*WORD
            &&& at(memory,envp as int,e) && at(memory,envp + e.len()*WORD,a)
            &&& e.len() > 0 && e.last() == 0
            &&& forall|i:int| 0 <= i < e.len()-1 ==> #[trigger] e[i] != 0
            &&& terminated(a)
            &&& aux == credentials(a,a.len()-1) && ordinary_entry(aux)
            &&& self.image & 7 == 0 && self.mem & 7 == 0 && self.mem + BUILTIN <= u64::MAX
        }
    }

    pub(crate) struct Setup<I> {
        pub(crate) kernel:I,
        pub(crate) environ:usize,
        pub(crate) auxp:usize,
        // None means FS setup failed before the syscall. Some includes raw errno.
        pub(crate) tid_reply:Option<i32>,
        pub(crate) page:usize,
    }

    impl<I:ThreadSetup> Setup<I> {
        pub(crate) proof fn preserved(self,initial:I,loader:Loader,envp:usize,above:bool)
            requires self.from(initial,loader,envp,above),
            ensures self.kernel.observed()==initial.observed(),
                self.tid_reply is None ==> initial.effects().len() < self.kernel.effects().len() &&
                    (self.kernel.effects().last() matches ThreadEffect::SetFs(_,raw) && raw < 0),
        {}


        pub(crate) closed spec fn from(self, initial:I, loader:Loader, envp:usize, above:bool) -> bool {
            &&& self.kernel.observed() == initial.observed()
            &&& self.environ == envp && self.auxp == envp + loader.environment@.len()*WORD
            &&& self.auxp == initial.auxiliary().0
            &&& self.page == aux_value(initial.auxiliary().1,initial.auxiliary().1.len()-1,AT_PAGESZ)
            &&& above ==> self.tid_reply is Some
            &&& thread_effects(&initial,&self.kernel,
                if above { loader.mem } else { (loader.mem + 48) as u64 },above,loader.lock,self.tid_reply)
        }
    }

    pub(crate) fn setup<I:ThreadSetup,M:Memory>(io:I,loader:Loader,envp:usize,above:bool,
        Ghost(memory):Ghost<M>,Ghost(aux):Ghost<Aux>) -> (r:Setup<I>)
        requires loader.valid(&memory,envp,aux,io.auxiliary()),
        ensures r.from(io,loader,envp,above), r.kernel.observed() == io.observed(),
            r.environ == envp, above ==> r.tid_reply is Some,
    {
        let mut kernel = io;
        let (environ,auxp) = environment_addresses(envp,loader.environment,
            Ghost((loader.environment@.len()-1) as usize));
        let stop = Ghost((io.auxiliary().1.len()-1) as usize);
        let (tid_reply,page) = ordinary_libc_setup(&mut kernel,stop,loader.image,loader.mem,above,loader.lock);
        Setup { kernel, environ, auxp, tid_reply, page }
    }
}
