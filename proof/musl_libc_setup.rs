//! The initial environment, auxv and ordinary TLS setup of the pinned CRT.

use super::{Aux, WORD, ordinary_entry};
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

    pub(super) enum LinuxEffect {
        SetFs(u64),
        SetClearTid(u64),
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

#[verus_spec(pair => ensures
    if key == AT_HWCAP { pair == (key, data & 0x03ff_ffff_ffffu64) }
    else if key == AT_HWCAP2 { pair == (key, data & 0x81ff_f81f_807f_ffffu64) }
    else if key == AT_HWCAP3 || key == AT_HWCAP4 { pair == (AT_IGNORE, 0u64) }
    else { pair == (key, data) },
    (pair.0 == 0) == (key == 0),
)]
fn aarch64_capability_pair(key: usize, data: u64) -> (usize, u64) {
    let mut tag = key;
    let mut value = data;
    proof! {
        assert(!((2u64.wrapping_mul(1u64 << 63u32)).wrapping_sub(1u64 << 42u32)) == 0x03ff_ffff_ffffu64) by(bit_vector);
        assert(!((2u64.wrapping_mul(1u64 << 30u32)).wrapping_sub(1u64 << 23u32)
            | (2u64.wrapping_mul(1u64 << 42u32)).wrapping_sub(1u64 << 37u32)
            | (2u64.wrapping_mul(1u64 << 62u32)).wrapping_sub(1u64 << 57u32)) == 0x81ff_f81f_807f_ffffu64) by(bit_vector);
    }
    include!(concat!(env!("MUSL_STARTUP"), "/aarch64_aux_pair.rs"));
    (tag, value)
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
    trait ThreadSetup {
        spec {
            type Projection;
            spec fn observed(&self) -> Self::Projection;
            spec fn effects(&self) -> Seq<LinuxEffect>;
            spec fn task_tid(&self) -> i32;
        }
        fn thread_area(&mut self, tp: u64, above: bool) -> (r: i32) {
            ensures final(self).observed() == old(self).observed(),
                final(self).task_tid() == old(self).task_tid(),
                if above { r == 0 && final(self).effects() == old(self).effects() }
                else { r <= 0 && final(self).effects() == old(self).effects().push(LinuxEffect::SetFs(tp)) },
        }
        fn set_clear_tid(&mut self, lock: u64) -> (tid: i32) {
            ensures final(self).observed() == old(self).observed(),
                tid == old(self).task_tid(),
                final(self).effects() == old(self).effects().push(LinuxEffect::SetClearTid(lock)),
        }
    }
}

#[verus_spec(thread =>
    requires td + PTHREAD <= u64::MAX,
    ensures final(io).observed() == old(io).observed(), above ==> thread is Some,
        thread is Some ==> thread == Some(old(io).task_tid()),
        final(io).effects() == (if above { old(io).effects() }
            else { old(io).effects().push(LinuxEffect::SetFs(td)) })
            + (if thread is Some { seq![LinuxEffect::SetClearTid(lock)] } else { Seq::empty() }),
)]
fn install_tp<I: ThreadSetup>(io: &mut I, td: u64, above: bool, lock: u64) -> Option<i32> {
    let tp = if above { td + PTHREAD } else { td };
    let r = include!(concat!(env!("MUSL_STARTUP"), "/thread_area.rs"));
    if include!(concat!(env!("MUSL_STARTUP"), "/thread_error.rs")) {
        proof! { assert(io.effects() + Seq::empty() =~= io.effects()); }
        return None;
    }
    proof_decl! { let ghost prefix = io.effects(); }
    let id = include!(concat!(env!("MUSL_STARTUP"), "/clear_tid.rs"));
    proof! { assert(prefix + seq![LinuxEffect::SetClearTid(lock)] =~= io.effects()); }
    Some(id)
}

// A failed TLS installation traps before the ordinary return. Valid local
// memory accesses around the calls preserve the same external projection.
#[verus_spec(report =>
    requires image & 7 == 0, mem & 7 == 0, mem + BUILTIN <= u64::MAX,
        stop@ < auxv@.len(), stop@ % 2 == 0, auxv@[stop@ as int] == 0,
        forall|i: int| 0 <= i < stop@ && i % 2 == 0 ==> #[trigger] auxv@[i] != 0,
        ordinary_entry(credentials(auxv@, stop@ as int)),
    ensures final(io).observed() == old(io).observed(), above ==> report.0 is Some,
        report.0 is Some ==> report.0 == Some(old(io).task_tid()),
        report.1 == aux_value(auxv@, stop@ as int, AT_PAGESZ),
        final(io).effects() == (if above { old(io).effects() }
            else { old(io).effects().push(LinuxEffect::SetFs((mem + 48) as u64)) })
            + (if report.0 is Some { seq![LinuxEffect::SetClearTid(lock)] } else { Seq::empty() }),
)]
fn ordinary_libc_setup<I: ThreadSetup>(
    io: &mut I,
    auxv: &[usize],
    stop: Ghost<usize>,
    image: u64,
    mem: u64,
    above: bool,
    lock: u64,
) -> (Option<i32>, usize) {
    let (ordinary, page) = ordinary_and_page(auxv, stop);
    let (td, _, _) = tls_storage(image, mem, above);
    let installed = include!(concat!(env!("MUSL_STARTUP"), "/tls_install.rs"));
    proof! { assert(ordinary); }
    (installed, page)
}
