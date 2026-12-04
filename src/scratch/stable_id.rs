//! Compute the reproducible scratch identifier from NUL-delimited byte fields.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const OFFSET: u64 = 14_695_981_039_346_656_037;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PRIME: u64 = 1_099_511_628_211;

verus! {
    pub open spec fn fnv(state: u64, bytes: Seq<u8>) -> u64 {
        bytes.fold_left(state, |h:u64, b:u8| (h ^ b as u64).wrapping_mul(1_099_511_628_211))
    }

    pub open spec fn hex_at(value: u64, index: int) -> char {
        let digit = ((value >> ((15-index)*4) as u32) & 15) as u8;
        (if digit < 10 { (48+digit) as u8 } else { (87+digit) as u8 }) as char
    }
}

/// A deterministic FNV-1a identifier for a sequence of NUL-free fields.
/// Fields containing NUL can be indistinguishable from multiple shorter fields.
pub struct StableId(u64);

verus! {
    impl StableId {
        pub closed spec fn value(&self) -> u64 { self.0 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StableId {
    /// Seed the identifier with its first field, usually a namespace prefix.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(id => ensures id.value() == fnv(14_695_981_039_346_656_037,prefix@.push(0)),))]
    pub fn new(prefix: &[u8]) -> Self {
        let mut id = Self(OFFSET);
        id.push(prefix);
        id
    }

    /// Add a field followed by its NUL delimiter.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).value() == fnv(old(self).value(),bytes@.push(0)),
    ))]
    pub fn push(&mut self, bytes: &[u8]) {
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant self.0 == fnv(old(self).value(),bytes@.take(iter.index())),
        ))]
        for &byte in bytes {
            self.0 = (self.0 ^ u64::from(byte)).wrapping_mul(PRIME);
            proof! { assert(bytes@.take(iter.index()+1).drop_last() =~= bytes@.take(iter.index())); }
        }
        proof! { assert(bytes@.take(bytes@.len() as int) =~= bytes@); assert(bytes@.push(0).drop_last() =~= bytes@); }
        proof! { let h = self.0; assert((h ^ 0u64) == h) by(bit_vector); }
        self.0 = self.0.wrapping_mul(PRIME);
    }

    /// Return the current identifier as 16 lowercase hexadecimal digits.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(text =>
        ensures text@.len() == 16, forall|j:int| 0 <= j < 16 ==> #[trigger] text@[j] == hex_at(self.value(),j),
    ))]
    pub fn finish(&self) -> String {
        let mut text = String::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant text@.len() == i,
                forall|j:int| 0 <= j < i ==> #[trigger] text@[j] == hex_at(self.value(),j),
        ))]
        for i in 0..16u32 {
            let shifted = self.0 >> ((15 - i) * 4);
            proof! { assert((shifted & 15u64) <= 15u64) by(bit_vector); }
            let digit = (shifted & 15) as u8;
            let base = if digit < 10 { b'0' } else { b'a' - 10 };
            text.push((base + digit) as char);
        }
        text
    }
}
