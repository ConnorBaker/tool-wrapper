//! Unix std launch-error packet representation.

use vstd::prelude::*;

pub(super) const EINVAL: i32 = 22;

verus! {
    pub(super) open spec fn unsigned(errno: i32) -> u32 { #[verifier::truncate] (errno as u32) }
    pub(super) open spec fn low(x: u32) -> u8 { #[verifier::truncate] (x as u8) }

    pub(super) open spec fn put(x: u32) -> Seq<u8> {
        seq![low(x >> 24), low(x >> 16), low(x >> 8), low(x)]
    }

    pub(super) open spec fn get(a: u8, b: u8, c: u8, d: u8) -> i32 {
        #[verifier::truncate]
        (((a as u32) << 24 | (b as u32) << 16 | (c as u32) << 8 | d as u32) as i32)
    }

    pub(super) open spec fn packet(bytes: Seq<u8>, errno: i32) -> bool {
        bytes == put(unsigned(errno)) + seq![b'N', b'O', b'E', b'X']
    }

    pub(super) open spec fn os_errno(raw: Option<i32>) -> i32 {
        match raw { Some(e) => e, None => EINVAL }
    }
}

verus! {
    pub(super) open spec fn packet_errno(bytes: Seq<u8>) -> i32 {
        get(bytes[0],bytes[1],bytes[2],bytes[3])
    }
    pub(super) open spec fn valid_packet_footer(bytes: Seq<u8>) -> bool {
        bytes.skip(4) == seq![b'N', b'O', b'E', b'X']
    }

    pub(super) proof fn packet_roundtrip(bytes: Seq<u8>, original: i32)
        requires packet(bytes, original),
        ensures packet_errno(bytes) == original, valid_packet_footer(bytes),
    {
        let u = unsigned(original);
        assert(get(low(u >> 24), low(u >> 16), low(u >> 8), low(u)) == u as i32)
            by (bit_vector);
        assert(unsigned(original) as i32 == original) by (bit_vector);
        assert(bytes.skip(4) =~= seq![b'N', b'O', b'E', b'X']);
    }
}
