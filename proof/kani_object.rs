//! Bounded checks of the pinned object reader on GNU thin archives.

use memchr::{memchr as pinned_byte, memchr2 as pinned_either};

// Kani's GOTO backend cannot execute memchr's SIMD intrinsics. Only the
// CPU-dispatched search is replaced, with memchr's own portable backend.
fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
    memchr::arch::all::memchr::One::new(needle).find(bytes)
}

fn find_either(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
    memchr::arch::all::memchr::Two::new(a, b).find(bytes)
}

#[kani::proof]
#[kani::stub(self::pinned_byte, find_byte)]
#[kani::stub(self::pinned_either, find_either)]
#[kani::unwind(5)]
fn object_inline_thin_member_borrows_its_header_name() {
    let first = b'a' + (kani::any::<u8>() & 15);
    let second = if kani::any() {
        b' '
    } else {
        0x80 | kani::any::<u8>()
    };
    super::object_cases::inline(first, second);
}

#[kani::proof]
#[kani::stub(self::pinned_byte, find_byte)]
#[kani::stub(self::pinned_either, find_either)]
// Validating the single-digit reference trims fourteen trailing header spaces.
#[kani::unwind(16)]
fn object_thin_name_table_borrows_the_encoded_file_offset() {
    let at = usize::from(kani::any::<u8>() % 10);
    let x = b'a' + kani::any::<u8>() % 26;
    let y = b'a' + kani::any::<u8>() % 26;
    super::object_cases::table(x, y, at);
}
