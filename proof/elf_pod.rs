//! Exercise the pinned unsafe conversions with the three native ELF record types.

use object::LittleEndian;
use object::elf::{FileHeader64, ProgramHeader64, SectionHeader64};
use object::pod::{Pod, from_bytes, slice_from_bytes};

fn check<T: Pod>(bytes: &[u8], count: usize) {
    let width = size_of::<T>();
    assert_eq!(align_of::<T>(), 1);
    let one = from_bytes::<T>(bytes);
    assert_eq!(one.is_ok(), width <= bytes.len());
    if let Ok((record, tail)) = one {
        assert_eq!(std::ptr::from_ref(record).cast::<u8>(), bytes.as_ptr());
        assert_eq!(tail.as_ptr(), bytes.as_ptr().wrapping_add(width));
        assert_eq!(tail.len(), bytes.len() - width);
    }

    let fits = count <= bytes.len() / width;
    let many = slice_from_bytes::<T>(bytes, count);
    assert_eq!(many.is_ok(), fits);
    if let Ok((records, tail)) = many {
        let size = count * width;
        assert_eq!(records.len(), count);
        assert_eq!(records.as_ptr().cast::<u8>(), bytes.as_ptr());
        assert_eq!(tail.as_ptr(), bytes.as_ptr().wrapping_add(size));
        assert_eq!(tail.len(), bytes.len() - size);
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn native_pod_borrows_prefix_and_tail() {
    let storage = kani::arbitrary::any_slice_ref_unbounded::<u8>();
    kani::assume(storage.len() < (1usize << 47));
    let at: usize = kani::any();
    kani::assume(at <= storage.len());
    let bytes = &storage[at..];
    let count: usize = kani::any();
    let kind = kani::any::<u8>() % 3;
    match kind {
        0 => check::<FileHeader64<LittleEndian>>(bytes, count),
        1 => check::<SectionHeader64<LittleEndian>>(bytes, count),
        _ => check::<ProgramHeader64<LittleEndian>>(bytes, count),
    }

    kani::cover!(
        at > 0 && bytes.len() == 0 && count == 0,
        "empty typed borrow at allocation end"
    );
    kani::cover!(
        at % 2 == 1 && count == 2 && bytes.len() > 128,
        "odd offset with nonempty typed prefix and tail"
    );
    kani::cover!(
        count == 1 && bytes.len() == if kind == 2 { 56 } else { 64 },
        "nonempty typed prefix with empty tail"
    );
    kani::cover!(count == usize::MAX, "overflowing typed count");
}
