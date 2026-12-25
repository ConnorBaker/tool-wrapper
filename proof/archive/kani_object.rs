//! Check the byte addresses returned by the archive API.

#[kani::proof]
#[kani::unwind(17)]
fn inline_thin_member_borrows_its_field() {
    let first = b'a' + (kani::any::<u8>() & 15);
    let second = if kani::any() {
        b' '
    } else {
        0x80 | kani::any::<u8>()
    };
    super::object_cases::inline(first, second);
}

#[kani::proof]
#[kani::unwind(16)]
fn thin_name_table_borrows_the_encoded_offset() {
    let at = usize::from(kani::any::<u8>() % 10);
    let x = b'a' + kani::any::<u8>() % 26;
    let y = b'a' + kani::any::<u8>() % 26;
    super::object_cases::table(x, y, at);
}

#[kani::proof]
#[kani::unwind(15)]
fn member_date_borrows_trimmed_field() {
    let raw: super::header::Raw = kani::any();
    let header = super::MemberHeader { fields: &raw };
    let field = &raw[16..28];
    let nonblank = |byte: u8| !matches!(byte, 9 | 10 | 12 | 13 | 32);
    let start = (0..12).find(|&index| nonblank(field[index])).unwrap_or(12);
    let end = (start..12)
        .rfind(|&index| nonblank(field[index]))
        .map_or(start, |index| index + 1);
    let date = header.date();
    assert_eq!(date.len(), end - start);
    assert!(std::ptr::eq(date.as_ptr(), field[start..].as_ptr()));
    for index in 0..date.len() {
        assert_eq!(date[index], field[start + index]);
    }
}
