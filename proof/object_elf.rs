//! Check the ELF wire coordinates, borrowing and positioned metadata requests.

use crate::artifact::{Artifact, ElfHeaderVersion, elf, object_header, object_row, table_driver};
use rustix::io::Errno;
use std::cell::Cell;
use std::fs::File;
use std::io;
use std::mem::ManuallyDrop;
use std::os::fd::{AsRawFd, FromRawFd};

const DESCRIPTOR: i32 = 42;

fn model_file() -> ManuallyDrop<File> {
    // This handle exists only in the model. The descriptor is never inspected,
    // read or closed by the kernel.
    ManuallyDrop::new(unsafe { File::from_raw_fd(DESCRIPTOR) })
}

fn unexpected_metadata_read(_: &File, _: u64, _: u64) -> io::Result<Vec<u8>> {
    panic!("an empty or out-of-bounds request reached the file")
}

#[kani::proof]
#[kani::stub(crate::artifact::read_owned, unexpected_metadata_read)]
#[kani::unwind(7)]
fn positioned_elf_metadata_checks_bounds_before_reading() {
    let size: u64 = kani::any();
    let at: u64 = kani::any();
    let count: u64 = kani::any();
    let fits = u128::from(at) + u128::from(count) <= u128::from(size);
    kani::assume(count == 0 || !fits);
    let handle = model_file();
    let mut file = Artifact {
        file: &handle,
        size,
    };
    let mut storage = Vec::new();
    let result = table_driver::window(&mut file, at, count, &mut storage);
    if fits {
        assert!(result.is_ok_and(|bytes| bytes.is_empty()));
    } else {
        assert!(result.is_err());
    }
    kani::cover!(
        count == 0 && at == size && size == u64::MAX,
        "empty read at the largest logical EOF"
    );
    kani::cover!(
        u128::from(at) + u128::from(count) > u128::from(u64::MAX),
        "unrepresentable end"
    );
}

// Each adapter result must borrow from the actual allocation, even
// when two tables at different file offsets contain identical bytes.
thread_local! {
    static LAST: Cell<Option<(u64,u64,*const u8)>> = const { Cell::new(None) };
}

fn successful_read(file: &File, at: u64, len: u64) -> io::Result<Vec<u8>> {
    assert_eq!(file.as_raw_fd(), DESCRIPTOR);
    let input = kani::arbitrary::any_slice_mut_unbounded::<u8>();
    assert!(len > 0);
    kani::assume(input.len() as u64 == len);
    let bytes = input.to_vec();
    assert!(LAST.replace(Some((at, len, bytes.as_ptr()))).is_none());
    Ok(bytes)
}

#[kani::proof]
#[kani::stub(crate::artifact::read_owned, successful_read)]
#[kani::unwind(6)]
fn window_preserves_the_positioned_allocation() {
    let handle = model_file();
    let size: u64 = kani::any();
    let mut source = Artifact {
        file: &handle,
        size,
    };
    let at: u64 = kani::any();
    let count: u64 = kani::any();
    kani::assume(
        count > 0
            && count <= isize::MAX as u64
            && u128::from(at) + u128::from(count) <= u128::from(size),
    );
    let mut storage = Vec::new();
    let slice = table_driver::window(&mut source, at, count, &mut storage).unwrap();
    assert_eq!(slice.len() as u64, count);
    assert_eq!(LAST.take(), Some((at, count, slice.as_ptr())));
    kani::cover!(
        count > u64::from(u32::MAX) && at > u64::from(u32::MAX),
        "large file interval"
    );
}

#[derive(Clone, Copy)]
enum ReadTail {
    Data,
    Eof,
    Errno(i32),
}

thread_local! {
    static SHORT_READ: Cell<Option<(u64, u8, ReadTail)>> = const { Cell::new(None) };
}

fn partial_positioned_read(file: &File, into: &mut [u8], at: u64) -> io::Result<usize> {
    assert!(file.as_raw_fd() == DESCRIPTOR);
    let (start, step, tail) = SHORT_READ.get().unwrap();
    SHORT_READ.set(Some((start, step + 1, tail)));
    match step {
        0 | 1 => {
            assert!((at, into.len()) == (start, 3));
            if step == 0 {
                return Err(io::Error::from_raw_os_error(Errno::INTR.raw_os_error()));
            }
            into[0] = 5;
            Ok(1)
        }
        2 => {
            assert!((at, into.len()) == (start + 1, 2));
            match tail {
                ReadTail::Data => {
                    into.copy_from_slice(&[6, 7]);
                    Ok(2)
                }
                ReadTail::Eof => Ok(0),
                ReadTail::Errno(errno) => Err(io::Error::from_raw_os_error(errno)),
            }
        }
        _ => panic!("positioned read continued after a terminal outcome"),
    }
}

#[kani::proof]
#[kani::stub(<File as std::os::unix::fs::FileExt>::read_at, partial_positioned_read)]
#[kani::unwind(6)]
fn native_elf_read_retries_and_finishes_the_requested_bytes() {
    let at: u64 = kani::any();
    kani::assume(at <= u64::MAX - 3);
    let tail = if kani::any() {
        ReadTail::Data
    } else if kani::any() {
        ReadTail::Eof
    } else {
        let errno = kani::any();
        kani::assume(errno != Errno::INTR.raw_os_error());
        ReadTail::Errno(errno)
    };
    SHORT_READ.set(Some((at, 0, tail)));
    let result = crate::artifact::read_owned(&model_file(), at, 3);
    match (tail, result) {
        (ReadTail::Data, Ok(bytes)) => {
            assert!(bytes == [5, 6, 7]);
        }
        (ReadTail::Eof, Err(error)) => {
            assert!(error.kind() == io::ErrorKind::UnexpectedEof);
        }
        (ReadTail::Errno(errno), Err(error)) => {
            assert!(error.raw_os_error() == Some(errno));
        }
        _ => panic!("unexpected result from the exact read"),
    };
    assert!(SHORT_READ.get().unwrap().1 == 3);
    kani::cover!(
        matches!(tail, ReadTail::Data),
        "short read completes after EINTR"
    );
    kani::cover!(matches!(tail, ReadTail::Eof), "EOF after a partial read");
    kani::cover!(
        matches!(tail, ReadTail::Errno(_)),
        "OS error after a partial read"
    );
}

fn word<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    bytes[at..at + N].try_into().unwrap()
}

#[kani::proof]
#[kani::unwind(4)]
fn records_borrow_each_wire_row() {
    let data = kani::arbitrary::any_slice_ref_unbounded::<u8>();
    kani::assume(!data.is_empty() && data.len() < 1usize << 47);
    let bytes = &data[1..];
    kani::assume(bytes.len().is_multiple_of(64));
    let rows = table_driver::records(bytes);
    assert_eq!(rows.len(), bytes.len() / 64);
    assert_eq!(rows.as_ptr().cast::<u8>(), bytes.as_ptr());
    if !rows.is_empty() {
        let i: usize = kani::any();
        let j: usize = kani::any();
        kani::assume(i < rows.len() && j < 64);
        assert!(std::ptr::eq(&rows[i][j], &bytes[64 * i + j]));
        assert_eq!(rows[i][j], bytes[64 * i + j]);
        kani::cover!(
            i > u16::MAX as usize && j == 63,
            "unaligned record beyond the direct count"
        );
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn object_elf64_section_fields_match_wire_bytes() {
    // Every 64-byte record, including values that the editor must reject.
    let bytes: [u8; 64] = kani::any();
    let row = &bytes;
    let name = u32::from_le_bytes(word(&bytes, 0));
    let kind = u32::from_le_bytes(word(&bytes, 4));
    let flags = u64::from_le_bytes(word(&bytes, 8));
    let offset = u64::from_le_bytes(word(&bytes, 24));
    let size = u64::from_le_bytes(word(&bytes, 32));
    let native_kind = object_row::kind(row);
    assert_eq!(native_kind.kind, kind);
    assert_eq!(native_kind.compressed, flags & 0x800 != 0);
    if kind != 8 {
        assert_eq!(object_row::extent(row), (offset, size));
    }
    // The null row ignores its name. In an empty table only the unnamed
    // section is valid. Equal suffix bytes must borrow the declared offset.
    let table = [0, 0xff, 0xff, 0];
    let names = if kani::any() { &table[..] } else { &table[..0] };
    let observed = object_row::observe(row, names);
    if kind == 0 {
        assert!(matches!(observed, Ok(None)));
    } else if (names.is_empty() && name != 0) || (!names.is_empty() && name >= 4) {
        assert!(observed.is_err());
    } else {
        let found = observed.unwrap().unwrap();
        assert_eq!(found.range, (kind != 8).then_some((offset, size)));
        assert_eq!(found.compressed, flags & (1 << 11) != 0);
        let length = if !names.is_empty() && (1..3).contains(&name) {
            3 - name
        } else {
            0
        };
        assert_eq!(found.name.len(), length as usize);
        if !names.is_empty() {
            assert_eq!(
                found.name.as_ptr(),
                table.as_ptr().wrapping_add(name as usize)
            );
        }
    }
}

#[kani::proof]
#[kani::unwind(7)]
fn object_elf64_header_identification_and_fields() {
    let original: [u8; 64] = kani::any();
    let size: u64 = kani::any();
    let parsed = object_header::parse(&original, size);
    assert_eq!(parsed.is_some(), original[..7] == *b"\x7fELF\x02\x01\x01");
    let Some((declared, policy_header)) = parsed else {
        return;
    };
    assert_eq!(declared.file_size, size);
    assert_eq!(policy_header.os_abi, original[7]);
    assert_eq!(policy_header.abi_version, original[8]);
    assert_eq!(
        policy_header.file_type,
        u16::from_le_bytes(word(&original, 16))
    );
    assert_eq!(
        policy_header.machine,
        u16::from_le_bytes(word(&original, 18))
    );
    assert_eq!(
        policy_header.version,
        u32::from_le_bytes(word(&original, 20))
    );
    assert_eq!(
        declared.program_offset,
        u64::from_le_bytes(word(&original, 32))
    );
    assert_eq!(
        declared.section_offset,
        u64::from_le_bytes(word(&original, 40))
    );
    assert_eq!(
        declared.header_size,
        u64::from(u16::from_le_bytes(word(&original, 52)))
    );
    assert_eq!(
        declared.program_stride,
        u16::from_le_bytes(word(&original, 54))
    );
    assert_eq!(
        declared.program_count,
        u16::from_le_bytes(word(&original, 56))
    );
    assert_eq!(
        declared.section_stride,
        u16::from_le_bytes(word(&original, 58))
    );
    assert_eq!(
        declared.direct_sections,
        u16::from_le_bytes(word(&original, 60))
    );
    assert_eq!(declared.name_index, u16::from_le_bytes(word(&original, 62)));
}

// For symbolic counts, supply a stable image at the successful window
// boundary. Verify the file operation independently over every coordinate.
thread_local! {
    static IMAGE: Cell<&'static [u8]> = const { Cell::new(&[]) };
}

fn symbolic_window<'a>(
    file: &mut Artifact<'_>,
    at: u64,
    n: u64,
    _: &'a mut Vec<u8>,
) -> io::Result<&'a [u8]> {
    let image = IMAGE.get();
    assert_eq!(file.file.as_raw_fd(), DESCRIPTOR);
    assert_eq!(file.size(), image.len() as u64);
    Ok(&image[at as usize..(at + n) as usize])
}

#[kani::proof]
#[kani::solver(kissat)]
#[kani::stub(table_driver::window, symbolic_window)]
#[kani::unwind(7)]
fn native_tables_from_symbolic_sized_image() {
    let n: u32 = kani::any();
    kani::assume(n >= 2);
    let string_index = if kani::any() { 1u32 } else { n - 1 };
    let programs: u32 = kani::any();
    let strings_len: u32 = kani::any();
    let row_base = 64usize;
    let program_base = row_base + 64 * (n as usize);
    let string_base = program_base + 56 * (programs as usize);
    // Specify the bytes which admit this family. Other bytes, including the
    // unselected section rows, can have arbitrary contents.
    let image = kani::arbitrary::any_slice_mut_unbounded::<u8>();
    kani::assume(image.len() == string_base + strings_len as usize);
    kani::assume(image[..7] == *b"\x7fELF\x02\x01\x01");
    kani::assume(u32::from_le_bytes(word(image, 20)) == 2);
    let phoff = if programs == 0 {
        0
    } else {
        program_base as u64
    };
    kani::assume(u64::from_le_bytes(word(image, 32)) == phoff);
    kani::assume(u64::from_le_bytes(word(image, 40)) == row_base as u64);
    kani::assume(u16::from_le_bytes(word(image, 52)) == 64);
    kani::assume(u16::from_le_bytes(word(image, 54)) == 56);
    kani::assume(u16::from_le_bytes(word(image, 56)) == if programs == 0 { 0 } else { u16::MAX });
    kani::assume(u16::from_le_bytes(word(image, 58)) == 64);
    kani::assume(u16::from_le_bytes(word(image, 60)) == 0);
    kani::assume(u16::from_le_bytes(word(image, 62)) == u16::MAX);
    kani::assume(u32::from_le_bytes(word(image, row_base + 4)) == 0);
    kani::assume(u64::from_le_bytes(word(image, row_base + 32)) == u64::from(n));
    kani::assume(u32::from_le_bytes(word(image, row_base + 40)) == string_index);
    kani::assume(u32::from_le_bytes(word(image, row_base + 44)) == programs);
    let s = row_base + 64 * (string_index as usize);
    kani::assume(u32::from_le_bytes(word(image, s + 4)) == 3);
    kani::assume(u64::from_le_bytes(word(image, s + 8)) & 0x800 == 0);
    kani::assume(u64::from_le_bytes(word(image, s + 24)) == string_base as u64);
    kani::assume(u64::from_le_bytes(word(image, s + 32)) == u64::from(strings_len));
    if strings_len != 0 {
        kani::assume(image[string_base] == 0);
        kani::assume(image[image.len() - 1] == 0);
    }
    let size = image.len() as u64;
    let handle = model_file();
    let mut file = Artifact {
        file: &handle,
        size,
    };
    let rows_at = image.as_ptr().wrapping_add(row_base);
    let names_ptr = image.as_ptr().wrapping_add(string_base);
    IMAGE.set(image);
    let (mut rows, mut strings) = (Vec::new(), Vec::new());
    let table = table_driver::admit(
        &mut file,
        |header| header.version == 2,
        &mut rows,
        &mut strings,
    )
    .unwrap();
    assert_eq!(table.headers.size, size);
    assert_eq!(table.headers.header_size, 64);
    assert_eq!(table.headers.section_headers, 64..(64 + 64 * u64::from(n)));
    let start = if programs == 0 {
        0
    } else {
        program_base as u64
    };
    assert_eq!(
        table.headers.program_headers,
        start..start + 56 * u64::from(programs)
    );
    assert_eq!(table.rows.len(), n as usize);
    assert_eq!(table.names.len(), strings_len as usize);
    assert_eq!(table.rows.as_ptr().cast::<u8>(), rows_at);
    assert_eq!(table.names.as_ptr(), names_ptr);
    kani::cover!(
        n == u32::MAX && programs == u32::MAX && string_index == n - 1,
        "maximum counts and final string-table index"
    );
}

// The public editor calls project immediately after the metadata reader succeeds.
// A reachable replacement would itself fail model checking.
fn impossible_tables(_: &[u8], _: elf::Tables<'_>) -> io::Result<elf::Plan> {
    panic!("impossible section tables reached projection")
}

// Overapproximate every image below 131 bytes. Even inconsistent reads
// must fail if the two overlapping requests agree on the byte that
// supplies the low byte of sh_type. No other byte equality is assumed.
fn short_read(file: &File, at: u64, count: u64) -> io::Result<Vec<u8>> {
    assert_eq!(file.as_raw_fd(), DESCRIPTOR);
    assert!(u128::from(at) + u128::from(count) < 131);
    let header = HEADER.get().unwrap();
    match count {
        64 if at == 0 => Ok(header.to_vec()),
        64 => Ok(kani::any::<[u8; 64]>().to_vec()),
        128 => {
            let mut rows = kani::any::<[u8; 128]>();
            rows[4] = header[at as usize + 4];
            Ok(rows.to_vec())
        }
        _ => panic!("unexpected metadata request on a short file"),
    }
}

#[kani::proof]
#[kani::stub(crate::artifact::read_owned, short_read)]
#[kani::stub(crate::artifact::positioned_file::appends, ordinary_file)]
#[kani::stub(elf::project, impossible_tables)]
#[kani::unwind(7)]
fn public_rejects_every_image_below_131_bytes() {
    use crate::artifact::{Artifact, edit_elf_sections_with_versions};
    // Two rows need 128 bytes. At offsets 1 and 2 the identification
    // bytes make section zero non-null. Offset 3 first fits at 131.
    let len = kani::any::<u64>();
    kani::assume(len < 131);
    HEADER.set(Some(kani::any()));
    let file = model_file();
    let result = edit_elf_sections_with_versions(
        &mut Artifact {
            file: &file,
            size: len,
        },
        b"entry",
        |_| true,
        |_| panic!("called the editor on a structurally impossible ELF"),
    );
    assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::Other);
}

thread_local! {
    static HEADER: Cell<Option<[u8;64]>> = const { Cell::new(None) };
    static REQUESTED_SECTIONS: Cell<bool> = const { Cell::new(false) };
}

fn ordinary_file(file: &File) -> io::Result<bool> {
    assert_eq!(file.as_raw_fd(), DESCRIPTOR);
    Ok(false)
}

fn fail_section_read(file: &File, at: u64, len: u64) -> io::Result<Vec<u8>> {
    assert_eq!(file.as_raw_fd(), DESCRIPTOR);
    if at == 0 {
        assert_eq!(len, 64);
        return Ok(HEADER.take().unwrap().to_vec());
    }
    assert!(!REQUESTED_SECTIONS.replace(true));
    Err(Errno::IO.into())
}

#[kani::proof]
#[kani::stub(crate::artifact::positioned_file::appends, ordinary_file)]
#[kani::stub(crate::artifact::read_owned, fail_section_read)]
#[kani::stub(elf::project, impossible_tables)]
#[kani::unwind(7)]
fn public_elf_admission_precedes_table_reads() {
    use crate::artifact::edit_elf_sections_with_versions;
    let image: [u8; 64] = kani::any();
    let size: u64 = kani::any();
    HEADER.set(Some(image));
    let handle = model_file();
    let fields = ElfHeaderVersion {
        os_abi: image[7],
        abi_version: image[8],
        file_type: u16::from_le_bytes(word(&image, 16)),
        machine: u16::from_le_bytes(word(&image, 18)),
        version: u32::from_le_bytes(word(&image, 20)),
    };

    let identified = size >= 64 && image[..7] == *b"\x7fELF\x02\x01\x01";
    let at = u64::from_le_bytes(word(&image, 40));
    let direct = u16::from_le_bytes(word(&image, 60));
    let declared = u16::from_le_bytes(word(&image, 52)) >= 64
        && direct < 0xff00
        && u16::from_le_bytes(word(&image, 58)) == 64
        && at > 0
        && u128::from(at) + 64 * u128::from(direct.max(1)) <= size as u128;
    let accept = kani::any();
    let mut observed = None;
    let error = edit_elf_sections_with_versions(
        &mut Artifact {
            file: &handle,
            size,
        },
        b"x",
        |header| {
            assert!(HEADER.get().is_none() && !REQUESTED_SECTIONS.get());
            assert!(observed.replace(header).is_none());
            accept
        },
        |_| panic!("editor called after failed section-table lookup"),
    )
    .unwrap_err();
    assert_eq!(HEADER.get().is_none(), size >= 64);
    let consulted = identified && fields.version > 1;
    assert_eq!(observed, consulted.then_some(fields));
    let requested =
        declared && identified && (fields.version == 1 || (fields.version > 1 && accept));
    assert_eq!(REQUESTED_SECTIONS.get(), requested);
    if requested {
        assert_eq!(error.raw_os_error(), Some(Errno::IO.raw_os_error()));
    } else {
        let kind = if consulted && !accept {
            io::ErrorKind::Unsupported
        } else {
            io::ErrorKind::Other
        };
        assert_eq!(error.kind(), kind);
        assert!(error.raw_os_error().is_none());
    }
    kani::cover!(
        requested && consulted,
        "extension accepted before section-table I/O error"
    );
    kani::cover!(
        consulted && !accept && !declared,
        "extension rejected before malformed table"
    );
}

#[derive(Clone, Copy)]
struct SectionRead {
    extended: bool,
    names_at: u64,
    names: [u8; 4],
    fail: u8,
    attempted: u8,
    rows: *const u8,
    strings: *const u8,
}

thread_local! {
    static SECTION_READ: Cell<Option<SectionRead>> = const { Cell::new(None) };
}

// Strings overlap row zero. The larger section request also contains the
// extended count. Each request is independently fallible, in wire order.
fn read_installed_sections(file: &File, at: u64, len: u64) -> io::Result<Vec<u8>> {
    let mut state = SECTION_READ.get().unwrap();
    assert_eq!(file.as_raw_fd(), DESCRIPTOR);
    let request = match (state.attempted, state.extended) {
        (0, _) => (0, 64),
        (1, true) => (65, 64),
        (1, false) | (2, true) => (65, 128),
        (2, false) | (3, true) => (state.names_at, 4),
        _ => panic!("read beyond the metadata plan"),
    };
    assert_eq!((at, len), request);
    state.attempted += 1;
    assert!(state.attempted <= state.fail);
    if state.attempted == state.fail {
        SECTION_READ.set(Some(state));
        return Err(Errno::ACCESS.into());
    }
    let bytes = match request {
        (0, 64) => {
            let mut header = vec![0; 64];
            header[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
            header[20] = 1;
            header[40] = 65;
            header[52] = 64;
            header[58] = 64;
            header[60] = if state.extended { 0 } else { 2 };
            header[62] = 1;
            header
        }
        (65, 64) => {
            let mut zero = vec![0; 64];
            zero[12..16].copy_from_slice(&state.names);
            zero[16..20].copy_from_slice(&state.names);
            zero[32] = 2;
            zero
        }
        (65, 128) => {
            let mut rows = vec![0; 128];
            rows[12..16].copy_from_slice(&state.names);
            rows[16..20].copy_from_slice(&state.names);
            rows[32] = 2;
            rows[64] = 1;
            rows[64 + 4] = 3;
            rows[64 + 24] = state.names_at as u8;
            rows[64 + 32] = 4;
            state.rows = rows.as_ptr();
            rows
        }
        (_, 4) => {
            let names = state.names.to_vec();
            state.strings = names.as_ptr();
            names
        }
        _ => unreachable!(),
    };
    SECTION_READ.set(Some(state));
    Ok(bytes)
}

#[kani::proof]
#[kani::stub(crate::artifact::read_owned, read_installed_sections)]
#[kani::solver(cadical)]
#[kani::unwind(7)]
fn positioned_requests_stop_at_the_first_error() {
    let extended = kani::any();
    let loads = if extended { 4 } else { 3 };
    let fail: u8 = kani::any();
    kani::assume((1..=loads + 1).contains(&fail));
    let terminated = kani::any();
    let names_at = if kani::any() { 77 } else { 81 };
    SECTION_READ.set(Some(SectionRead {
        extended,
        names_at,
        names: [
            0,
            0x80 | kani::any::<u8>(),
            0,
            if terminated { 0 } else { b'x' },
        ],
        fail,
        attempted: 0,
        rows: std::ptr::null(),
        strings: std::ptr::null(),
    }));
    let handle = model_file();
    let mut file = Artifact {
        file: &handle,
        size: 193,
    };
    let (mut rows, mut names) = (Vec::new(), Vec::new());
    let observed = table_driver::admit(&mut file, |_| false, &mut rows, &mut names);
    let state = SECTION_READ.take().unwrap();
    assert_eq!(state.attempted, fail.min(loads));
    match observed {
        Ok(table) => {
            assert!(terminated && fail > loads && table.rows.len() == 2 && table.names.len() == 4);
            assert_eq!(table.rows.as_ptr().cast::<u8>(), state.rows);
            assert_eq!(table.names.as_ptr(), state.strings);
            let entry = object_row::observe(&table.rows[1], table.names)
                .unwrap()
                .unwrap();
            assert_eq!(entry.name, &state.names[1..2]);
            assert_eq!(entry.name.as_ptr(), state.strings.wrapping_add(1));
        }
        Err(_) if fail > loads => {
            assert!(!terminated);
        }
        Err(error) => {
            assert!(fail <= loads);
            assert_eq!(error.raw_os_error(), Some(Errno::ACCESS.raw_os_error()));
        }
    }
    kani::cover!(
        terminated && names_at == 81 && fail > loads,
        "second of two equal name tables"
    );
    kani::cover!(!terminated && fail > loads, "missing final name terminator");
    kani::cover!(!extended && fail > loads, "direct count skips section zero");
    kani::cover!(
        extended && fail > loads,
        "four positioned requests including two overlapping ranges"
    );
    kani::cover!(fail == 1, "header error");
    kani::cover!(extended && fail == 2, "section zero error");
    kani::cover!(extended && fail == 3, "table error");
    kani::cover!(extended && fail == 4, "overlapping string table error");
}

#[derive(Clone, Copy)]
struct ExpectedWrite {
    fd: i32,
    at: u64,
    len: usize,
    index: usize,
    byte: u8,
    checked: bool,
}

thread_local! {
    static WRITE: Cell<Option<ExpectedWrite>> = const { Cell::new(None) };
}

fn admitted_slot(file: &File) -> io::Result<bool> {
    let w = WRITE.get().unwrap();
    assert!(!w.checked && file.as_raw_fd() == w.fd);
    WRITE.set(Some(ExpectedWrite { checked: true, ..w }));
    Ok(false)
}

fn refuse_write(file: &File, bytes: &[u8], offset: u64) -> io::Result<usize> {
    let w = WRITE.take().unwrap();
    assert!(w.checked && file.as_raw_fd() == w.fd);
    assert!(offset == w.at && bytes.len() == w.len && bytes[w.index] == w.byte);
    Err(Errno::NOSPC.into())
}

// Observe the installed writers through write_all_at. The probe index is
// arbitrary and invisible to the implementation, so it checks every byte.
#[kani::proof]
#[kani::stub(crate::artifact::positioned_file::appends, admitted_slot)]
#[kani::stub(<File as std::os::unix::fs::FileExt>::write_at, refuse_write)]
#[kani::unwind(4)]
fn writes_keep_the_admitted_file() {
    use crate::artifact::metadata::ArchiveEdit;
    let (fd, at, size, data): (i32, u64, u64, [u8; 24]) = kani::any();
    let elf: bool = kani::any();
    let len: usize = if elf { kani::any() } else { data.len() };
    let index: usize = kani::any();
    kani::assume(
        fd >= 0 && index < len && len <= data.len() && at <= size && len as u64 <= size - at,
    );
    WRITE.set(Some(ExpectedWrite {
        fd,
        at,
        len,
        index,
        byte: data[index],
        checked: false,
    }));
    // SAFETY: The model supplies this open slot and no close is issued.
    let file = ManuallyDrop::new(unsafe { File::from_raw_fd(fd) });
    let mut output = Artifact { file: &file, size };
    let result = if elf {
        output.write(at, &data[..len])
    } else {
        ArchiveEdit::write(&mut output, at, &data)
    };
    assert!(WRITE.get().is_none());
    assert!(result.unwrap_err().raw_os_error() == Some(Errno::NOSPC.raw_os_error()));
    kani::cover!(elf && at > i64::MAX as u64, "high ELF offset");
    kani::cover!(!elf && index == 23, "last byte of the archive fields");
}
