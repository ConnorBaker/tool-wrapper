//! Check the pinned ELF64 reader, its row adapter, and positioned metadata cache.

#[path = "elf_pod.rs"]
mod pod;

use memchr::memchr as find_byte;
use object::LittleEndian;
use object::elf::{FileHeader64, SectionHeader64};
use object::read::ReadRef;
use object::read::elf::{FileHeader, SectionHeader};
use rustix::io::Errno;
use std::cell::Cell;
use std::fs::File;
use std::io;
use std::mem::ManuallyDrop;
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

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
#[kani::stub(super::super::read_file, unexpected_metadata_read)]
#[kani::unwind(7)]
fn positioned_elf_metadata_checks_bounds_before_reading() {
    let size: u64 = kani::any();
    let at: u64 = kani::any();
    let count: u64 = kani::any();
    let fits = u128::from(at) + u128::from(count) <= u128::from(size);
    kani::assume(count == 0 || !fits);
    let handle = model_file();
    let file = super::Artifact::File(super::super::FileArtifact {
        file: &handle,
        size,
    });
    let cache = super::Cache::new();
    let data = super::Metadata {
        file: &file,
        cache: &cache,
    };
    let result = data.read_bytes_at(at, count);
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
#[kani::stub(<File as FileExt>::read_at, partial_positioned_read)]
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
    let result = super::super::read_file(&model_file(), at, 3);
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

#[kani::proof]
#[kani::stub(find_byte, scalar_find)]
#[kani::unwind(5)]
fn object_elf64_section_fields_match_wire_bytes() {
    // Every 64-byte record, including values that the editor must reject.
    let bytes: [u8; 64] = kani::any();
    let row = bytes
        .as_slice()
        .read_at::<SectionHeader64<LittleEndian>>(0)
        .unwrap();
    let name = u32::from_le_bytes(word(&bytes, 0));
    let kind = u32::from_le_bytes(word(&bytes, 4));
    let flags = u64::from_le_bytes(word(&bytes, 8));
    let offset = u64::from_le_bytes(word(&bytes, 24));
    let size = u64::from_le_bytes(word(&bytes, 32));
    let link = u32::from_le_bytes(word(&bytes, 40));
    let info = u32::from_le_bytes(word(&bytes, 44));
    assert_eq!(row.sh_name(LittleEndian), name);
    assert_eq!(row.sh_type(LittleEndian).0, kind);
    assert_eq!(row.sh_flags(LittleEndian).0, flags);
    assert_eq!(row.sh_offset(LittleEndian), offset);
    assert_eq!(row.sh_size(LittleEndian), size);
    assert_eq!(row.sh_link(LittleEndian), link);
    assert_eq!(row.sh_info(LittleEndian), info);

    let native_kind = super::object_row::kind(row);
    assert_eq!(native_kind.kind, kind);
    assert_eq!(native_kind.compressed, flags & 0x800 != 0);

    // SHT_NOBITS has no file data. file_range returns the encoded coordinates
    // for other types. Validating their bounds and editability is the caller's job.
    assert_eq!(
        row.file_range(LittleEndian),
        (kind != 8).then_some((offset, size))
    );

    // The null row ignores its name. In an empty table only the unnamed
    // section is valid. Equal suffix bytes must borrow the declared offset.
    let table = [0, 0xff, 0xff, 0];
    let names = if kani::any() { &table[..] } else { &table[..0] };
    let observed = super::object_row::observe(row, names);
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

fn read_cached_block(
    cache: &super::Cache,
    offset: u64,
    count: u64,
    read: impl FnOnce(u64, u64) -> io::Result<Vec<u8>>,
) -> Result<&[u8], ()> {
    cache.with_pending(|pending| {
        super::metadata_cache::bytes_at(
            u64::MAX,
            offset,
            count,
            &cache.blocks,
            pending,
            &mut (),
            |_, at, len| read(at, len),
        )
        .map(super::metadata_cache::Slice::bytes)
    })
}

#[kani::proof]
#[kani::unwind(7)]
fn native_metadata_cache_returns_and_clears_errno() {
    let cache = super::Cache::new();
    let start: u64 = kani::any();
    kani::assume(start <= u64::MAX - 8);
    let errno: i32 = kani::any();
    assert!(
        read_cached_block(&cache, start, 4, |at, len| {
            assert_eq!((at, len), (start, 4));
            Err(std::io::Error::from_raw_os_error(errno))
        })
        .is_err()
    );
    // A reader may probe another window and return a value after a failed read.
    assert!(
        read_cached_block(&cache, start + 4, 4, |_, _| panic!(
            "read past the pending errno"
        ))
        .is_err()
    );
    let parsed = if kani::any() {
        Ok(())
    } else {
        FileHeader64::<LittleEndian>::parse(&[][..]).map(|_| ())
    };
    assert_eq!(
        cache.result(parsed).unwrap_err().raw_os_error(),
        Some(errno)
    );
    assert!(cache.result(Ok(())).is_ok());

    assert!(
        read_cached_block(&cache, start, 4, |at, len| {
            assert_eq!((at, len), (start, 4));
            Ok(vec![b'x'; 4])
        })
        .is_ok()
    );
}

// With CBMC's pinned 16 object-ID bits, a signed in-object offset uses
// 47 magnitude bits. This still admits every ELF u32 table count.
fn arbitrary_image() -> super::Artifact<'static> {
    let bytes = kani::arbitrary::any_slice_mut_unbounded::<u8>();
    kani::assume(bytes.len() < (1usize << 47));
    super::Artifact::Bytes(bytes)
}

fn word<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    bytes[at..at + N].try_into().unwrap()
}

struct WireNumbering {
    programs: Option<u32>,
    sections: Option<u32>,
    strings: Option<u32>,
}

fn wire_numbering(fields: &[u8], zero: Option<&[u8]>) -> WireNumbering {
    let at = u64::from_le_bytes(word(fields, 40));
    let programs = u16::from_le_bytes(word(fields, 56));
    let sections = u16::from_le_bytes(word(fields, 60));
    let strings = u16::from_le_bytes(word(fields, 62));
    WireNumbering {
        programs: if programs == 0xffff {
            zero.map(|r| u32::from_le_bytes(word(r, 44)))
        } else {
            Some(u32::from(programs))
        },
        sections: if sections != 0 || at == 0 {
            Some(u32::from(sections))
        } else {
            zero.and_then(|r| u32::try_from(u64::from_le_bytes(word(r, 32))).ok())
        },
        strings: match strings {
            1..=0xfeff => Some(u32::from(strings)),
            0xffff => zero.map(|r| u32::from_le_bytes(word(r, 40))),
            _ => None,
        },
    }
}

fn wire_section_zero<'a>(fields: &[u8], image: &'a [u8]) -> Option<&'a [u8]> {
    let at = u64::from_le_bytes(word(fields, 40));
    let stride = u16::from_le_bytes(word(fields, 58));
    (at != 0 && stride == 64)
        .then(|| image.get(at as usize..).and_then(|tail| tail.get(..64)))
        .flatten()
}

// These three object methods can only read the 64 bytes of section zero.
// Leave its offset, the logical file length, and the read outcome independent.
#[derive(Clone, Copy)]
struct SectionZero<'a> {
    offset: u64,
    length: u64,
    bytes: &'a [u8; 64],
    fault: bool,
    read: &'a std::cell::Cell<bool>,
}

impl<'a> ReadRef<'a> for SectionZero<'a> {
    fn len(self) -> Result<u64, ()> {
        Ok(self.length)
    }

    fn read_bytes_at(self, offset: u64, size: u64) -> Result<&'a [u8], ()> {
        assert_eq!((offset, size), (self.offset, 64));
        assert!(!self.read.replace(true));
        if self.fault || crate::file_bytes::range_end(offset, size, self.length).is_none() {
            Err(())
        } else {
            Ok(self.bytes)
        }
    }

    fn read_bytes_at_until(self, _: core::ops::Range<u64>, _: u8) -> Result<&'a [u8], ()> {
        unreachable!("numbering never requests a string")
    }
}

fn check_numbering<'a>(
    fields: &[u8; 64],
    data: impl ReadRef<'a>,
    zero: Option<&[u8]>,
    mut observed: impl FnMut(bool),
) {
    let h = fields
        .as_slice()
        .read_at::<FileHeader64<LittleEndian>>(0)
        .unwrap();
    let at = u64::from_le_bytes(word(fields, 40));
    let can_request = at != 0 && u16::from_le_bytes(word(fields, 58)) == 64;
    let programs = u16::from_le_bytes(word(fields, 56));
    let sections = u16::from_le_bytes(word(fields, 60));
    let strings = u16::from_le_bytes(word(fields, 62));
    let expected = wire_numbering(fields, zero);
    assert_eq!(h.phnum(LittleEndian, data).ok(), expected.programs);
    observed(can_request && programs == 0xffff);
    assert_eq!(h.shnum(LittleEndian, data).ok(), expected.sections);
    observed(can_request && sections == 0);
    assert_eq!(h.shstrndx(LittleEndian, data).ok(), expected.strings);
    observed(can_request && strings == 0xffff);
}

#[kani::proof]
#[kani::unwind(7)]
fn object_elf64_resolves_extended_numbering() {
    // Independent header observations include every overlapping-header image.
    use super::table_driver::Source as _;
    let fields: [u8; 64] = kani::any();
    let file = arbitrary_image();
    let super::Artifact::Bytes(image) = &file else {
        unreachable!()
    };
    let cache = super::Cache::new();
    let data = super::Metadata {
        file: &file,
        cache: &cache,
    };
    let zero = wire_section_zero(&fields, image);
    check_numbering(&fields, data, zero, |_| {});
    let header = fields
        .as_slice()
        .read_at::<FileHeader64<LittleEndian>>(0)
        .unwrap();
    let native = super::Decoded { header, data };
    let expected = wire_numbering(&fields, zero);
    assert_eq!(
        native.name_index().ok(),
        expected.strings.map(|i| i as usize)
    );
    assert_eq!(native.program_count().ok(), expected.programs);
}

#[kani::proof]
#[kani::unwind(7)]
fn object_elf64_numbering_requests_the_exact_file_window() {
    let fields: [u8; 64] = kani::any();
    let at = u64::from_le_bytes(word(&fields, 40));
    let stride = u16::from_le_bytes(word(&fields, 58));
    let bytes: [u8; 64] = kani::any();
    let read = std::cell::Cell::new(false);
    let data = SectionZero {
        offset: at,
        length: kani::any(),
        bytes: &bytes,
        fault: kani::any(),
        read: &read,
    };
    let fits = u128::from(at) + 64 <= u128::from(data.length);
    let available = at != 0 && stride == 64 && fits && !data.fault;
    check_numbering(
        &fields,
        data,
        available.then_some(bytes.as_slice()),
        |expected| {
            assert_eq!(read.replace(false), expected);
        },
    );
    let extended = u16::from_le_bytes(word(&fields, 60)) == 0;
    kani::cover!(
        extended
            && available
            && at == u64::MAX - 64
            && u64::from_le_bytes(word(&bytes, 32)) == u64::from(u32::MAX),
        "maximum extended section count at the last possible file offset"
    );
    kani::cover!(
        extended && at != 0 && stride == 64 && fits && data.fault,
        "in-bounds extended section count read fails"
    );
}

fn check_table<T>(
    rows: object::read::Result<&[T]>,
    image: &[u8],
    at: u64,
    count: Option<u32>,
    stride: u16,
    width: usize,
) {
    assert_eq!(size_of::<T>(), width);
    if at == 0 || count == Some(0) {
        assert!(rows.unwrap().is_empty());
        return;
    }
    let Some(n) = count else {
        assert!(rows.is_err());
        return;
    };
    let accepted = usize::from(stride) == width
        && u128::from(at) + u128::from(n) * width as u128 <= image.len() as u128;
    assert_eq!(rows.is_ok(), accepted);
    if let Ok(rows) = rows {
        assert_eq!(rows.len(), n as usize);
        assert_eq!(rows.as_ptr().cast::<u8>(), image[at as usize..].as_ptr());
        let i: u32 = kani::any();
        if let Some(row) = rows.get(i as usize) {
            let pos = at as usize + (i as usize) * width;
            assert_eq!(core::ptr::from_ref(row).cast::<u8>(), image[pos..].as_ptr());
        }
    }
}

// Preserve Metadata's read, including the borrow, and observe object calling
// the same default ReadRef methods. Failing either callback is independent of
// the image length, so the expected prefix also covers terminal read failures.
#[derive(Clone, Copy)]
struct SectionReads<'a, 'file, 'trace> {
    data: super::Metadata<'a, 'file>,
    trace: &'trace Cell<[Option<(u64, u64)>; 2]>,
    fail_at: usize,
}

impl<'a> ReadRef<'a> for SectionReads<'a, '_, '_> {
    fn len(self) -> Result<u64, ()> {
        self.data.len()
    }

    fn read_bytes_at(self, at: u64, len: u64) -> Result<&'a [u8], ()> {
        let mut trace = self.trace.get();
        let next = usize::from(trace[0].is_some());
        assert!(trace[next].is_none(), "unexpected extra section read");
        trace[next] = Some((at, len));
        self.trace.set(trace);
        if next == self.fail_at {
            Err(())
        } else {
            self.data.read_bytes_at(at, len)
        }
    }

    fn read_bytes_at_until(self, _: std::ops::Range<u64>, _: u8) -> Result<&'a [u8], ()> {
        unreachable!("section headers never request a string")
    }
}

#[kani::proof]
#[kani::unwind(7)]
fn object_elf64_table_extents_and_row_origins() {
    let fields: [u8; 64] = kani::any();
    let h = fields
        .as_slice()
        .read_at::<FileHeader64<LittleEndian>>(0)
        .unwrap();
    let file = arbitrary_image();
    let super::Artifact::Bytes(image) = &file else {
        unreachable!()
    };
    let cache = super::Cache::new();
    let data = super::Metadata {
        file: &file,
        cache: &cache,
    };
    let expected = wire_numbering(&fields, wire_section_zero(&fields, image));
    if kani::any() {
        let at = u64::from_le_bytes(word(&fields, 40));
        let stride = u16::from_le_bytes(word(&fields, 58));
        let extended = u16::from_le_bytes(word(&fields, 60)) == 0;
        let zero = (at != 0 && stride == 64 && extended).then_some((at, 64));
        let fail_at = kani::any();
        let count = if zero.is_some() && fail_at == 0 {
            None
        } else {
            expected.sections
        };
        let table = count
            .filter(|count| at != 0 && stride == 64 && *count > 0)
            .map(|count| (at, u64::from(count) * 64));
        let trace = Cell::new([None; 2]);
        let rows = h.section_headers(
            LittleEndian,
            SectionReads {
                data,
                trace: &trace,
                fail_at,
            },
        );
        let requests = if zero.is_some() {
            [zero, table]
        } else {
            [table, None]
        };
        assert_eq!(trace.get(), requests);
        kani::cover!(
            rows.as_ref().is_ok_and(|r| r.len() == 1) && zero.is_some() && zero == table,
            "two logical section reads of the same retained window"
        );
        kani::cover!(
            rows.as_ref().is_ok_and(|r| r.len() > 0xffff),
            "extended section table above 65535 rows"
        );
        if table.is_some() && fail_at == usize::from(zero.is_some()) {
            assert!(rows.is_err());
        } else {
            check_table(rows, image, at, count, stride, 64);
        }
    } else {
        let rows = h.program_headers(LittleEndian, data);
        kani::cover!(
            rows.as_ref().is_ok_and(|r| r.len() > 0xffff),
            "extended program table above 65535 rows"
        );
        check_table(
            rows,
            image,
            u64::from_le_bytes(word(&fields, 32)),
            expected.programs,
            u16::from_le_bytes(word(&fields, 54)),
            56,
        );
    }
}

// Borrowed-image harnesses must never enter the positioned reader.
fn unreachable_positioned_cache<'a>(
    _cache: &'a super::Cache,
    _open: &super::FileArtifact<'_>,
    _at: u64,
    _len: u64,
) -> Result<&'a [u8], ()> {
    panic!("a borrowed ELF image entered the positioned metadata cache")
}

#[kani::proof]
#[kani::stub(super::Cache::file_bytes_at, unreachable_positioned_cache)]
#[kani::stub(find_byte, scalar_find)]
#[kani::unwind(7)]
fn native_tables_and_rows_preserve_name_origin() {
    const ROWS: usize = 64;
    const ROW: usize = ROWS + 2 * 64;
    const STRINGS: usize = ROW + 64;
    const DECOY: usize = STRINGS + 4;
    let mut image = [0u8; DECOY + 4];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[20] = 1;
    image[40] = ROWS as u8;
    image[52] = 64;
    image[58] = 64;
    image[60] = 3;
    image[62] = 1;

    let strings_row = ROWS + 64;
    let names_at = if kani::any() { STRINGS } else { DECOY };
    image[strings_row + 4] = 3;
    image[strings_row + 24..strings_row + 32].copy_from_slice(&(names_at as u64).to_le_bytes());
    image[strings_row + 32] = 4;
    let terminated = kani::any();
    let names = [
        0,
        0x80 | kani::any::<u8>(),
        0,
        if terminated { 0 } else { b'x' },
    ];
    image[STRINGS..DECOY].copy_from_slice(&names);
    image[DECOY..].copy_from_slice(&names);
    image[ROW] = 1;
    image[ROW + 4] = 1;

    let origin = image.as_ptr();
    let file = super::Artifact::Bytes(&mut image);
    let cache = super::Cache::new();
    let native = super::tables(&file, &cache, |_| false);
    assert_eq!(native.is_ok(), terminated);
    if let Ok(table) = native {
        assert_eq!(table.rows.len(), 3);
        assert_eq!(table.rows.as_ptr().cast::<u8>(), origin.wrapping_add(ROWS));
        assert_eq!(table.names.len(), 4);
        assert_eq!(table.names.as_ptr(), origin.wrapping_add(names_at));
        let found = super::object_row::observe(&table.rows[2], table.names)
            .unwrap()
            .unwrap();
        assert_eq!(found.name, &names[1..2]);
        assert_eq!(found.name.as_ptr(), origin.wrapping_add(names_at + 1));
    }
    kani::cover!(
        terminated && names_at == DECOY,
        "native adapter borrows the second of two equal string tables"
    );
}

#[kani::proof]
#[kani::unwind(7)]
fn object_elf64_header_identification_and_fields() {
    use super::table_driver::Start as _;
    use super::{Artifact, Cache, Metadata};
    let mut bytes: [u8; 64] = kani::any();
    let original = bytes;
    let origin = bytes.as_ptr();
    let file = Artifact::Bytes(&mut bytes);
    let cache = Cache::new();
    let data = Metadata {
        file: &file,
        cache: &cache,
    };
    let h = data.read_at::<FileHeader64<LittleEndian>>(0).unwrap();
    assert_eq!(core::ptr::from_ref(h).cast::<u8>(), origin);
    let parsed = FileHeader64::<LittleEndian>::parse(data);
    let ident = original[0..4] == *b"\x7fELF"
        && original[4] == 2
        && matches!(original[5], 1 | 2)
        && original[6] == 1;
    assert_eq!(parsed.is_ok(), ident);
    if let Ok(header) = parsed {
        assert!(core::ptr::eq(header, h));
        assert_eq!(header.endian().is_ok(), original[5] == 1);
    }
    let (declared, policy_header) = super::object_header::fields(h, original.len() as u64);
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
        h.e_phnum(LittleEndian),
        u16::from_le_bytes(word(&original, 56))
    );
    assert_eq!(
        h.e_shentsize(LittleEndian),
        u16::from_le_bytes(word(&original, 58))
    );
    assert_eq!(
        declared.direct_sections,
        u16::from_le_bytes(word(&original, 60))
    );
    assert_eq!(
        h.e_shstrndx(LittleEndian).0,
        u16::from_le_bytes(word(&original, 62))
    );

    let native = super::Initial {
        data,
        policy: |_| false,
    }
    .header();
    assert_eq!(native.is_ok(), ident && original[5] == 1);
    if let Ok(identified) = native {
        assert!(core::ptr::eq(identified.source.header, h));
        assert_eq!(identified.version, policy_header);
        assert_eq!(identified.declared.file_size, original.len() as u64);
        assert_eq!(
            identified.declared.header_size,
            u64::from(h.e_ehsize(LittleEndian))
        );
        assert_eq!(identified.declared.section_offset, h.e_shoff(LittleEndian));
        assert_eq!(identified.declared.direct_sections, h.e_shnum(LittleEndian));
        assert_eq!(identified.declared.program_offset, h.e_phoff(LittleEndian));
        assert_eq!(
            identified.declared.program_stride,
            h.e_phentsize(LittleEndian)
        );
    }
}

// The short-name harnesses execute the first-match law without CPU detection.
fn scalar_find(delimiter: u8, bytes: &[u8]) -> Option<usize> {
    let position = crate::bytes::first(bytes, delimiter);
    (position < bytes.len()).then_some(position)
}

// The real scan returns its first NUL or the slice length. Quantify over
// every such return, checking which bytes the native adapter asks it to scan.
static SCAN_START: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
static SCAN_LEN: AtomicUsize = AtomicUsize::new(0);
static SCAN_RESULT: AtomicUsize = AtomicUsize::new(0);

fn arbitrary_end(delimiter: u8, bytes: &[u8]) -> Option<usize> {
    assert_eq!(delimiter, 0);
    assert_eq!(
        bytes.as_ptr().cast_mut(),
        SCAN_START.load(Ordering::Relaxed)
    );
    assert_eq!(bytes.len(), SCAN_LEN.load(Ordering::Relaxed));
    let position = SCAN_RESULT.load(Ordering::Relaxed);
    (position < bytes.len()).then_some(position)
}

#[kani::proof]
#[kani::stub(find_byte, arbitrary_end)]
#[kani::unwind(5)]
fn object_elf64_native_name_origin() {
    let record: [u8; 64] = kani::any();
    let row = record
        .as_slice()
        .read_at::<SectionHeader64<LittleEndian>>(0)
        .unwrap();
    let table = kani::arbitrary::any_slice_ref_unbounded::<u8>();
    kani::assume(table.len() < (1usize << 47));
    let index = u32::from_le_bytes(word(&record, 0)) as usize;
    let kind = u32::from_le_bytes(word(&record, 4));
    let window = table.get(index..);
    let remaining = window.map_or(0, <[u8]>::len);
    let end: usize = kani::any();
    kani::assume(end <= remaining);
    if let Some(window) = window {
        SCAN_START.store(window.as_ptr().cast_mut(), Ordering::Relaxed);
        SCAN_LEN.store(window.len(), Ordering::Relaxed);
        SCAN_RESULT.store(end, Ordering::Relaxed);
    }

    let result = super::object_row::observe(row, table);
    if kind == 0 {
        assert!(matches!(result, Ok(None)));
    } else if (table.is_empty() && index == 0) || end < remaining {
        let observed = result.unwrap().unwrap();
        assert_eq!(observed.name.as_ptr(), table[index..].as_ptr());
        assert_eq!(observed.name.len(), end);
        let offset = u64::from_le_bytes(word(&record, 24));
        let size = u64::from_le_bytes(word(&record, 32));
        let flags = u64::from_le_bytes(word(&record, 8));
        assert_eq!(observed.range, (kind != 8).then_some((offset, size)));
        assert_eq!(observed.compressed, flags & 0x800 != 0);
        kani::cover!(index > 65535, "name index above 65535");
    } else {
        assert!(result.is_err());
    }
}

#[kani::proof]
#[kani::unwind(7)]
fn native_cache_step_retains_the_first_allocation() {
    use super::metadata_cache::{SLOTS, bytes_at};
    use std::cell::OnceCell;

    let occupied = usize::from(kani::any::<u8>());
    kani::assume(occupied <= SLOTS);
    let cells: [OnceCell<(u64, Vec<u8>)>; SLOTS] = Default::default();
    let mut expected = [None; SLOTS];
    let mut hit = None;
    let mut matches = 0;
    let at: u64 = kani::any();
    let origins: [u64; SLOTS] = kani::any();
    let width = u64::from(kani::any::<u8>());
    let count = u64::from(kani::any::<u8>());
    kani::assume(0 < count && count <= width && width <= SLOTS as u64);
    kani::assume(at <= u64::MAX - count);
    for (i, &origin) in origins[..occupied].iter().enumerate() {
        // Equal widths and distinct coordinates make every prefix reachable.
        kani::assume(origin <= u64::MAX - width && !origins[..i].contains(&origin));
        let bytes = vec![7; width as usize];
        if origin <= at && at + count <= origin + width {
            matches += 1;
            hit.get_or_insert(bytes.as_ptr().wrapping_add((at - origin) as usize));
        }
        expected[i] = Some((origin, bytes.as_ptr()));
        cells[i].set((origin, bytes)).unwrap();
    }
    let cold = hit.is_none() && occupied < SLOTS;
    let fails = kani::any();
    let mut called = false;
    let mut pending = None;
    let got = bytes_at(
        u64::MAX,
        at,
        count,
        &cells,
        &mut pending,
        &mut called,
        |called, offset, n| {
            *called = true;
            assert!(cold && offset == at && n == count);
            if fails {
                return Err(37);
            }
            let bytes = vec![7; count as usize];
            expected[occupied] = Some((at, bytes.as_ptr()));
            hit = Some(bytes.as_ptr());
            Ok(bytes)
        },
    )
    .map(super::super::metadata_cache::Slice::bytes);
    assert_eq!(called, cold);
    match hit {
        Some(ptr) => {
            let bytes = got.unwrap();
            assert!(bytes.len() as u64 == count && bytes.as_ptr() == ptr);
            assert!(pending.is_none());
        }
        None => {
            assert_eq!(got, Err(()));
            assert_eq!(pending, cold.then_some(37));
        }
    }
    for (cell, want) in cells.iter().zip(expected) {
        assert_eq!(
            cell.get().map(|(origin, bytes)| (*origin, bytes.as_ptr())),
            want
        );
    }
    kani::cover!(matches > 1, "earliest overlapping allocation");
    kani::cover!(
        cold && !fails && occupied == SLOTS - 1,
        "last vacant slot filled"
    );
    kani::cover!(cold && fails, "positioned load failed");
    kani::cover!(!called && hit.is_none(), "all slots missed");
}

#[kani::proof]
#[kani::unwind(7)]
fn native_cache_maps_absolute_file_coordinates() {
    let cache = super::Cache::new();
    let bytes = kani::arbitrary::any_vec_unbounded::<u8>();
    kani::assume(bytes.len() < (1usize << 47));
    let start: u64 = kani::any();
    let len = bytes.len() as u64;
    kani::assume(start.checked_add(len).is_some());
    let block = read_cached_block(&cache, start, len, |at, n| {
        assert_eq!((at, n), (start, len));
        Ok(bytes)
    })
    .unwrap();
    let at: u64 = kani::any();
    let n: u64 = kani::any();
    let wanted = n == 0 || at >= start && at as u128 + n as u128 <= start as u128 + len as u128;
    let got = read_cached_block(&cache, at, n, |offset, count| {
        assert_eq!((offset, count), (at, n));
        Err(std::io::ErrorKind::UnexpectedEof.into())
    });
    assert_eq!(got.is_ok(), wanted);
    if let Ok(part) = got {
        assert_eq!(part.len() as u64, n);
        if n > 0 {
            assert_eq!(
                part.as_ptr(),
                block.as_ptr().wrapping_add((at - start) as usize)
            );
        }
        kani::cover!(at > i64::MAX as u64 && n > 0, "cache hit above i64::MAX");
    }
}

#[kani::proof]
#[kani::unwind(7)]
fn object_elf64_payload_reads_match_wire_extent() {
    let fields: [u8; 64] = kani::any();
    let row = fields
        .as_slice()
        .read_at::<SectionHeader64<LittleEndian>>(0)
        .unwrap();
    let file = arbitrary_image();
    let super::Artifact::Bytes(image) = &file else {
        unreachable!()
    };
    let cache = super::Cache::new();
    let data = super::Metadata {
        file: &file,
        cache: &cache,
    };
    let actual = row.data(LittleEndian, data);
    if u32::from_le_bytes(word(&fields, 4)) == 8 {
        assert!(actual.unwrap().is_empty());
        return;
    }
    let at = u64::from_le_bytes(word(&fields, 24));
    let len = u64::from_le_bytes(word(&fields, 32));
    assert_eq!(
        actual.is_ok(),
        u128::from(at) + u128::from(len) <= image.len() as u128
    );
    if let Ok(bytes) = actual {
        assert_eq!(bytes.len() as u64, len);
        assert_eq!(bytes.as_ptr(), image[at as usize..].as_ptr());
        kani::cover!(
            len == 0 && at == image.len() as u64,
            "empty file extent at EOF"
        );
    }
}

#[kani::proof]
#[kani::solver(kissat)]
#[kani::stub(super::Cache::file_bytes_at, unreachable_positioned_cache)]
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
    let file = arbitrary_image();
    let super::Artifact::Bytes(image) = &file else {
        unreachable!()
    };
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
    let origin = image.as_ptr();
    let size = image.len() as u64;
    let cache = super::Cache::new();
    let table = super::tables(&file, &cache, |header| header.version == 2).unwrap();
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
    assert_eq!(
        table.rows.as_ptr().cast::<u8>(),
        origin.wrapping_add(row_base)
    );
    assert_eq!(table.names.len(), strings_len as usize);
    if strings_len > 0 {
        assert_eq!(table.names.as_ptr(), origin.wrapping_add(string_base));
    }
    kani::cover!(
        n == u32::MAX && programs == u32::MAX && string_index == n - 1,
        "maximum counts and final string-table index"
    );
}

// The public editor calls project immediately after the pinned reader succeeds.
// A reachable replacement would itself fail model checking.
fn impossible_tables<S: super::elf::Source>(
    _: &S,
    _: &[u8],
    _: super::elf::Tables<'_>,
) -> Result<super::elf::Plan, S::Error> {
    panic!("impossible section tables reached projection")
}
#[kani::proof]
#[kani::stub(super::Cache::file_bytes_at, unreachable_positioned_cache)]
#[kani::stub(super::elf::project, impossible_tables)]
#[kani::unwind(7)]
fn public_rejects_every_image_below_131_bytes() {
    use crate::artifact::{Artifact, edit_elf_sections_with_versions};
    // Two section rows need 128 bytes. At table offsets 1 and 2 the ELF
    // identification bytes make section zero non-null. Offset 3 first fits at 131.
    let mut image: [u8; 130] = kani::any();
    let len = usize::from(kani::any::<u8>());
    kani::assume(len <= image.len());
    let probe = usize::from(kani::any::<u8>());
    kani::assume(probe < image.len());
    let original = image[probe];
    let result = edit_elf_sections_with_versions(
        &mut Artifact::Bytes(&mut image[..len]),
        b"entry",
        |_| true,
        |_| panic!("called the editor on a structurally impossible ELF"),
    );
    assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::Other);
    assert_eq!(image[probe], original);
}

thread_local! {
    static OBSERVED_POLICY: Cell<Option<super::ElfHeaderVersion>> = const { Cell::new(None) };
    static ALLOW_VERSION: Cell<bool> = const { Cell::new(false) };
    static REQUESTED_SECTIONS: Cell<bool> = const { Cell::new(false) };
}

fn observe_policy(fields: super::ElfHeaderVersion) -> bool {
    assert!(!REQUESTED_SECTIONS.get());
    assert!(OBSERVED_POLICY.replace(Some(fields)).is_none());
    ALLOW_VERSION.get()
}

fn fail_section_read<'a: 'a, 'file: 'file>(
    decoded: &super::Decoded<'a, 'file>,
) -> io::Result<&'a [SectionHeader64<LittleEndian>]> {
    let super::Artifact::Bytes(image) = decoded.data.file else {
        panic!("unexpected backing file")
    };
    assert_eq!(
        std::ptr::from_ref(decoded.header).cast::<u8>(),
        image.as_ptr()
    );
    assert!(!REQUESTED_SECTIONS.replace(true));
    Err(io::Error::from_raw_os_error(Errno::IO.raw_os_error()))
}

// Stop at the first table lookup with a recognizable I/O error. Projection is
// unreachable on every path, even if header and policy admission succeed.
#[kani::proof]
#[kani::stub(super::Cache::file_bytes_at, unreachable_positioned_cache)]
#[kani::stub(<super::Decoded as super::table_driver::Source>::sections, fail_section_read)]
#[kani::stub(super::elf::project, impossible_tables)]
#[kani::unwind(7)]
fn public_elf_admission_precedes_table_reads() {
    use crate::artifact::{Artifact, ElfHeaderVersion, edit_elf_sections_with_versions};
    let mut image: [u8; 64] = kani::any();
    let size = usize::from(kani::any::<u8>());
    kani::assume(size <= image.len());
    let fields = ElfHeaderVersion {
        os_abi: image[7],
        abi_version: image[8],
        file_type: u16::from_le_bytes(word(&image, 16)),
        machine: u16::from_le_bytes(word(&image, 18)),
        version: u32::from_le_bytes(word(&image, 20)),
    };
    let identified = size == 64 && image[..7] == *b"\x7fELF\x02\x01\x01";
    let declared =
        u16::from_le_bytes(word(&image, 52)) >= 64 && u16::from_le_bytes(word(&image, 60)) < 0xff00;
    let accept = kani::any();
    ALLOW_VERSION.set(accept);
    let error = edit_elf_sections_with_versions(
        &mut Artifact::Bytes(&mut image[..size]),
        b"x",
        observe_policy,
        |_| panic!("editor called after failed section-table lookup"),
    )
    .unwrap_err();
    let consulted = identified && fields.version > 1;
    assert_eq!(OBSERVED_POLICY.get(), consulted.then_some(fields));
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

thread_local! {
    static TYPED_HEADER: Cell<*const u8> = const { Cell::new(std::ptr::null()) };
    static TYPED_WINDOW: Cell<*const u8> = const { Cell::new(std::ptr::null()) };
    static TYPED_FAULT: Cell<Option<(u64, i32)>> = const { Cell::new(None) };
}

const PROGRAM_AT: u8 = 81;

fn read_typed_metadata(file: &File, at: u64, count: u64) -> io::Result<Vec<u8>> {
    assert!(file.as_raw_fd() == DESCRIPTOR);
    if matches!(count, 64 | 252) {
        assert_eq!(at, 0);
        let mut bytes = vec![0; count as usize];
        bytes[32] = PROGRAM_AT;
        bytes[40] = 64;
        bytes[54] = 56;
        bytes[56..58].copy_from_slice(&u16::MAX.to_le_bytes());
        bytes[58] = 64;
        if count == 64 {
            assert!(TYPED_HEADER.replace(bytes.as_ptr()).is_null());
        } else {
            for row in [64, 128] {
                bytes[row + 32] = 2;
                bytes[row + 44] = 1;
            }
            bytes[248..].copy_from_slice(b"xyx\0");
            assert!(TYPED_WINDOW.replace(bytes.as_ptr()).is_null());
        }
        Ok(bytes)
    } else {
        let (expected, errno) = TYPED_FAULT.take().unwrap();
        assert!(count == 1 && at == expected);
        Err(io::Error::from_raw_os_error(errno))
    }
}

#[kani::proof]
#[kani::stub(super::super::read_file, read_typed_metadata)]
#[kani::unwind(7)]
fn file_backed_typed_elf_reads_share_a_positioned_cache() {
    let fault_at: u64 = kani::any();
    kani::assume(fault_at >= 252 && fault_at < u64::MAX);
    let errno = kani::any();
    TYPED_FAULT.set(Some((fault_at, errno)));
    let handle = model_file();
    let file = super::Artifact::File(super::super::FileArtifact {
        file: &handle,
        size: u64::MAX,
    });
    let cache = super::Cache::new();
    let data = super::Metadata {
        file: &file,
        cache: &cache,
    };
    // Section zero supplies both extended counts. Its bytes overlap both tables,
    // and identical section rows make address displacement observable.
    let header = data.read_at::<FileHeader64<LittleEndian>>(0).unwrap();
    data.read_bytes_at(0, 252).unwrap();
    let zero = data.read_at::<SectionHeader64<LittleEndian>>(64).unwrap();
    let rows = header.section_headers(LittleEndian, data).unwrap();
    let programs = header.program_headers(LittleEndian, data).unwrap();
    let offset: u8 = kani::any();
    kani::assume(offset < 3);
    let name = data
        .read_bytes_at_until(248 + u64::from(offset)..252, 0)
        .unwrap();
    assert!(data.read_bytes_at(fault_at, 1).is_err());
    assert!(data.read_bytes_at(fault_at, 1).is_err());
    assert_eq!(
        cache.result(Ok(())).unwrap_err().raw_os_error(),
        Some(errno)
    );
    let allocation = TYPED_WINDOW.get();
    assert!(std::ptr::from_ref(header).cast::<u8>() == TYPED_HEADER.get());
    assert!(allocation != TYPED_HEADER.get());
    assert!(std::ptr::eq(
        header,
        data.read_at::<FileHeader64<LittleEndian>>(0).unwrap()
    ));
    assert!(std::ptr::from_ref(zero).cast::<u8>() == allocation.wrapping_add(64));
    assert!(rows.len() == 2 && std::ptr::eq(zero, &rows[0]));
    assert!(std::ptr::from_ref(&rows[1]).cast::<u8>() == allocation.wrapping_add(128));
    assert!(programs.len() == 1);
    assert_eq!(
        programs.as_ptr().cast::<u8>(),
        allocation.wrapping_add(usize::from(PROGRAM_AT))
    );
    assert!(name.as_ptr() == allocation.wrapping_add(248 + usize::from(offset)));
    assert_eq!(name, &b"xyx"[usize::from(offset)..]);
    kani::cover!(
        fault_at > i64::MAX as u64 && offset == 2,
        "high-offset miss with interior typed borrows"
    );
}

#[derive(Clone, Copy)]
struct SectionRead {
    wide: bool,
    stop: u8,
    attempted: u8,
    last_allocation: *const u8,
}

thread_local! {
    static SECTION_READ: Cell<Option<SectionRead>> = const { Cell::new(None) };
}

fn read_installed_sections(file: &File, at: u64, len: u64) -> io::Result<Vec<u8>> {
    let mut state = SECTION_READ.get().unwrap();
    assert!(file.as_raw_fd() == DESCRIPTOR && at == 64);
    assert!(state.attempted < state.stop);
    assert!(match state.attempted {
        0 => len == 64,
        1 => state.wide && len == 128,
        _ => false,
    });
    state.attempted += 1;
    if state.attempted == state.stop {
        SECTION_READ.set(Some(state));
        return Err(Errno::ACCESS.into());
    }
    let mut bytes = if state.attempted == 1 {
        vec![0; 64]
    } else {
        vec![0; 128]
    };
    bytes[32] = if state.wide { 2 } else { 1 };
    state.last_allocation = bytes.as_ptr();
    SECTION_READ.set(Some(state));
    Ok(bytes)
}

#[kani::proof]
#[kani::stub(super::super::read_file, read_installed_sections)]
#[kani::solver(cadical)]
#[kani::unwind(6)]
fn installed_elf_sections_use_one_positioned_cache() {
    use super::table_driver::Source as _;

    let wide = kani::any();
    let loads = if wide { 2 } else { 1 };
    let stop: u8 = kani::any();
    kani::assume((1..=loads + 1).contains(&stop));
    SECTION_READ.set(Some(SectionRead {
        wide,
        stop,
        attempted: 0,
        last_allocation: std::ptr::null(),
    }));

    let mut fields = [0; 64];
    fields[40] = 64;
    fields[58] = 64;
    let handle = model_file();
    let file = super::Artifact::File(super::FileArtifact {
        file: &handle,
        size: 192,
    });
    let cache = super::Cache::new();
    let data = super::Metadata {
        file: &file,
        cache: &cache,
    };
    let header = fields
        .as_slice()
        .read_at::<FileHeader64<LittleEndian>>(0)
        .unwrap();

    // With an extended count of one, object requests the same row twice.
    // With a count of two, the second request needs a fresh covering block.
    let observed = (super::Decoded { header, data }).sections();
    let state = SECTION_READ.take().unwrap();
    assert!(state.attempted == stop.min(loads));
    assert!(cache.read_error.take().is_none());
    match observed {
        Ok(rows) => {
            assert!(stop > loads && rows.len() == usize::from(loads));
            assert!(rows.as_ptr().cast() == state.last_allocation);
        }
        Err(error) => {
            assert!(stop <= loads);
            assert!(error.raw_os_error() == Some(Errno::ACCESS.raw_os_error()));
        }
    }
    kani::cover!(
        !wide && stop > loads,
        "repeated logical read uses the first allocation"
    );
    kani::cover!(
        wide && stop > loads,
        "larger read supplies the returned rows"
    );
    kani::cover!(stop == 1, "terminal error while loading section zero");
    kani::cover!(
        wide && stop == 2,
        "terminal error while loading the complete table"
    );
}
