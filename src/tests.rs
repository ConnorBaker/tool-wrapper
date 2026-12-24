use crate::ByteEdits;
use crate::artifact::{Artifact, edit_elf_sections, normalize_archive_metadata};
use crate::nix_store::{StoreHash, blank_store_hashes, contains_store_hash_candidate};
use std::fs::File;
use std::io::{self, ErrorKind};
use std::os::unix::fs::FileExt;
use std::path::Path;

// A sibling test can fork while a lease is live. Even a close-on-exec
// descriptor keeps the lock until the child actually enters its new image.
#[cfg(feature = "wrapper")]
pub(super) fn in_lease_test_child(name: &str) -> io::Result<bool> {
    let args = ["--exact", name];
    if std::env::args_os().skip(1).eq(args) {
        return Ok(true);
    }
    let output = std::process::Command::new(std::env::current_exe()?)
        .args(args)
        .output()?;
    assert!(
        output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed;"),
        "{output:?}"
    );
    Ok(false)
}

#[test]
fn blanks_complete_nix_hash_candidates_in_place() {
    let hash = b"0123456789abcdfghijklmnpqrsvwxyz";
    let replacement = [b'e'; 32];
    let short = &hash[..31];
    let mut bytes = [
        b"\xff/store/".as_slice(),
        hash,
        b"-name\0",
        hash,
        hash,
        b"0",
        b"=",
        short,
    ]
    .concat();
    assert!(on_file(&mut bytes, |file| contains_store_hash_candidate(file)).unwrap());
    assert!(blank_store_hashes(&mut bytes));
    assert_eq!(
        bytes,
        [
            b"\xff/store/".as_slice(),
            &replacement,
            b"-name\0",
            &replacement,
            &replacement,
            b"0",
            b"=",
            short
        ]
        .concat()
    );
    assert!(!on_file(&mut bytes, |file| contains_store_hash_candidate(file)).unwrap());
    assert!(!blank_store_hashes(&mut bytes));
}

#[test]
fn blanks_only_the_requested_hash_even_inside_longer_runs() {
    let store = Path::new("/custom/store");
    let hash = b"0123456789abcdfghijklmnpqrsvwxyz";
    let other = b"123456789abcdfghijklmnpqrsvwxyz0z".as_slice();
    let path = Path::new("/custom/store/0123456789abcdfghijklmnpqrsvwxyz-package/lib");
    assert!(StoreHash::from_store_path(Path::new("/nix/store"), path).is_none());
    assert!(
        StoreHash::from_store_path(store, &store.join("0123456789abcdfghijklmnpqrsvwxyz-"))
            .is_none()
    );
    let target = StoreHash::from_store_path(store, path).unwrap();
    assert!(StoreHash::from_store_path(store, &path.join("../../another-item")).is_none());
    let mut bytes = [other, hash, hash].concat();
    assert!(target.blank_in(&mut bytes));
    assert_eq!(bytes, [other, &[b'e'; 32], &[b'e'; 32]].concat());
    assert!(!target.blank_in(&mut bytes));
}

#[test]
fn byte_edits_preserve_untouched_bytes() {
    let input = b"\xffone,two,three\xfe";
    assert_eq!(ByteEdits::new(input).finish(), None);

    let mut edits = ByteEdits::new(input);
    edits.replace(0..0, b">");
    edits.replace(1..4, b"1");
    edits.replace(8..9, b"");
    assert_eq!(
        edits.finish().as_deref(),
        Some(b">\xff1,twothree\xfe".as_slice())
    );
}

#[test]
fn artifact_rewrite_tracks_the_new_length() -> io::Result<()> {
    let file = tempfile::tempfile()?;
    file.write_all_at(b"old", 0)?;
    let mut artifact = Artifact::file(&file)?;
    artifact.rewrite(|_| Ok(None))?;
    for (before, after) in [(&b"old"[..], &b"longer"[..]), (b"longer", b"new")] {
        artifact.rewrite(|bytes| {
            assert_eq!(bytes, before);
            Ok(Some(after.to_vec()))
        })?;
        assert_eq!(artifact.size(), after.len() as u64);
        assert_eq!(artifact.read(0, artifact.size())?, after);
    }
    Ok(())
}

// Compare every byte after success or failure, including edits outside
// the selected ranges, on the same descriptor used by the editor.
#[track_caller]
fn on_file<T>(image: &mut [u8], run: impl FnOnce(&mut Artifact<'_>) -> T) -> T {
    let file = tempfile::tempfile().unwrap();
    file.write_all_at(image, 0).unwrap();
    let result = run(&mut Artifact::file(&file).unwrap());
    assert_eq!(file.metadata().unwrap().len(), image.len() as u64);
    file.read_exact_at(image, 0).unwrap();
    result
}

#[test]
fn elf_parser_rejects_truncated_buffers() {
    let mut header = [0; 64];
    header[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    header[40..48].copy_from_slice(&64u64.to_le_bytes());
    header[58..60].copy_from_slice(&64u16.to_le_bytes());
    reject_elf(
        &mut header,
        b".metadata",
        "called editor for a malformed ELF file",
    );
}

#[track_caller]
fn reject_elf(bytes: &mut [u8], name: &[u8], early_edit: &str) -> io::Error {
    on_file(bytes, |file| {
        edit_elf_sections(file, name, |_| panic!("{early_edit}"))
    })
    .unwrap_err()
}

// Write the wire fields directly so malformed tests can override individual bytes.
fn elf_header(image: &mut [u8], table: usize, count: u16, names: u16) {
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[20..24].copy_from_slice(&1u32.to_le_bytes());
    image[40..48].copy_from_slice(&(table as u64).to_le_bytes());
    image[52..54].copy_from_slice(&64u16.to_le_bytes());
    image[58..60].copy_from_slice(&64u16.to_le_bytes());
    image[60..62].copy_from_slice(&count.to_le_bytes());
    image[62..64].copy_from_slice(&names.to_le_bytes());
}

fn section(
    table: &mut [u8],
    index: usize,
    name: u32,
    kind: u32,
    flags: u64,
    offset: usize,
    size: usize,
) {
    let h = &mut table[index * 64..][..64];
    h[..4].copy_from_slice(&name.to_le_bytes());
    h[4..8].copy_from_slice(&kind.to_le_bytes());
    h[8..16].copy_from_slice(&flags.to_le_bytes());
    h[24..32].copy_from_slice(&(offset as u64).to_le_bytes());
    h[32..40].copy_from_slice(&(size as u64).to_le_bytes());
}

// A small payload followed by its name table, both outside the section headers.
fn elf_layout_fixture(count: usize, names_index: usize, extended: bool, strings: &[u8]) -> Vec<u8> {
    let payload = 64 + 64 * count;
    let names = payload + 2;
    let mut image = vec![0; names + strings.len()];
    if extended {
        elf_header(&mut image, 64, 0, 0xffff);
        image[64 + 32..64 + 40].copy_from_slice(&(count as u64).to_le_bytes());
        image[64 + 40..64 + 44].copy_from_slice(&(names_index as u32).to_le_bytes());
    } else {
        elf_header(&mut image, 64, count as u16, names_index as u16);
    }
    section(&mut image[64..], names_index, 0, 3, 0, names, strings.len());
    section(&mut image[64..], 1, 1, 1, 0, payload, 1);
    image[names..].copy_from_slice(strings);
    image
}

fn assert_elf_edit(
    mut image: Vec<u8>,
    name: &[u8],
    expected: &[u8],
    edit: fn(&mut [u8]) -> bool,
) -> io::Result<()> {
    let file = tempfile::tempfile()?;
    file.write_all_at(&image, 0)?;
    assert!(edit_elf_sections(&mut Artifact::file(&file)?, name, edit)?);
    file.read_exact_at(&mut image, 0)?;
    assert_eq!(image, expected, "on-disk ELF");
    Ok(())
}

#[test]
fn elf_accepts_the_131_byte_lower_bound() {
    // At offset 3 the null row and ELF identification can coexist. The two
    // unselected header regions may overlap; the matching string table is empty.
    let mut image = [0u8; 131];
    elf_header(&mut image, 3, 2, 1);
    image[3 + 64 + 4] = 3;
    let before = image;
    let mut visits = 0;
    assert!(
        on_file(&mut image, |file| edit_elf_sections(file, b"", |bytes| {
            assert!(bytes.is_empty());
            visits += 1;
            true
        }))
        .unwrap()
    );
    assert_eq!(visits, 1);
    assert_eq!(image, before);
}

#[test]
fn elf_extension_admission_preserves_section_selection_and_overlap_checks() -> io::Result<()> {
    use crate::artifact::{ElfHeaderVersion, edit_elf_sections_with_versions};

    fn accepts_extension(header: ElfHeaderVersion) -> bool {
        header.machine == 0x1234 && header.version == 0x102
    }
    let mut image = elf_layout_fixture(3, 2, false, b"\0x\0");
    image[18..20].copy_from_slice(&0x1234u16.to_le_bytes());
    image[20..24].copy_from_slice(&0x102u32.to_le_bytes());
    let mut expected = image.clone();
    assert_eq!(
        reject_elf(&mut image, b"x", "the default policy accepted an extension").kind(),
        ErrorKind::Unsupported
    );
    assert!(on_file(
        &mut image,
        |file| edit_elf_sections_with_versions(file, b"x", accepts_extension, |bytes| {
            bytes.copy_from_slice(b"z");
            true
        })
    )?);
    expected[64 + 3 * 64] = b'z';
    assert_eq!(image, expected);

    // The matching section now claims the first byte of the ELF header.
    image[128 + 24..128 + 32].fill(0);
    let error = on_file(&mut image, |file| {
        edit_elf_sections_with_versions(file, b"x", accepts_extension, |_| {
            panic!("called the editor on overlapping storage")
        })
    })
    .unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Other);
    Ok(())
}

#[test]
fn elf_one_byte_edit_matches_every_callback_transition() -> io::Result<()> {
    const PAYLOAD: usize = 64 + 3 * 64;
    let mut image = elf_layout_fixture(3, 2, false, b"\0x\0");
    let mut expected = image.clone();
    let file = tempfile::tempfile()?;
    file.write_all_at(&image, 0)?;
    let mut artifact = Artifact::file(&file)?;
    for original in u8::MIN..=u8::MAX {
        for replacement in u8::MIN..=u8::MAX {
            for commit in [false, true] {
                artifact.write(PAYLOAD as u64, &[original])?;
                let mut visits = 0;
                let changed = edit_elf_sections(&mut artifact, b"x", |bytes| {
                    visits += 1;
                    assert_eq!(bytes, &[original]);
                    bytes[0] = replacement;
                    commit
                })?;
                assert_eq!(visits, 1);
                assert_eq!(changed, commit);
                expected[PAYLOAD] = if commit { replacement } else { original };
                file.read_exact_at(&mut image, 0)?;
                assert_eq!(image, expected);
            }
        }
    }
    Ok(())
}

#[test]
fn elf_rejects_inconsistent_tables_before_calling_the_editor() {
    let image = elf_layout_fixture(3, 2, false, b"\0.edit\0\0");
    let names = 64 + 64 * 3 + 2;
    let mut edits = Vec::new();
    for (at, bytes) in [
        (20, &0u32.to_le_bytes()[..]),        // unknown wire format
        (40, &0u64.to_le_bytes()),            // missing section table
        (32, &64u64.to_le_bytes()),           // offset without program entries
        (56, &1u16.to_le_bytes()),            // program entry without storage
        (64 + 4, &1u32.to_le_bytes()),        // reserved section zero as payload
        (names, b"x"),                        // sh_name=0 would refer to text
        (image.len() - 1, b"x"),              // unterminated name-table tail
        (128 + 24, &u64::MAX.to_le_bytes()),  // payload end overflows
        (40, &(u64::MAX - 32).to_le_bytes()), // section-table end overflows
    ] {
        let mut bad = image.clone();
        bad[at..at + bytes.len()].copy_from_slice(bytes);
        edits.push(bad);
    }
    let mut overflowing_program_table = image.clone();
    overflowing_program_table[32..40].copy_from_slice(&(u64::MAX - 32).to_le_bytes());
    overflowing_program_table[54..56].copy_from_slice(&56u16.to_le_bytes());
    overflowing_program_table[56..58].copy_from_slice(&1u16.to_le_bytes());
    edits.push(overflowing_program_table);
    let mut sectionless = image[..64].to_vec();
    sectionless[40..48].fill(0);
    sectionless[58..64].fill(0);
    edits.push(sectionless);
    for mut bad in edits {
        reject_elf(&mut bad, b".edit", "editor invoked for a malformed table");
    }
}

#[test]
fn elf_resolves_large_real_indices_and_rejects_reserved_direct_counts() {
    let mut image = elf_layout_fixture(0xff01, 0xff00, true, b"\0.edit\0\0");
    assert!(
        on_file(&mut image, |file| edit_elf_sections(
            file,
            b".edit",
            |bytes| {
                assert_eq!(bytes, &[0]);
                true
            }
        ))
        .unwrap()
    );
    image[60..62].copy_from_slice(&0xff01u16.to_le_bytes());
    reject_elf(&mut image, b".edit", "reserved e_shnum was used as a count");
}

#[test]
fn elf_empty_name_table_allows_only_zero_name_indices() {
    let mut image = elf_layout_fixture(3, 2, false, b"\0.edit\0\0");
    image[192 + 32..192 + 40].copy_from_slice(&0u64.to_le_bytes());
    reject_elf(&mut image, b"x", "called editor with an empty name table");
    image[128..132].copy_from_slice(&0u32.to_le_bytes());
    assert!(
        !on_file(&mut image, |file| edit_elf_sections(
            file,
            b"x",
            |_| panic!()
        ))
        .unwrap()
    );
    let mut sizes = Vec::new();
    assert!(
        !on_file(&mut image, |file| edit_elf_sections(file, b"", |bytes| {
            sizes.push(bytes.len());
            false
        }))
        .unwrap()
    );
    assert_eq!(sizes, [1, 0]);
}

#[test]
fn elf_long_byte_name_edits_the_expected_payload_on_disk() -> io::Result<()> {
    const TERMINATOR: usize = 8193;
    let mut strings = vec![0xff; TERMINATOR + 1];
    strings[0] = 0;
    strings[TERMINATOR] = 0;
    strings.extend_from_slice(b"xy\0");
    let name = &strings[1..TERMINATOR];
    let image = elf_layout_fixture(3, 2, false, &strings);
    let mut expected = image.clone();
    expected[64 + 3 * 64] = 1; // The payload follows the header and three section headers.
    assert_elf_edit(image, name, &expected, |bytes| {
        assert_eq!(bytes, &[0]);
        bytes[0] = 1;
        true
    })
}

#[test]
fn elf_propagates_positioned_io_failures_within_the_declared_image() -> io::Result<()> {
    let temp = tempfile::NamedTempFile::new()?;
    let file = std::fs::OpenOptions::new().write(true).open(temp.path())?;
    let read_error =
        |mut artifact| edit_elf_sections(&mut artifact, b".edit", |_| panic!()).unwrap_err();
    file.set_len(64)?;
    let expected = file.read_at(&mut [0], 0).unwrap_err();
    assert_eq!(
        read_error(Artifact::file(&file)?).raw_os_error(),
        expected.raw_os_error()
    );
    let snapshot = Artifact::file(temp.as_file())?;
    file.set_len(63)?;
    assert_eq!(read_error(snapshot).kind(), ErrorKind::UnexpectedEof);
    assert_eq!(
        read_error(Artifact::file(&file)?).to_string(),
        "the output is a malformed ELF file"
    );
    let mut image = elf_layout_fixture(3, 2, false, b"\0.edit\0\0");
    temp.as_file().write_all_at(&image, 0)?;
    let reader = File::open(temp.path())?;
    let mut visits = 0;
    let error = edit_elf_sections(&mut Artifact::file(&reader)?, b".edit", |_| {
        visits += 1;
        true
    })
    .unwrap_err();
    assert_eq!(visits, 1);
    let expected = reader.write_at(b"x", 0).unwrap_err();
    assert!(expected.raw_os_error().is_some());
    assert_eq!(error.raw_os_error(), expected.raw_os_error());
    image[192 + 32..192 + 40].copy_from_slice(&(isize::MAX as u64 + 1).to_le_bytes());
    temp.as_file().write_all_at(&image, 0)?;
    assert_eq!(
        read_error(Artifact::file(temp.as_file())?).to_string(),
        "the output is a malformed ELF file"
    );
    Ok(())
}

#[test]
fn elf_checks_name_table_and_selected_section_storage_before_editing() {
    use object::elf::{SHF_COMPRESSED, SHT_NULL, SHT_PROGBITS, SHT_STRTAB};

    let header_size = 64;
    let mut elf = vec![0; header_size * 5];
    elf_header(&mut elf, header_size, 4, 1);
    let strings = b"\0.edit\0.other\0";
    let names = elf.len();
    elf.extend_from_slice(strings);
    elf.extend_from_slice(b"ab");

    let payload = |elf: &mut [u8], index, name, flags, offset| {
        section(
            &mut elf[64..],
            index,
            name,
            SHT_PROGBITS.0,
            flags,
            offset,
            1,
        );
    };
    section(&mut elf[64..], 1, 0, SHT_STRTAB.0, 0, names, strings.len());
    let first = names + strings.len();
    payload(&mut elf, 2, 1, 0, first);
    let compressed = SHF_COMPRESSED.0;
    payload(&mut elf, 3, 1, compressed, first + 1);

    let error = reject_elf(&mut elf, b".edit", "validation must precede the first edit");
    assert_eq!(error.kind(), ErrorKind::Unsupported);
    assert_eq!(&elf[first..], b"ab");

    // The first failed row determines the diagnostic before any payload visit.
    payload(&mut elf, 2, 1, compressed, first);
    payload(&mut elf, 3, strings.len() as u32, 0, first + 1);
    let before = elf.clone();
    assert_eq!(
        reject_elf(&mut elf, b".edit", "called editor after a failed row").kind(),
        ErrorKind::Unsupported
    );
    assert_eq!(
        reject_elf(&mut elf, b".other", "called editor after a bad name").kind(),
        ErrorKind::Other
    );
    assert_eq!(elf, before);
    payload(&mut elf, 2, 1, 0, first);

    payload(&mut elf, 3, 7, compressed, first + 1);
    let changed = on_file(&mut elf, |file| {
        edit_elf_sections(file, b".edit", |bytes| {
            bytes[0] = b'z';
            true
        })
    });
    assert!(changed.unwrap());
    assert_eq!(&elf[first..], b"zb");

    // Reject a selected range that aliases the ELF header, a section header,
    // the name table or an unselected section before invoking any editor.
    for offset in [0, header_size, names, first + 1] {
        payload(&mut elf, 2, 1, 0, offset);
        reject_elf(&mut elf, b".edit", "called editor for overlapping storage");
    }

    // A NULL entry supplies no occupied region. Treating its bytes as a name
    // table would let a distinct .edit section overwrite its own lookup name.
    // Compressed names cannot be interpreted as raw NUL-terminated strings.
    for (kind, flags, target, error_kind) in [
        (SHT_NULL.0, 0, names + 1, ErrorKind::Other),
        (SHT_PROGBITS.0, 0, first, ErrorKind::Other),
        (SHT_STRTAB.0, compressed, first, ErrorKind::Unsupported),
    ] {
        section(&mut elf[64..], 1, 0, kind, flags, names, strings.len());
        payload(&mut elf, 2, 1, 0, target);
        let before = elf.clone();
        let error = reject_elf(
            &mut elf,
            b".edit",
            "called editor with an invalid section-name table",
        );
        assert_eq!(error.kind(), error_kind);
        assert_eq!(elf, before);
    }

    // SHN_XINDEX resolving to SHN_UNDEF also denotes an absent name table.
    elf[62..64].copy_from_slice(&0xffffu16.to_le_bytes());
    section(&mut elf[64..], 1, 0, SHT_STRTAB.0, 0, names, strings.len());
    payload(&mut elf, 2, 1, 0, first);
    let extended_index = header_size + 40; // section zero's sh_link
    elf[extended_index..extended_index + 4].copy_from_slice(&1u32.to_le_bytes());
    assert!(
        !on_file(&mut elf, |file| edit_elf_sections(file, b".edit", |_| {
            false
        }))
        .unwrap()
    );
    elf[extended_index..extended_index + 4].fill(0);
    reject_elf(
        &mut elf,
        b".edit",
        "called editor with an undefined extended name-table index",
    );
}

#[cfg(all(
    target_os = "linux",
    target_pointer_width = "64",
    target_endian = "little"
))]
#[test]
fn elf_file_edits_respect_size_and_preserve_the_callers_seek_offset() -> io::Result<()> {
    use std::io::{Seek, SeekFrom};

    let mut file = File::open(std::env::current_exe()?)?;
    file.seek(SeekFrom::Start(5))?;

    let mut visited = false;
    let changed = edit_elf_sections(&mut Artifact::file(&file)?, b".text", |bytes| {
        assert_ne!(&*bytes, b"");
        visited = true;
        false
    })?;

    assert!(visited);
    assert!(!changed);
    let truncated = tempfile::tempfile()?;
    let mut header = [0; 64];
    file.read_exact_at(&mut header, 0)?;
    truncated.write_all_at(&header, 0)?;
    assert!(
        edit_elf_sections(
            &mut Artifact::file(&truncated)?,
            b".tool-wrapper-test-missing",
            |_| panic!("called editor for a truncated ELF file"),
        )
        .is_err()
    );
    assert_eq!(file.stream_position()?, 5);
    Ok(())
}

fn ar_header(name: &str, size: usize) -> String {
    format!(
        "{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}`\n",
        1234, 1000, 1000, 100_644
    )
}

fn assert_normalized(mut archive: Vec<u8>, headers: &[usize]) {
    let mut expected = archive.clone();
    for &offset in headers {
        expected[offset + 16..offset + 40].copy_from_slice(b"0           0     0     ");
    }
    on_file(&mut archive, normalize_archive_metadata).unwrap();
    assert_eq!(archive, expected);
}

#[test]
fn archive_layout_is_validated_before_editing() {
    let valid = [
        b"!<arch>\n".as_slice(),
        ar_header("member/", 3).as_bytes(),
        b"ok!\n",
    ]
    .concat();
    for original in [
        valid[..valid.len() - 1].to_vec(),
        [valid.as_slice(), b"truncated"].concat(),
    ] {
        let mut malformed = original.clone();
        assert!(on_file(&mut malformed, normalize_archive_metadata).is_err());
        assert_eq!(malformed, original);
    }

    assert_normalized(valid, &[8]);
}

#[test]
fn thin_archive_members_are_normalized_without_their_contents() {
    for kind in ["/", "//", "/SYM64/"] {
        // The first table has one pad byte. The second table is already even.
        for (size, stored) in [(15, "a-long-name.o/\n\n"), (14, "even-name.o/\n\n")] {
            let mut archive = b"!<thin>\n".to_vec();
            let mut headers = vec![archive.len()];
            archive.extend(ar_header(kind, size).bytes());
            archive.extend(stored.bytes());
            // Names beginning like tables are ordinary external members.
            for (name, size) in [("/0", 4096), ("//x", 60), ("/SYM64/x", 60), ("short.o/", 3)] {
                headers.push(archive.len());
                archive.extend(ar_header(name, size).bytes());
            }
            assert_normalized(archive, &headers);
        }
    }
}

#[test]
fn thin_members_resolve_inline_names_and_repeat_references() {
    use crate::archive::Archive;

    let long = b"dir/long_object_name.o/\n";
    let mut data = b"!<thin>\n".to_vec();
    data.extend(ar_header("/", 200).bytes());
    let symbols = data.len()..data.len() + 200;
    data.resize(symbols.end, 0);
    data.extend(ar_header("//", long.len()).bytes());
    data.extend(long);
    assert!(data.len().is_multiple_of(2));
    for name in ["a/b/", "two words/", "/0", "/0"] {
        data.extend(ar_header(name, 100).bytes());
    }
    let mut reads = std::collections::HashSet::new();
    let mut archive = Archive::open(data.len() as u64, |offset, into: &mut [u8]| {
        assert!(reads.insert(offset), "read offset {offset} twice");
        let offset = usize::try_from(offset).unwrap();
        assert!(offset + into.len() <= symbols.start || offset >= symbols.end);
        into.copy_from_slice(&data[offset..offset + into.len()]);
        Ok(())
    })
    .unwrap()
    .unwrap();
    let mut paths = Vec::new();
    let flow = archive
        .visit_thin_members(|_, name| {
            paths.push(name.to_vec());
            Ok(std::ops::ControlFlow::Continue(()))
        })
        .unwrap();
    assert!(flow.is_continue());
    assert_eq!(
        paths,
        [
            b"a".as_slice(),
            b"two words",
            b"dir/long_object_name.o",
            b"dir/long_object_name.o"
        ]
    );

    // The object reader can decode a suffix here, but a GNU archive reference
    // must start at an entry boundary. Earlier valid callbacks still run.
    data.extend(ar_header("/1", 100).bytes());
    let mut archive = Archive::open(data.len() as u64, |offset, into: &mut [u8]| {
        let offset = usize::try_from(offset).unwrap();
        into.copy_from_slice(&data[offset..offset + into.len()]);
        Ok(())
    })
    .unwrap()
    .unwrap();
    let mut prefix = Vec::new();
    let error = archive
        .visit_thin_members(|_, name| {
            prefix.push(name.to_vec());
            Ok(std::ops::ControlFlow::Continue(()))
        })
        .unwrap_err();
    assert_eq!(error.kind(), ErrorKind::InvalidData);
    assert_eq!(prefix, paths);
}

#[test]
fn elf_numbering_selects_the_object_readers_original_file_ranges() -> io::Result<()> {
    use object::{
        LittleEndian,
        elf::FileHeader64,
        read::{
            ReadRef,
            elf::{FileHeader, SectionHeader},
        },
    };

    // Exercise unaligned file coordinates and all eight encodings.
    const TABLE: usize = 145;
    const NAMES: usize = TABLE + 4 * 64;
    for mask in 0u8..8 {
        let mut image = vec![0; 512];
        let count = if mask & 1 == 0 { 4 } else { 0 };
        let names_index = if mask & 2 == 0 { 1 } else { u16::MAX };
        let programs = if mask & 4 == 0 { 1 } else { u16::MAX };
        elf_header(&mut image, TABLE, count, names_index);
        image[32..40].copy_from_slice(&64u64.to_le_bytes());
        image[54..56].copy_from_slice(&56u16.to_le_bytes());
        image[56..58].copy_from_slice(&programs.to_le_bytes());
        if count == 0 {
            image[TABLE + 32] = 4;
        }
        if names_index == u16::MAX {
            image[TABLE + 40] = 1;
        }
        if programs == u16::MAX {
            image[TABLE + 44] = 1;
        }
        let names = b"\0prefix.tag\0.other\0";
        image[NAMES..NAMES + names.len()].copy_from_slice(names);
        let table = &mut image[TABLE..];
        section(table, 1, 0, 3, 0, NAMES, names.len());
        section(table, 2, 7, 1, 0, 480, 2);
        section(table, 3, 12, 1, 0, 448, 2);
        image[448..450].copy_from_slice(b"aa");
        image[480..482].copy_from_slice(b"aa");
        let data = image.as_slice();
        let header = data.read_at::<FileHeader64<LittleEndian>>(0).unwrap();
        let sections = header.sections(LittleEndian, data).unwrap();
        let mut expected = image.clone();
        let mut hits = 0;
        for section in sections.iter() {
            if sections.section_name(LittleEndian, section).unwrap() == b".tag" {
                let (offset, size) = section.file_range(LittleEndian).unwrap();
                expected[offset as usize..(offset + size) as usize].fill(b'x');
                hits += 1;
            }
        }
        assert_eq!(hits, 1);
        assert_elf_edit(image, b".tag", &expected, |bytes| {
            assert_eq!(bytes, b"aa");
            bytes.fill(b'x');
            true
        })?;
    }
    Ok(())
}

#[cfg(feature = "wrapper")]
#[test]
fn file_rewrite_preserves_each_completed_resize() -> io::Result<()> {
    use rustix::fs::{MemfdFlags, SealFlags, fcntl_add_seals, memfd_create};

    let file = File::from(memfd_create(c"rewrite", MemfdFlags::ALLOW_SEALING)?);
    file.write_all_at(b"old", 0)?;
    fcntl_add_seals(&file, SealFlags::WRITE)?;
    let mut artifact = Artifact::file(&file)?;
    let error = artifact
        .rewrite(|input| {
            assert_eq!(input, b"old");
            Ok(Some(b"replace".to_vec()))
        })
        .unwrap_err();
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert_eq!(artifact.size(), 7);
    assert_eq!(artifact.read(0, 7)?, b"old\0\0\0\0");

    fcntl_add_seals(&file, SealFlags::SHRINK)?;
    let error = artifact.rewrite(|_| Ok(Some(Vec::new()))).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert_eq!(artifact.size(), 7);
    assert_eq!(file.metadata()?.len(), 7);
    Ok(())
}

#[test]
fn file_artifact_checks_the_open_descriptor() -> io::Result<()> {
    use std::fs::{self, OpenOptions};
    use std::io::{Seek, SeekFrom};

    let dir = tempfile::tempdir()?;
    let path = dir.path().join("artifact");
    fs::write(&path, b"original")?;
    let append = OpenOptions::new().read(true).append(true).open(&path)?;
    assert_eq!(
        Artifact::file(&append).err().unwrap().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(
        Artifact::file(&File::open(dir.path())?)
            .err()
            .unwrap()
            .kind(),
        ErrorKind::InvalidInput
    );

    let mut file = OpenOptions::new().read(true).write(true).open(&path)?;
    file.seek(SeekFrom::Start(3))?;
    let mut artifact = Artifact::file(&file)?;
    let original = dir.path().join("original");
    fs::rename(&path, &original)?;
    fs::write(&path, b"replacement")?;
    assert_eq!(artifact.size(), 8);
    assert_eq!(artifact.read(0, 8)?, b"original");
    artifact.write(0, b"O")?;
    assert!(artifact.write(8, b"x").is_err());
    assert_eq!(fs::read(&original)?, b"Original");
    assert_eq!(fs::read(&path)?, b"replacement");
    assert_eq!(file.stream_position()?, 3);
    Ok(())
}

#[test]
fn append_changes_through_a_duplicate_do_not_redirect_artifact_edits() -> io::Result<()> {
    use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};

    let image = elf_layout_fixture(3, 2, false, b"\0.edit\0");
    let file = tempfile::tempfile()?;
    file.write_all_at(&image, 0)?;
    let alias = file.try_clone()?;
    let flags = fcntl_getfl(&alias)?;
    let mut artifact = Artifact::file(&file)?;
    let failure = artifact
        .rewrite(|_| {
            fcntl_setfl(&alias, flags | OFlags::APPEND)?;
            Ok(Some(b"shorter".to_vec()))
        })
        .unwrap_err();
    assert_eq!(failure.kind(), ErrorKind::InvalidInput);
    assert_eq!(artifact.size(), image.len() as u64);
    assert_eq!(file.metadata()?.len(), artifact.size());
    assert_eq!(
        artifact.write(0, b"x").unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    let error = edit_elf_sections(&mut artifact, b".edit", |_| {
        panic!("already in append mode")
    })
    .unwrap_err();
    assert_eq!(error.kind(), ErrorKind::InvalidInput);
    fcntl_setfl(&alias, flags)?;
    let error = edit_elf_sections(&mut artifact, b".edit", |bytes| {
        fcntl_setfl(&alias, flags | OFlags::APPEND).unwrap();
        bytes.fill(b'x');
        true
    })
    .unwrap_err();
    assert_eq!(error.kind(), ErrorKind::InvalidInput);
    assert_eq!(file.metadata()?.len(), image.len() as u64);
    assert_eq!(artifact.read(0, artifact.size())?, image);
    Ok(())
}

#[cfg(feature = "wrapper")]
#[test]
fn output_rejects_a_size_change_between_descriptor_observations() -> io::Result<()> {
    let file = tempfile::tempfile()?;
    let observed = file.metadata()?.len();
    file.set_len(7)?;
    assert!(
        crate::artifact::edit_checked(&file, observed, |_| panic!(
            "editor called after a size change"
        ))
        .is_err()
    );
    crate::artifact::edit_checked(&file, 7, |artifact| {
        assert_eq!(artifact.size(), 7);
        Ok(())
    })??;
    Ok(())
}
