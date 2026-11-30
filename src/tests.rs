use crate::ByteEdits;
use crate::artifact::{Artifact, edit_elf_sections};
use crate::nix_store::{StoreHash, blank_store_hashes, contains_store_hash_candidate};
use std::path::Path;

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
    assert!(contains_store_hash_candidate(&Artifact::Bytes(&mut bytes)).unwrap());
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
    assert!(!contains_store_hash_candidate(&Artifact::Bytes(&mut bytes)).unwrap());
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
fn borrowed_artifact_rewrite_preserves_its_length() -> std::io::Result<()> {
    let mut bytes = *b"old";
    let mut artifact = Artifact::Bytes(&mut bytes);
    artifact.rewrite(|_| Ok(None))?;
    let error = artifact
        .rewrite(|_| Ok(Some(b"longer".to_vec())))
        .unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::InvalidInput);
    artifact.rewrite(|bytes| {
        assert_eq!(bytes, b"old");
        Ok(Some(b"new".to_vec()))
    })?;
    assert_eq!(&bytes, b"new");
    Ok(())
}

#[test]
fn elf_parser_rejects_truncated_buffers() {
    let mut header = [0; 64];
    header[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    header[40..48].copy_from_slice(&64u64.to_le_bytes());
    header[58..60].copy_from_slice(&64u16.to_le_bytes());
    assert!(
        edit_elf_sections(&mut Artifact::Bytes(&mut header), b".metadata", |_| panic!(
            "called editor for a malformed ELF file"
        ))
        .is_err()
    );
}

#[test]
fn compressed_elf_sections_are_rejected_only_when_selected() {
    const SH_SIZE: usize = 64;
    let mut elf = vec![0; SH_SIZE * 5];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[40..48].copy_from_slice(&(SH_SIZE as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(SH_SIZE as u16).to_le_bytes());
    elf[58..60].copy_from_slice(&(SH_SIZE as u16).to_le_bytes());
    elf[60..62].copy_from_slice(&4u16.to_le_bytes());
    elf[62..64].copy_from_slice(&1u16.to_le_bytes());
    let strings = b"\0.edit\0.other\0";
    let names = elf.len();
    elf.extend_from_slice(strings);
    elf.extend_from_slice(b"ab");

    let section = |elf: &mut [u8], index: usize, name: u32, kind: u32, flags: u64, offset, size| {
        let start = (index + 1) * SH_SIZE;
        let header = &mut elf[start..start + SH_SIZE];
        header[..4].copy_from_slice(&name.to_le_bytes());
        header[4..8].copy_from_slice(&kind.to_le_bytes());
        header[8..16].copy_from_slice(&flags.to_le_bytes());
        header[24..32].copy_from_slice(&(offset as u64).to_le_bytes());
        header[32..40].copy_from_slice(&(size as u64).to_le_bytes());
    };
    use object::elf::{SHF_COMPRESSED, SHT_PROGBITS, SHT_STRTAB};
    section(&mut elf, 1, 0, SHT_STRTAB.0, 0, names, strings.len());
    let first = names + strings.len();
    section(&mut elf, 2, 1, SHT_PROGBITS.0, 0, first, 1);
    let compressed = SHF_COMPRESSED.0;
    section(&mut elf, 3, 1, SHT_PROGBITS.0, compressed, first + 1, 1);

    let error = edit_elf_sections(&mut Artifact::Bytes(&mut elf), b".edit", |_| {
        panic!("validation must precede the first edit")
    })
    .unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::Unsupported);
    assert_eq!(&elf[first..], b"ab");

    section(&mut elf, 3, 7, SHT_PROGBITS.0, compressed, first + 1, 1);
    let changed = edit_elf_sections(&mut Artifact::Bytes(&mut elf), b".edit", |bytes| {
        bytes[0] = b'z';
        true
    });
    assert!(changed.unwrap());
    assert_eq!(&elf[first..], b"zb");
}

#[cfg(all(
    target_os = "linux",
    target_pointer_width = "64",
    target_endian = "little"
))]
#[test]
fn elf_file_edits_respect_size_and_preserve_the_callers_seek_offset() -> std::io::Result<()> {
    use std::fs::File;
    use std::io::{Seek, SeekFrom};

    let mut file = File::open(std::env::current_exe()?)?;
    let size = file.metadata()?.len();
    file.seek(SeekFrom::Start(5))?;

    let mut visited = false;
    let changed = edit_elf_sections(
        &mut Artifact::File { file: &file, size },
        b".text",
        |bytes| {
            assert!(!bytes.is_empty());
            visited = true;
            false
        },
    )?;

    assert!(visited);
    assert!(!changed);
    assert!(
        edit_elf_sections(
            &mut Artifact::File {
                file: &file,
                size: 64,
            },
            b".tool-wrapper-test-missing",
            |_| panic!("called editor for a truncated ELF file"),
        )
        .is_err()
    );
    assert_eq!(file.stream_position()?, 5);
    Ok(())
}

#[test]
fn archive_layout_is_validated_before_editing() {
    use crate::artifact::normalize_archive_metadata;

    let header = format!(
        "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
        "member/", 1234, 1000, 1000, 644, 3,
    );
    let valid = [b"!<arch>\n".as_slice(), header.as_bytes(), b"ok!\n"].concat();
    for original in [
        valid[..valid.len() - 1].to_vec(),
        [valid.as_slice(), b"truncated"].concat(),
    ] {
        let mut malformed = original.clone();
        assert!(normalize_archive_metadata(&mut Artifact::Bytes(&mut malformed)).is_err());
        assert_eq!(malformed, original);
    }

    let mut normalized = valid;
    normalize_archive_metadata(&mut Artifact::Bytes(&mut normalized)).unwrap();
    assert_eq!(&normalized[24..48], b"0           0     0     ");
    assert_eq!(&normalized[68..], b"ok!\n");
}

#[test]
fn thin_archive_members_are_normalized_without_their_contents() {
    use crate::artifact::normalize_archive_metadata;

    let header = |name: &str, size: u64| {
        format!(
            "{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}`\n",
            1234, 1000, 1000, 100644
        )
    };
    // A thin archive stores its tables, padded to an even size. Its members are files next to
    // the archive, also the two whose names only begin like the name of a table.
    for table in ["/", "//", "/SYM64/"] {
        let mut archive = [
            "!<thin>\n",
            &header(table, 15),
            "a-long-name.o/\n\n",
            &header("/0", 4096),
            &header("//x", 60),
            &header("/SYM64/x", 60),
            &header("short.o/", 3),
        ]
        .concat()
        .into_bytes();
        let original = archive.clone();
        normalize_archive_metadata(&mut Artifact::Bytes(&mut archive)).unwrap();
        for member in [8, 84, 144, 204, 264] {
            assert_eq!(
                &archive[member + 16..member + 40],
                b"0           0     0     "
            );
        }
        let unchanged = |bytes: &[u8]| {
            [
                &bytes[..24],
                &bytes[48..100],
                &bytes[124..160],
                &bytes[184..220],
                &bytes[244..280],
                &bytes[304..],
            ]
            .concat()
        };
        assert_eq!(unchanged(&archive), unchanged(&original));
    }
}

#[test]
fn an_even_sized_thin_archive_table_has_no_padding() {
    use crate::artifact::normalize_archive_metadata;

    let table = b"even-name.o/\n\n";
    let header = |name: &str, size: usize| {
        format!(
            "{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}`\n",
            1, 2, 3, 100644
        )
    };
    let mut archive = b"!<thin>\n".to_vec();
    archive.extend_from_slice(header("//", table.len()).as_bytes());
    archive.extend_from_slice(table);
    let member = archive.len();
    archive.extend_from_slice(header("/0", 123).as_bytes());
    let mut expected = archive.clone();
    for offset in [8, member] {
        expected[offset + 16..offset + 40].copy_from_slice(b"0           0     0     ");
    }

    normalize_archive_metadata(&mut Artifact::Bytes(&mut archive)).unwrap();
    assert_eq!(archive, expected);
}

#[test]
fn thin_paths_resolve_inline_names_and_coalesce_repeated_references() {
    use crate::archive::Archive;

    let header = |name: &str, size: usize| format!("{name:<16}{:<32}{size:<10}`\n", "0");
    let long = b"dir/long_object_name.o/\n";
    let mut data = b"!<thin>\n".to_vec();
    data.extend(header("/", 200).bytes());
    let symbols = data.len()..data.len() + 200;
    data.resize(symbols.end, 0);
    data.extend(header("//", long.len()).bytes());
    data.extend(long);
    assert!(data.len().is_multiple_of(2));
    for name in ["a/b/", "/0", "/0"] {
        data.extend(header(name, 100).bytes());
    }
    let mut archive = Archive::open(data.len() as u64, |offset, into: &mut [u8]| {
        let offset = offset as usize;
        assert!(offset + into.len() <= symbols.start || offset >= symbols.end);
        into.copy_from_slice(&data[offset..offset + into.len()]);
        Ok(())
    })
    .unwrap()
    .unwrap();
    let mut paths = Vec::new();
    archive
        .visit_thin_paths(|name| paths.push(name.to_vec()))
        .unwrap();
    assert_eq!(paths, [b"a".as_slice(), b"dir/long_object_name.o"]);
}
