//! Fixed-width edits and detection of Nix store references.

mod blank;
mod lexical;
mod positioned;
mod scan;

use crate::artifact::Artifact;
use scan::{HASH_LEN, scan_candidates};
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::FileExt;
use std::path::{Component, Path};

struct PositionedFile<'a>(&'a std::fs::File);

impl positioned::Reader for PositionedFile<'_> {
    type Error = io::Error;

    fn read(&mut self, offset: u64, block: &mut [u8]) -> io::Result<()> {
        self.0.read_exact_at(block, offset)
    }
}

/// A known Nix store hash, for fixed-width removal of specific references.
pub struct StoreHash([u8; HASH_LEN]);

impl StoreHash {
    /// Accept a bare hash of exactly 32 Nix base32 bytes.
    #[must_use]
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        lexical::bare(bytes).map(Self)
    }

    /// Parse the first store path component lexically. Paths with `..`
    /// below the store directory are rejected.
    #[must_use]
    pub fn from_store_path(store_dir: &Path, path: &Path) -> Option<Self> {
        let mut components = path.strip_prefix(store_dir).ok()?.components();
        let first = match components.next() {
            Some(Component::Normal(item)) => Some(item.as_bytes()),
            _ => None,
        };
        lexical::from_components(first, components.map(|part| part == Component::ParentDir))
            .map(Self)
    }

    /// Replace nonoverlapping matches with `e` bytes, including bare hashes.
    /// Use only where the references to this item are incidental.
    pub fn blank_in(&self, bytes: &mut [u8]) -> bool {
        blank::blank(bytes, Some(&self.0))
    }
}

/// Test for any run of at least 32 Nix base32 bytes.
///
/// The caller needs a set of known hashes to tell whether a match is a store reference.
/// File scans preserve the seek position and use at most 64 KiB of scratch space.
/// A length below 32 requires no read. Otherwise each positioned read must
/// fill its whole block before that block is inspected. A match ends the scan.
///
/// # Errors
/// Returns a positioned read error if an inspected part of the file cannot be read.
pub fn contains_store_hash_candidate(output: &Artifact<'_>) -> io::Result<bool> {
    match output {
        Artifact::Bytes(bytes) => {
            let mut run = 0;
            Ok(scan_candidates(bytes, &mut run))
        }
        Artifact::File(open) => {
            positioned::scan_file(&mut PositionedFile(open.handle()), output.size())
        }
    }
}

/// Replace each group of 32 consecutive Nix base32 bytes with `e` bytes.
///
/// This matches potential references, including bare hashes. Pass only metadata
/// whose references the caller has determined are incidental.
pub fn blank_store_hashes(bytes: &mut [u8]) -> bool {
    blank::blank(bytes, None)
}

#[cfg(test)]
#[test]
fn scans_a_candidate_ending_in_the_last_byte_of_a_file() -> io::Result<()> {
    use std::io::{Seek, SeekFrom};

    let mut file = tempfile::tempfile()?;
    let boundary = positioned::BLOCK_SIZE;
    let size = boundary + 1;
    file.write_all_at(&[b'0'; HASH_LEN], size - HASH_LEN as u64)?;
    file.seek(SeekFrom::Start(5))?;

    let scan = || contains_store_hash_candidate(&Artifact::file(&file)?);
    file.set_len(boundary)?;
    assert!(!scan()?);
    file.write_all_at(b"0", boundary)?;
    assert!(scan()?);
    file.write_all_at(b"e", boundary)?;
    assert!(!scan()?);
    let snapshot = Artifact::file(&file)?;
    file.set_len(boundary)?;
    assert_eq!(
        contains_store_hash_candidate(&snapshot).unwrap_err().kind(),
        io::ErrorKind::UnexpectedEof
    );
    assert_eq!(file.stream_position()?, 5);
    Ok(())
}

#[cfg(test)]
#[test]
fn a_full_block_must_arrive_before_it_can_match() -> io::Result<()> {
    let file = tempfile::tempfile()?;
    let scan = || contains_store_hash_candidate(&Artifact::file(&file)?);
    file.set_len(HASH_LEN as u64 - 1)?;
    assert!(!scan()?);
    file.write_all_at(&[b'0'; HASH_LEN], 0)?;
    assert!(scan()?);
    file.set_len(HASH_LEN as u64 + 1)?;
    let snapshot = Artifact::file(&file)?;
    file.set_len(HASH_LEN as u64)?;
    assert_eq!(
        contains_store_hash_candidate(&snapshot).unwrap_err().kind(),
        io::ErrorKind::UnexpectedEof
    );
    file.set_len(positioned::BLOCK_SIZE + 1)?;
    let snapshot = Artifact::file(&file)?;
    file.set_len(positioned::BLOCK_SIZE)?;
    assert!(contains_store_hash_candidate(&snapshot)?);
    Ok(())
}

#[cfg(test)]
#[test]
fn extracts_the_hash_from_the_first_normal_component() {
    use std::ffi::OsStr;
    let store = Path::new("/nix/store");
    let valid = store.join(OsStr::from_bytes(
        b"./00000000000000000000000000000000-\xff//./lib",
    ));
    assert_eq!(
        StoreHash::from_store_path(store, &valid).unwrap().0,
        [b'0'; HASH_LEN]
    );
    assert!(StoreHash::from_store_path(store, store).is_none());
    assert!(StoreHash::from_store_path(store, &valid.join("../lib")).is_none());
    assert!(
        StoreHash::from_store_path(store, &store.join("0000000000000000000000000000000e-name"))
            .is_none()
    );
    assert!(StoreHash::from_bytes(b"000000000000000000000000000000000").is_none());
}
