//! Fixed-width edits and detection of Nix store references.

#[cfg(verus_keep_ghost)]
use crate::{blank, lexical, scan};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
mod blank;
#[cfg(not(verus_keep_ghost))]
mod lexical;
#[cfg(not(verus_keep_ghost))]
mod positioned;
#[cfg(not(verus_keep_ghost))]
mod scan;

#[cfg(not(verus_keep_ghost))]
pub use blank::blank_store_hashes;

#[cfg(not(verus_keep_ghost))]
use crate::artifact::Artifact;
use scan::HASH_LEN;
#[cfg(not(verus_keep_ghost))]
use scan::scan_candidates;
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::ffi::OsStrExt;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::FileExt;
#[cfg(not(verus_keep_ghost))]
use std::path::{Components, Path};

#[cfg(not(verus_keep_ghost))]
struct PositionedFile<'a>(&'a std::fs::File);

#[cfg(not(verus_keep_ghost))]
impl positioned::Reader for PositionedFile<'_> {
    type Error = io::Error;

    fn read(&mut self, offset: u64, block: &mut [u8]) -> io::Result<()> {
        self.0.read_exact_at(block, offset)
    }
}

/// A known Nix store hash, for fixed-width removal of specific references.
pub struct StoreHash([u8; HASH_LEN]);

proof_trait! {
    pub(crate) trait PathParts<'a> {
        spec { spec fn remaining(&self) -> Seq<Seq<u8>>; }
        fn next_part(&mut self) -> (part: Option<&'a [u8]>) {
            ensures match part {
                Some(name) => old(self).remaining() == seq![name@] + final(self).remaining(),
                None => old(self).remaining().len() == 0 && final(self).remaining().len() == 0,
            },
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> PathParts<'a> for Components<'a> {
    fn next_part(&mut self) -> Option<&'a [u8]> {
        self.next().map(|part| part.as_os_str().as_bytes())
    }
}

verus! {
    type Bytes = Seq<u8>;

    spec fn normal(part: Bytes) -> bool {
        part != b"/"@ && part != b"."@ && part != b".."@
    }

    spec fn suffix_hash(parts: Seq<Bytes>) -> Option<Bytes> {
        if parts.len() > 0 && normal(parts[0]) && !parts.skip(1).contains(b".."@) {
            lexical::item_hash(parts[0])
        } else { None }
    }

    pub closed spec fn hash_view(result: Option<StoreHash>) -> Option<Seq<u8>> {
        match result { Some(hash) => Some(hash.0@), None => None }
    }

    pub closed spec fn bare_hash(bytes: Seq<u8>) -> Option<Seq<u8>> {
        if lexical::valid(bytes) { Some(bytes) } else { None }
    }

    impl StoreHash {
        #[verifier::type_invariant]
        spec fn valid(self) -> bool { lexical::valid(self.0@) }

        pub closed spec fn blanked(&self, before: Seq<u8>, after: Seq<u8>, changed: bool) -> bool {
            &&& (after, changed) == blank::render(before, 0, Some(&self.0))
            &&& after.len() == before.len()
            &&& changed == (after != before)
            &&& changed == (exists|i:int| #[trigger] blank::matches_at(before,i,Some(&self.0)))
            &&& forall|i:int| !#[trigger] blank::matches_at(after,i,Some(&self.0))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures (match r { Some(bytes) => Some(bytes@), None => None }) == suffix_hash(parts.remaining()),
        r matches Some(bytes) ==> lexical::valid(bytes@),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn hash_suffix<'a>(mut parts: impl PathParts<'a>) -> Option<[u8; HASH_LEN]> {
    proof_decl! { let ghost original = parts.remaining(); }
    let item = parts.next_part()?;
    proof! { assert(item@ == original[0]); }
    // A valid hash-name is always a normal component.
    let hash = lexical::from_component(item, false)?;
    proof! {
        reveal_byteslit(b"/");
        reveal_byteslit(b".");
        reveal_byteslit(b"..");
        assert(lexical::item_hash(original[0]) == Some(hash@));
        assert(normal(original[0]));
        assert(parts.remaining() =~= original.skip(1));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant original.skip(1).contains(b".."@) == parts.remaining().contains(b".."@),
        decreases parts.remaining().len(),
    ))]
    loop {
        proof_decl! { let ghost before = parts.remaining(); }
        let Some(part) = parts.next_part() else {
            return Some(hash);
        };
        if crate::bytes::equal(part, b"..") {
            proof! {
                assert(before[0] == b".."@);
                assert(before.contains(b".."@));
            }
            return None;
        }
        proof! {
            let tail = parts.remaining();
            assert(before[0] != b".."@);
            assert(tail =~= before.skip(1));
            assert(before.contains(b".."@) == tail.contains(b".."@)) by {
                if before.contains(b".."@) {
                    let i = choose|i:int| 0 <= i < before.len() && before[i] == b".."@;
                    assert(tail[i-1] == b".."@);
                }
                if tail.contains(b".."@) {
                    let i = choose|i:int| 0 <= i < tail.len() && tail[i] == b".."@;
                    assert(before[i+1] == b".."@);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreHash {
    /// Accept a bare hash of exactly 32 Nix base32 bytes.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(hash =>
        ensures hash_view(hash) == bare_hash(bytes@),
    ))]
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Some(Self(lexical::bare(bytes)?))
    }

    /// Parse the first store path component lexically. Paths with `..`
    /// below the store directory are rejected.
    #[must_use]
    #[cfg(not(verus_keep_ghost))]
    pub fn from_store_path(store_dir: &Path, path: &Path) -> Option<Self> {
        Self::from_parts(store_dir.components(), path.components())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures hash_view(r) == if prefix.remaining().is_prefix_of(path.remaining()) {
            suffix_hash(path.remaining().skip(prefix.remaining().len() as int))
        } else { None },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn from_parts<'a>(
        mut prefix: impl PathParts<'a>,
        mut path: impl PathParts<'a>,
    ) -> Option<Self> {
        proof_decl! {
            let ghost base = prefix.remaining();
            let ghost full = path.remaining();
            let ghost mut n = 0int;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= n <= base.len(), n <= full.len(),
                prefix.remaining() == base.skip(n), path.remaining() == full.skip(n),
                base.take(n) == full.take(n),
            decreases base.len() - n,
        ))]
        loop {
            proof_decl! { let ghost before_prefix = prefix.remaining(); }
            let Some(expected) = prefix.next_part() else {
                proof! { assert(n == base.len()); assert(base =~= full.take(n)); }
                let hash = hash_suffix(path)?;
                proof! { assert(lexical::valid(hash@)); }
                return Some(Self(hash));
            };
            proof! {
                assert(before_prefix.len() > 0);
                assert(before_prefix[0] == expected@);
                assert(before_prefix[0] == base[n]);
                assert(before_prefix.skip(1) =~= prefix.remaining());
                assert(before_prefix.skip(1) =~= base.skip(n+1));
            }
            proof_decl! { let ghost before_path = path.remaining(); }
            let actual = path.next_part()?;
            proof! {
                assert(before_path.len() > 0);
                assert(before_path[0] == actual@);
                assert(before_path[0] == full[n]);
            }
            if !crate::bytes::equal(expected, actual) {
                proof! {
                    if base.is_prefix_of(full) { assert(full[n] == base[n]); }
                }
                return None;
            }
            proof! {
                assert(before_path.skip(1) =~= path.remaining());
                assert(before_path.skip(1) =~= full.skip(n+1));
                assert(base.take(n+1) =~= full.take(n+1));
                n = n + 1;
            }
        }
    }

    /// Replace nonoverlapping matches with `e` bytes, including bare hashes.
    /// Use only where the references to this item are incidental.
    #[cfg_attr(verus_keep_ghost, verus_spec(changed =>
        ensures self.blanked(old(bytes)@, final(bytes)@, changed),
    ))]
    pub fn blank_in(&self, bytes: &mut [u8]) -> bool {
        proof! {
            use_type_invariant(self);
            blank::normal_form(bytes@,0,Some(&self.0));
            assert(bytes@.skip(0) =~= bytes@);
        }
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
#[cfg(not(verus_keep_ghost))]
pub fn contains_store_hash_candidate(output: &Artifact<'_>) -> io::Result<bool> {
    let size = output.size();
    match output {
        Artifact::Bytes(bytes) => {
            let mut run = 0;
            Ok(scan_candidates(bytes, &mut run))
        }
        Artifact::File(open) => positioned::scan_file(&mut PositionedFile(open.handle()), size),
    }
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
