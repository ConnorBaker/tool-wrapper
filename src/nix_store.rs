//! Fixed-width edits and detection of Nix store references.

#[cfg(verus_keep_ghost)]
use crate::std_os_str::os_bytes;
#[cfg(verus_keep_ghost)]
use crate::std_path::{components, remaining};
#[cfg(verus_keep_ghost)]
use crate::{blank, lexical, positioned, scan};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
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
#[cfg(verus_keep_ghost)]
use crate::{
    artifact_positioned_file::{Reads, stable_image},
    artifact_storage::Storage as ArtifactStorage,
    installed_open::slot,
    transfers::advancing,
};
#[cfg(verus_keep_ghost)]
type Artifact<'a> = ArtifactStorage<&'a mut [u8], &'a std::fs::File>;
use scan::HASH_LEN;
use std::ffi::OsStr;
use std::io;
use std::os::unix::ffi::OsStrExt;
#[cfg(test)]
use std::os::unix::fs::FileExt;
use std::path::Path;

/// A known Nix store hash, for fixed-width removal of specific references.
pub struct StoreHash([u8; HASH_LEN]);

verus! {
    type Bytes = Seq<u8>;

    pub closed spec fn suffix_hash(parts: Seq<Bytes>) -> Option<Bytes> {
        if parts.len() > 0 && !parts.skip(1).contains(b".."@) {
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures hash_view(r) == if components(store_dir).is_prefix_of(components(path)) {
            suffix_hash(components(path).skip(components(store_dir).len() as int))
        } else { None },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub fn from_store_path(store_dir: &Path, path: &Path) -> Option<Self> {
        let prefix = store_dir.iter();
        let mut parts = path.iter();
        proof_decl! {
            let ghost left = prefix.remaining();
            let ghost right = parts.remaining();
            let ghost base = components(store_dir);
            let ghost full = components(path);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant iter.iter.obeys_prophetic_iter_laws(), iter.seq() == left,
                iter.index() <= right.len(), parts.obeys_prophetic_iter_laws(),
                parts.remaining() == right.skip(iter.index()),
                base.take(iter.index()) == full.take(iter.index()),
            ensures parts.remaining() == right.skip(base.len() as int), base.is_prefix_of(full),
        ))]
        for expected in prefix {
            proof_decl! { let ghost n = iter.index(); }
            let actual = parts.next()?;
            let expected_bytes = expected.as_bytes();
            let actual_bytes = actual.as_bytes();
            proof! {
                assert(expected == left[n]);
                assert(actual == right[n]);
                assert(expected_bytes@ == base[n]);
                assert(actual_bytes@ == full[n]);
            }
            if !crate::bytes::equal(expected_bytes, actual_bytes) {
                return None;
            }
            proof! {
                assert(parts.remaining() =~= right.skip(n+1));
                assert(base.take(n+1) =~= full.take(n+1));
            }
        }
        proof_decl! { let ghost original = remaining(&parts); }
        proof! { assert(original =~= full.skip(base.len() as int)); }
        let item = parts.next()?.as_bytes();
        proof! { assert(item@ == original[0]); }
        let hash = lexical::from_component(item)?;
        proof_decl! { let ghost suffix = parts.remaining(); }
        let has_parent = parts.any({
            #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == (os_bytes(part) == b".."@),))]
            |part: &OsStr| crate::bytes::equal(part.as_bytes(), b"..")
        });
        proof! {
            assert(lexical::item_hash(original[0]) == Some(hash@));
            let bytes = suffix.map_values(|part: &OsStr| os_bytes(part));
            assert(bytes =~= original.skip(1));
            if has_parent {
                let i = suffix.len() - parts.remaining().len() - 1;
                assert(bytes[i] == b".."@);
            } else {
                assert forall |i: int| 0 <= i < bytes.len() implies bytes[i] != b".."@ by {
                    assert(bytes[i] == os_bytes(suffix[i]));
                }
            }
        }
        if has_parent { None } else { Some(Self(hash)) }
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
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires scan_ready(output,image@),
    ensures scan_report(output,image@,old(log)@,final(log)@,r),
))]
pub fn contains_store_hash_candidate(
    output: &Artifact<'_>,
    #[cfg(verus_keep_ghost)] image: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] log: &mut Ghost<Reads>,
) -> io::Result<bool> {
    match output {
        Artifact::Bytes(bytes) => {
            let mut run = 0;
            Ok(scan::scan_candidates(bytes, &mut run))
        }
        Artifact::File(open) => positioned::scan_file(
            open.file,
            open.size,
            #[cfg(verus_keep_ghost)]
            image,
            #[cfg(verus_keep_ghost)]
            log,
        ),
    }
}

verus! {
    pub closed spec fn scan_ready(output:&Artifact, image:Seq<u8>) -> bool {
        match output {
            Artifact::Bytes(_) => true,
            Artifact::File(open) => stable_image(open.file,image) && open.size <= image.len(),
        }
    }

    pub closed spec fn scan_report(
        output:&Artifact,image:Seq<u8>,before:Reads,after:Reads,r:io::Result<bool>,
    ) -> bool {
        match output {
            Artifact::Bytes(bytes) => after == before && r == Ok(scan::has_candidate(bytes@)),
            Artifact::File(open) => {
                &&& positioned::scanned(slot(open.file),image,open.size,before,after,r)
                &&& r is Ok ==> r == Ok(scan::has_candidate(image.take(open.size as int)))
                &&& open.size < HASH_LEN ==> after == before
                &&& advancing(before.0.len(),after.0) ==> r is Ok
            },
        }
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
