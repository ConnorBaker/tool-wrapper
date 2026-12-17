//! Native directory listing operations used by scratch preparation.

use std::ffi::{OsStr, OsString};
use std::fs::{self, DirEntry, Metadata, ReadDir};
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use super::prepare::MarkerFile;

#[cfg(verus_keep_ghost)]
use super::prepare::{Listing, Node, Removal, allowed, component, confined, removed};
#[cfg(verus_keep_ghost)]
use crate::{
    std_os_str::{os_bytes, os_owned_bytes},
    std_path::{path_bytes, spelling},
    std_wait::io_errno,
    unix_path::prefix,
};
#[cfg(verus_keep_ghost)]
pub(super) use std_contracts::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    #[verus::trusted]
    mod std_contracts {
        use super::*;

        // These types represent the Unix std boundary. Keep the pathname once:
        // std puts the spelling into the stream and copies it into entry paths.
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExCursor(ReadDir);

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExEntry(DirEntry);

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExError(io::Error);

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExMetadata(Metadata);

        pub uninterp spec fn nofollow(path: Seq<u8>, reply: io::Result<Metadata>) -> bool;
        pub uninterp spec fn marker_fields(info: &Metadata) -> (bool, u32, u64, u64);

        pub assume_specification[Path::symlink_metadata](path: &Path) -> (r: io::Result<Metadata>)
            ensures nofollow(spelling(path), r);

        pub uninterp spec fn borrowed_path<P>(path: P) -> Option<Seq<u8>>;

        #[verifier::external_body]
        pub proof fn path_from_string(name: &OsStr)
            ensures borrowed_path(name) == Some(os_bytes(name)),
        {}

        pub assume_specification<P: AsRef<Path>>[Path::join::<P>](base: &Path, name: P) -> (r: PathBuf)
            requires borrowed_path(name) matches Some(bytes) && bytes.len() > 0 && bytes[0] != b'/',
            ensures path_bytes(&r) == prefix(spelling(base)) + borrowed_path(name).unwrap();

        pub assume_specification[Metadata::is_file](info: &Metadata) -> (r: bool)
            ensures r == marker_fields(info).0;

        pub assume_specification[<Metadata as MetadataExt>::uid](info: &Metadata) -> (r: u32)
            ensures r == marker_fields(info).1;

        pub assume_specification[<Metadata as MetadataExt>::nlink](info: &Metadata) -> (r: u64)
            ensures r == marker_fields(info).2;

        pub assume_specification[Metadata::len](info: &Metadata) -> (r: u64)
            ensures r == marker_fields(info).3;

        pub uninterp spec fn origin(cursor: &ReadDir) -> Seq<u8>;
        pub uninterp spec fn entry_origin(entry: &DirEntry) -> Seq<u8>;
        pub uninterp spec fn entry_name(entry: &DirEntry) -> Seq<u8>;
        pub uninterp spec fn observed_next(
            before: &ReadDir, after: &ReadDir, reply: Option<io::Result<DirEntry>>,
        ) -> bool;

        pub assume_specification[ Path::read_dir ](path: &Path) -> (r: io::Result<ReadDir>)
            ensures r matches Ok(cursor) ==> origin(&cursor) == spelling(path),
        ;

        pub assume_specification[ <ReadDir as Iterator>::next ](cursor: &mut ReadDir)
            -> (r: Option<io::Result<DirEntry>>)
            ensures origin(final(cursor)) == origin(old(cursor)),
                observed_next(old(cursor), final(cursor), r),
                r matches Some(Ok(entry)) ==> entry_origin(&entry) == origin(old(cursor)) &&
                    component(entry_name(&entry)),
        ;

        pub assume_specification[ DirEntry::file_name ](entry: &DirEntry) -> (r: OsString)
            ensures os_owned_bytes(&r) == entry_name(entry),
        ;

        pub assume_specification[ DirEntry::path ](entry: &DirEntry) -> (r: PathBuf)
            ensures path_bytes(&r) == prefix(entry_origin(entry)) + entry_name(entry),
        ;

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExFileType(std::fs::FileType);

        pub uninterp spec fn directory_entry(entry: &DirEntry) -> bool;
        pub uninterp spec fn directory_type(kind: &std::fs::FileType) -> bool;
        pub uninterp spec fn type_observed(entry: &DirEntry, reply: io::Result<std::fs::FileType>) -> bool;

        pub assume_specification[DirEntry::file_type](entry: &DirEntry)
            -> (r: io::Result<std::fs::FileType>)
            ensures type_observed(entry,r), r matches Ok(kind) ==> directory_type(&kind) == directory_entry(entry);

        pub assume_specification[std::fs::FileType::is_dir](kind: &std::fs::FileType) -> (r: bool)
            ensures r == directory_type(kind);

    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r matches Ok((stream, directory)) ==> origin(&stream) == path@ && path_bytes(&directory)==path@,
))]
pub(super) fn open(path: Vec<u8>) -> io::Result<(ReadDir, PathBuf)> {
    let directory = PathBuf::from(OsString::from_vec(path));
    let stream = directory.as_path().read_dir()?;
    Ok((stream, directory))
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    origin(final(cursor)) == origin(old(cursor)),
    match r {
        Ok(Some((entry, name))) => observed_next(old(cursor), final(cursor), Some(Ok(entry))) &&
            entry_origin(&entry) == origin(old(cursor)) && entry_name(&entry) == name@ && component(name@),
        Ok(None) => observed_next(old(cursor), final(cursor), None),
        Err(error) => observed_next(old(cursor), final(cursor), Some(Err(error))),
    },
))]
pub(super) fn next(cursor: &mut ReadDir) -> io::Result<Option<(DirEntry, Vec<u8>)>> {
    match <ReadDir as Iterator>::next(cursor) {
        Some(Ok(entry)) => {
            let name = entry.file_name().into_vec();
            Ok(Some((entry, name)))
        }
        Some(Err(error)) => Err(error),
        None => Ok(None),
    }
}

verus! {
    #[verus::trusted]
    pub(super) type Child = (Seq<u8>, Seq<u8>, bool);
    #[verus::trusted]
    pub(super) type Subtree = Set<Seq<Seq<u8>>>;

    #[verus::trusted]
    pub(super) open spec fn addressed(path:&PathBuf, child:Child) -> bool {
        component(child.1) && path_bytes(path) == prefix(child.0) + child.1
    }
}

// Stable local bindings confine std's effect to this child.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires addressed(&path, child@), child@.2,
    ensures final(left)@ matches Some(tree) ==> r is Err && tree.subset_of(before@),
))]
fn remove_tree(
    path: PathBuf,
    #[cfg(verus_keep_ghost)] child: Ghost<Child>,
    #[cfg(verus_keep_ghost)] before: Ghost<Subtree>,
    #[cfg(verus_keep_ghost)] left: &mut Ghost<Option<Subtree>>,
) -> io::Result<()> {
    fs::remove_dir_all(path)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires addressed(&path, child@), !child@.2,
    ensures final(left)@ matches Some(tree) ==> r is Err && tree == before@,
))]
fn unlink(
    path: PathBuf,
    #[cfg(verus_keep_ghost)] child: Ghost<Child>,
    #[cfg(verus_keep_ghost)] before: Ghost<Subtree>,
    #[cfg(verus_keep_ghost)] left: &mut Ghost<Option<Subtree>>,
) -> io::Result<()> {
    fs::remove_file(path)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires entry_origin(&entry) == root@,
        component(entry_name(&entry)),
        allowed(old(state)@, old(state)@.context.directory, entry_name(&entry), directory_entry(&entry)),
    ensures type_observed(&entry, final(kind)@), match final(kind)@ {
        Err(error) => r == Err(error) && final(state)@ == old(state)@,
        Ok(_) => removed(old(state)@,final(state)@,old(state)@.context.directory,entry_name(&entry),directory_entry(&entry),r),
    },
))]
pub(super) fn clear(
    entry: DirEntry,
    #[cfg(verus_keep_ghost)] root: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] state: &mut Ghost<Listing<io::Error>>,
    #[cfg(verus_keep_ghost)] kind: &mut Ghost<io::Result<fs::FileType>>,
) -> io::Result<()> {
    let observed = entry.file_type();
    proof! { *kind = Ghost(observed); }
    let recursive = observed?.is_dir();
    let path = entry.path();
    #[cfg(verus_keep_ghost)]
    let child = verus_exec_expr!(Ghost((root@,entry_name(&entry),directory_entry(&entry))));
    #[cfg(verus_keep_ghost)]
    let before = verus_exec_expr!(Ghost(state@.contents[child@.1].descendants));
    #[cfg(verus_keep_ghost)]
    let mut left = verus_exec_expr!(Ghost(None));
    let reply = if recursive {
        remove_tree(
            path,
            #[cfg(verus_keep_ghost)]
            child,
            #[cfg(verus_keep_ghost)]
            before,
            #[cfg(verus_keep_ghost)]
            &mut left,
        )
    } else {
        unlink(
            path,
            #[cfg(verus_keep_ghost)]
            child,
            #[cfg(verus_keep_ghost)]
            before,
            #[cfg(verus_keep_ghost)]
            &mut left,
        )
    };
    proof! {
        let view = state@;
        let name = child@.1;
        let event = Removal { parent: view.context.directory, name, recursive, result: reply };
        let contents = match left@ {
            Some(descendants) => view.contents.insert(name, Node { directory: recursive, descendants }),
            None => view.contents.remove(name),
        };
        assert(contents.insert(name,view.contents[name]) =~= view.contents);
        assert(confined(recursive,reply,view.contents[name],contents.get(name)));
        *state = Ghost(Listing { contents, selected: None, removals: view.removals.push(event), ..view });
    }
    reply
}

verus! {
    pub(super) open spec fn project_marker(reply: io::Result<Metadata>) -> io::Result<Option<MarkerFile>> {
        match reply {
            Ok(info) => {
                let (regular, uid, links, size) = marker_fields(&info);
                Ok(Some(MarkerFile { regular, uid, links, size }))
            }
            Err(error) if io_errno(&error) == Some(super::acquire::ENOENT) => Ok(None),
            Err(error) => Err(error),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r.regular,r.uid,r.links,r.size) == marker_fields(&info),
))]
pub(super) fn marker_file(info: Metadata) -> MarkerFile {
    MarkerFile {
        regular: info.is_file(),
        uid: info.uid(),
        links: info.nlink(),
        size: info.len(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires component(marker@),
    ensures nofollow(prefix(spelling(directory)) + marker@, final(sample)@),
        r == project_marker(final(sample)@),
))]
pub(super) fn inspect_marker(
    directory: &Path,
    marker: &[u8],
    #[cfg(verus_keep_ghost)] sample: &mut Ghost<io::Result<Metadata>>,
) -> io::Result<Option<MarkerFile>> {
    let name = OsStr::from_bytes(marker);
    proof! { path_from_string(name); }
    let path = directory.join(name);
    let reply = path.as_path().symlink_metadata();
    proof! { *sample = Ghost(reply); }
    match reply {
        Ok(info) => {
            let marker = marker_file(info);
            proof! { assert(project_marker(reply) == Ok(Some(marker))); }
            Ok(Some(marker))
        }
        Err(error) => {
            let code = error.raw_os_error();
            proof! { assert(code == io_errno(&error)); }
            if code == Some(super::acquire::ENOENT) {
                proof! { assert(project_marker(reply) == Ok(None)); }
                Ok(None)
            } else {
                proof! { assert(project_marker(reply) == Err(error)); }
                Err(error)
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(libc::ENOENT == super::acquire::ENOENT);
