//! Native directory listing operations used by scratch preparation.

use std::ffi::{OsStr, OsString};
use std::fs::{self, DirEntry, File, Metadata, OpenOptions, ReadDir};
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use super::{acquire::Directory, prepare::MarkerFile};
use crate::staged::{OpenFile, slot_path};

#[cfg(verus_keep_ghost)]
use super::prepare::{DirectoryContext, Listing, Marker, Removal, component, confined, directory};
#[cfg(verus_keep_ghost)]
use crate::{
    file_identity::inode,
    installed_open::{description, slot},
    native_metadata::Stat,
    native_path_status::{Observation, Subject},
    native_unlink::Entries as Bindings,
    staged::names_slot,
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
        pub uninterp spec fn metadata_fields(info: &Metadata) -> Stat;

        pub closed spec fn descriptor_inode(file: &File) -> (u64,u64) {
            inode(description(file))
        }

        pub assume_specification[File::metadata](file: &File) -> (r: io::Result<Metadata>)
            ensures match r {
                Ok(info) => {
                    let s = metadata_fields(&info);
                    (s.dev,s.ino) == descriptor_inode(file)
                },
                Err(error) => io_errno(&error) is Some,
            };

        pub assume_specification[<Metadata as MetadataExt>::dev](info: &Metadata) -> (r: u64)
            ensures r == metadata_fields(info).dev;

        pub assume_specification[<Metadata as MetadataExt>::ino](info: &Metadata) -> (r: u64)
            ensures r == metadata_fields(info).ino;

        pub assume_specification[<Metadata as MetadataExt>::mode](info: &Metadata) -> (r: u32)
            ensures r == metadata_fields(info).mode;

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
            ensures r == crate::native_metadata::regular(&metadata_fields(info));

        pub assume_specification[<Metadata as MetadataExt>::uid](info: &Metadata) -> (r: u32)
            ensures r == metadata_fields(info).uid;

        pub assume_specification[<Metadata as MetadataExt>::nlink](info: &Metadata) -> (r: u64)
            ensures r == metadata_fields(info).links;

        pub assume_specification[Metadata::len](info: &Metadata) -> (r: u64)
            ensures r == metadata_fields(info).size;

        pub uninterp spec fn left(cursor: &ReadDir) -> nat;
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
    r matches Ok((stream,directory)) ==> origin(&stream)==path_bytes(&directory) &&
        names_slot(path_bytes(&directory),lease.slot()),
))]
pub(super) fn open<F: OpenFile>(lease: &F) -> io::Result<(ReadDir, PathBuf)> {
    let directory = PathBuf::from(OsString::from_vec(slot_path(lease.raw_slot())));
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
    pub(super) open spec fn addressed(path:&PathBuf, child:Child) -> bool {
        component(child.1) && path_bytes(path) == prefix(child.0) + child.1
    }
}

// Stable local bindings confine std's effect to the selected child.
// The two primitives have distinct preconditions at the call site.
#[rustfmt::skip] // rustfmt reindents the nested Verus attribute on every pass.
macro_rules! removal {
    ($call:ident, $recursive:literal) => {
        #[inline]
        #[cfg_attr(verus_keep_ghost, verifier::external_body)]
        #[cfg_attr(verus_keep_ghost, verus::trusted)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires addressed(&path, child@), child@.2 == $recursive,
            ensures confined(place@.coordinates,(place@.parent,child@.1),
                $recursive,old(frame)@,final(frame)@,r),
        ))]
        fn $call(
            #[cfg(verus_keep_ghost)] child: Ghost<Child>,
            #[cfg(verus_keep_ghost)] place: Ghost<DirectoryContext>,
            #[cfg(verus_keep_ghost)] frame: &mut Ghost<Bindings>,
            path: PathBuf,
        ) -> io::Result<()> {
            fs::$call(path)
        }
    };
}
removal!(remove_dir_all, true);
removal!(remove_file, false);

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ({
        let name = entry_name(&entry);
        let list = old(state)@;
        &&& entry_origin(&entry)==list.root && component(name)
        &&& list.marker==Some(Marker::Valid) && name!=list.context.marker_name
        &&& list.frame.contains_key((list.context.parent,name))
        &&& directory(list.context,list.frame,name)==directory_entry(&entry)
    }),
    ensures ({
        let name=entry_name(&entry);
        let list=old(state)@;
        exists|kind| #[trigger] type_observed(&entry,kind) && match kind {
            Err(error) => r == Err(error) && final(state)@ == list,
            Ok(_) => {
                &&& confined(list.context.coordinates,(list.context.parent,name),directory_entry(&entry),list.frame,final(state)@.frame,r)
                &&& final(state)@ == (Listing {frame:final(state)@.frame, removals:list.removals.push(Removal{name,result:r}), ..list})
            },
        }
    }),
))]
pub(super) fn clear(
    #[cfg(verus_keep_ghost)] state: &mut Ghost<Listing>,
    entry: DirEntry,
) -> io::Result<()> {
    let recursive = entry.file_type()?.is_dir();
    let path = entry.path();
    #[cfg(verus_keep_ghost)]
    let child = verus_exec_expr!(Ghost((state@.root,entry_name(&entry),directory_entry(&entry))));
    #[cfg(verus_keep_ghost)]
    let mut after = verus_exec_expr!(Ghost(state@.frame));
    #[cfg(verus_keep_ghost)]
    let place = verus_exec_expr!(Ghost(state@.context));
    let reply = if recursive {
        with_actor!((child, place, &mut after), remove_dir_all(path))
    } else {
        with_actor!((child, place, &mut after), remove_file(path))
    };
    proof! {
        let event = Removal { name:child@.1, result:reply };
        *state = Ghost(Listing { frame:after@, removals:state@.removals.push(event), ..state@ });
    }
    reply
}

// Creating the marker can change only that name, even if stat fails.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires spelling(directory)==root@, component(marker@), !old(frame)@.contains_key((parent@,marker@)),
    ensures final(frame)@.remove((parent@,marker@)) == old(frame)@.remove((parent@,marker@)),
        r is Ok ==> final(frame)@.contains_key((parent@,marker@)),
))]
pub(super) fn create(
    #[cfg(verus_keep_ghost)] root: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] parent: Ghost<nat>,
    #[cfg(verus_keep_ghost)] frame: &mut Ghost<Bindings>,
    directory: &Path,
    marker: &[u8],
) -> io::Result<Metadata> {
    let file = OpenOptions::new()
        .write(true)
        .mode(0o600)
        .create_new(true)
        .open(directory.join(OsStr::from_bytes(marker)))?;
    file.metadata()
}

verus! {
    pub(super) open spec fn project_marker(reply: io::Result<Metadata>) -> io::Result<Option<MarkerFile>> {
        match reply {
            Ok(info) => {
                Ok(Some(crate::native_metadata::marker_stat(metadata_fields(&info))))
            }
            Err(error) if io_errno(&error) == Some(super::acquire::ENOENT) => Ok(None),
            Err(error) => Err(error),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == crate::native_metadata::marker_stat(metadata_fields(&info)),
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
    ensures final(observed)@.subject == Subject::Descriptor(slot(lease)),
        match final(observed)@.report {
            Ok(s) => r == Ok(super::acquire::directory_fields(s.dev,s.ino,s.uid,s.mode)),
            Err(code) => r matches Err(error) && io_errno(&error) == Some(code),
        },
        r matches Ok(d) ==> d.identity == descriptor_inode(lease),
))]
pub(super) fn directory_status(
    lease: &File,
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<Observation>,
) -> io::Result<Directory> {
    let reply = lease.metadata();
    proof! {
        *observed = Ghost(Observation {
            subject: Subject::Descriptor(slot(lease)),
            report: match &reply {
                Ok(info) => Ok(metadata_fields(info)),
                Err(error) => Err(io_errno(error).unwrap()),
            },
        });
    }
    let info = reply?;
    Ok(super::acquire::directory(
        info.dev(),
        info.ino(),
        info.uid(),
        info.mode(),
    ))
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
const _: () = {
    assert!(libc::ENOENT == super::acquire::ENOENT);
};
