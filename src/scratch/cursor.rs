//! Native directory listing operations used by scratch preparation.

use std::ffi::{OsStr, OsString};
use std::fs::{self, DirEntry, File, Metadata, OpenOptions, ReadDir};
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

use crate::staged::{OpenFile, slot_path};

#[cfg(verus_keep_ghost)]
use super::prepare::{Listing, Removal, component, confined, directory, recognized};
#[cfg(verus_keep_ghost)]
use crate::{
    file_identity::metadata::{descriptor_inode, identity, metadata_fields},
    installed_open::slot,
    native_commit::current_slots,
    native_metadata::Stat,
    native_named_entry::received,
    native_path_status::{self as status, Kernel, Observation, Subject},
    scratch_lease::live,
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

        pub uninterp spec fn nofollow(path: Seq<u8>, reply: io::Result<Metadata>) -> bool;
        pub assume_specification[Path::symlink_metadata](path: &Path) -> (r: io::Result<Metadata>)
            ensures nofollow(spelling(path), r),
                !spelling(path).contains(0u8) && r is Err ==> io_errno(&r->Err_0) is Some;

        pub uninterp spec fn borrowed_path<P>(path: P) -> Option<Seq<u8>>;

        #[verifier::external_body]
        pub proof fn path_from_string(name: &OsStr)
            ensures borrowed_path(name) == Some(os_bytes(name)),
        {}

        pub assume_specification<P: AsRef<Path>>[Path::join::<P>](base: &Path, name: P) -> (r: PathBuf)
            requires borrowed_path(name) matches Some(bytes) && bytes.len() > 0 && bytes[0] != b'/',
            ensures path_bytes(&r) == prefix(spelling(base)) + borrowed_path(name).unwrap();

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

// Stable local bindings confine std's effect to the selected child.
// The two primitives have distinct preconditions at the call site.
#[rustfmt::skip] // rustfmt reindents the nested Verus attribute on every pass.
macro_rules! removal {
    ($call:ident, $recursive:literal) => {
        #[inline]
        #[cfg_attr(verus_keep_ghost, verifier::external_body)]
        #[cfg_attr(verus_keep_ghost, verus::trusted)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires component(entry_name(&child@)),directory_entry(&child@)==$recursive,
                path_bytes(&path)==prefix(old(state)@.root)+entry_name(&child@),
            ensures final(state)@==(Listing { frame:final(state)@.frame,..old(state)@ }),
                confined(old(state)@.context.coordinates,(old(state)@.context.parent,entry_name(&child@)),
                    $recursive,old(state)@.frame,final(state)@.frame,r),
        ))]
        fn $call(
            #[cfg(verus_keep_ghost)] child: Ghost<DirEntry>,
            #[cfg(verus_keep_ghost)] state: &mut Ghost<Listing>,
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
        &&& recognized(list.marker,list.context.owner) && name!=list.context.marker_name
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
    let child = verus_exec_expr!(Ghost(entry));
    let reply = if recursive {
        with_actor!((child, state), remove_dir_all(path))
    } else {
        with_actor!((child, state), remove_file(path))
    };
    proof! {
        let event = Removal { name:entry_name(&entry), result:reply };
        *state = Ghost(Listing { removals:state@.removals.push(event), ..state@ });
    }
    reply
}

// Creating the marker can change only that name, even if stat fails.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires spelling(path)==prefix(old(state)@.root)+old(state)@.context.marker_name,
        !old(state)@.frame.contains_key((old(state)@.context.parent,old(state)@.context.marker_name)),
    ensures final(state)@==(Listing {frame:final(state)@.frame,..old(state)@}),
        ({
            let key=(old(state)@.context.parent,old(state)@.context.marker_name);
            &&& final(state)@.frame.remove(key)==old(state)@.frame.remove(key)
            &&& r is Ok ==> final(state)@.frame.contains_key(key)
        }),
))]
pub(super) fn create(
    #[cfg(verus_keep_ghost)] state: &mut Ghost<Listing>,
    path: &Path,
) -> io::Result<Metadata> {
    let file = OpenOptions::new()
        .write(true)
        .mode(0o600)
        .create_new(true)
        .open(path)?;
    file.metadata()
}

verus! {
    pub(super) open spec fn lookup_result(reply: io::Result<Metadata>) -> io::Result<Option<Metadata>> {
        match reply {
            Ok(info) => Ok(Some(info)),
            Err(error) if io_errno(&error) == Some(super::acquire::ENOENT) => Ok(None),
            Err(error) => Err(error),
        }
    }
}

verus! {
    pub(super) open spec fn reported(r:io::Result<Metadata>)->Result<Stat,i32> {
        match r { Ok(m)=>Ok(metadata_fields(&m)), Err(e)=>Err(io_errno(&e).unwrap()) }
    }
    pub(super) open spec fn status_for<K:Kernel>(before:&K,after:&K,lease:File,r:io::Result<Metadata>)->bool {
        &&& live(current_slots(before),lease) && status::preserved(before,after)
        &&& r matches Ok(m) ==> identity(&m)==descriptor_inode(&lease)
        &&& r matches Err(e) ==> io_errno(&e) is Some
        &&& after.status_history()==before.status_history().push(Observation{
            subject:Subject::Descriptor(slot(&lease)),report:reported(r),
        })
    }
    pub(super) open spec fn binding_observed<K:Kernel>(before:&K,after:&K,path:Seq<u8>,
        r:io::Result<Option<Metadata>>)->bool {
        exists|raw:io::Result<Metadata>| #[trigger] nofollow(path,raw)
            && received(before,after,path,reported(raw))
            && (raw matches Err(e) ==> io_errno(&e) is Some)
            && r==lookup_result(raw)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires live(current_slots(old(io)),*lease),
    ensures status_for(old(io),final(io),*lease,r),
))]
pub(super) fn directory_status<#[cfg(verus_keep_ghost)] K: Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    lease: &File,
) -> io::Result<Metadata> {
    let reply = lease.metadata();
    #[cfg(verus_keep_ghost)]
    io.record_status(verus_exec_expr!(Ghost(Observation {
        subject: Subject::Descriptor(slot(lease)),
        report: reported(reply)
    })));
    reply
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !path@.contains(0u8),
    ensures binding_observed(old(io),final(io),path@,r), status::preserved(old(io),final(io)),
        r matches Ok(Some(m)) ==> received(old(io),final(io),path@,Ok(metadata_fields(&m))),
))]
pub(super) fn binding<#[cfg(verus_keep_ghost)] K: Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    path: &[u8],
) -> io::Result<Option<Metadata>> {
    let word = OsStr::from_bytes(path);
    proof! { crate::std_os_str::borrowed_argument(word); }
    let sample = Path::new(word).symlink_metadata();
    #[cfg(verus_keep_ghost)]
    io.record_status(verus_exec_expr!(Ghost(Observation {
        subject:Subject::NoFollowPath(path@), report:reported(sample)
    })));
    proof! {assert(received(old(io),io,path@,reported(sample))); }
    lookup(sample)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires component(marker@),
    ensures path_bytes(&r)==prefix(spelling(directory))+marker@,
))]
pub(super) fn marker_path(directory: &Path, marker: &[u8]) -> PathBuf {
    let name = OsStr::from_bytes(marker);
    proof! { path_from_string(name); }
    directory.join(name)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r==lookup_result(reply),))]
pub(super) fn lookup(reply: io::Result<Metadata>) -> io::Result<Option<Metadata>> {
    match reply {
        Ok(info) => Ok(Some(info)),
        Err(e) if e.raw_os_error() == Some(super::acquire::ENOENT) => Ok(None),
        Err(e) => Err(e),
    }
}

#[cfg(not(verus_keep_ghost))]
const _: () = {
    assert!(libc::ENOENT == super::acquire::ENOENT);
};
