//! File identity and version evidence from a single Linux metadata observation.

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
use rustix::fs::{AtFlags, CWD, statat};
use rustix::fs::{FileType, Stat as RawStat};
use rustix::io as rx;
#[cfg(any(feature = "wrapper", verus_keep_ghost))]
use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
use std::{fs::File, io};
#[cfg(any(feature = "wrapper", verus_keep_ghost))]
use std::{fs::Metadata, os::unix::fs::MetadataExt};

#[cfg(verus_keep_ghost)]
use crate::{
    inheritance::DescriptorTable,
    installed_open::{State, abi, record, slot, stable_slots, well_formed},
    native_commit::{Call, Reply},
    native_direct_output::{entry_reply, stat_at, stat_fd, stat_reply},
    native_metadata::{Stat, entry_value, sampled},
    std_wait::{errno, io_errno},
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub(crate) type FileIdentity = (u64, u64);

verus! {
    // Open-description identities distinguish lifetimes even when Linux
    // reuses an fd. Reopening an inode can name the same file.
    #[verus::trusted]
    pub(crate) uninterp spec fn inode(description:int) -> FileIdentity;
}

verus! {
    #[verus::trusted]
    pub(crate) mod metadata {
        use super::*;
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExMetadata(Metadata);

        pub uninterp spec fn metadata_fields(info: &Metadata) -> Stat;

        pub open(crate) spec fn descriptor_inode(file: &File) -> (u64,u64) {
            inode(crate::installed_open::description(file))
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

        pub assume_specification[Metadata::is_file](info: &Metadata) -> (r: bool)
            ensures r == crate::native_metadata::regular(&metadata_fields(info));

        pub assume_specification[<Metadata as MetadataExt>::uid](info: &Metadata) -> (r: u32)
            ensures r == metadata_fields(info).uid;

        pub assume_specification[<Metadata as MetadataExt>::nlink](info: &Metadata) -> (r: u64)
            ensures r == metadata_fields(info).links;

        pub assume_specification[Metadata::len](info: &Metadata) -> (r: u64)
            ensures r == metadata_fields(info).size;

        pub open spec fn identity(m:&Metadata)->(u64,u64) {
            (metadata_fields(m).dev,metadata_fields(m).ino)
        }
    }
}

/// Compare the device and inode numbers reported by two metadata snapshots.
#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r==(metadata::identity(a)==metadata::identity(b)),))]
pub fn same_file(a: &Metadata, b: &Metadata) -> bool {
    same_identity(file_identity(a), file_identity(b))
}

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r==metadata::identity(info),))]
pub(crate) fn file_identity(info: &Metadata) -> FileIdentity {
    (info.dev(), info.ino())
}

verus! {
    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExRawStat(RawStat);

    #[verus::trusted]
    pub uninterp spec fn observed_stat(value:&RawStat) -> Stat;

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExAtFlags(AtFlags);

    #[verus::trusted]
    pub uninterp spec fn at_bits(flags:AtFlags) -> u32;

    #[verus::trusted]
    pub assume_specification[AtFlags::empty]() -> (r:AtFlags)
        ensures at_bits(r) == 0;

    #[verus::trusted]
    pub assume_specification[AtFlags::SYMLINK_NOFOLLOW] -> (r:AtFlags)
        ensures at_bits(r) == 256;

    pub(crate) open spec fn reported(reply:rx::Result<RawStat>) -> Result<Stat,i32> {
        match reply { Ok(raw) => Ok(observed_stat(&raw)), Err(e) => Err(errno(e)) }
    }
}

// The installed trace loan supplies the current descriptor table. Rustix
// issues one fstat on the borrowed File's slot and returns that entry's
// metadata or the exact errno. A descriptor status read leaves slots intact.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures slot(file) >= 0 && live@.contains_key(slot(file) as u32) ==>
        (r matches Ok(raw) ==> {
            let info = observed_stat(&raw);
            (info.dev,info.ino) == inode(live@[slot(file) as u32].description)
        }),
))]
#[inline]
fn status_file(
    file: &File,
    #[cfg(verus_keep_ghost)] live: Ghost<DescriptorTable>,
) -> rx::Result<RawStat> {
    rustix::fs::fstat(file)
}

/// Length and identity recorded by a single Linux file status observation.
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[derive(Clone, Copy, Debug)]
pub struct Version {
    #[cfg(any(feature = "wrapper", verus_keep_ghost))]
    pub(crate) identity: FileIdentity,
    pub(crate) size: u64,
    #[cfg(any(feature = "wrapper", verus_keep_ghost))]
    pub(crate) modified: (i64, i64),
    #[cfg(any(feature = "wrapper", verus_keep_ghost))]
    pub(crate) changed: (i64, i64),
}

verus! {
    impl Version {
        pub open(crate) spec fn sampled_identity(&self) -> (u64, u64) { self.identity }
        pub open(crate) spec fn sampled_length(&self) -> u64 { self.size }
    }
}

impl Version {
    /// The observed file's device and inode numbers.
    #[cfg(any(feature = "wrapper", verus_keep_ghost))]
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.sampled_identity(),))]
    pub const fn identity(&self) -> (u64, u64) {
        self.identity
    }

    /// The length in bytes reported by that observation.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.sampled_length(),))]
    pub const fn len(&self) -> u64 {
        self.size
    }

    /// Whether that observation reported zero bytes.
    #[cfg(any(feature = "wrapper", verus_keep_ghost))]
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (self.sampled_length() == 0),))]
    pub const fn is_empty(&self) -> bool {
        self.size == 0
    }
}

#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) version: Version,
    pub(crate) regular: bool,
    #[cfg(any(feature = "wrapper", verus_keep_ghost))]
    pub(crate) links: u64,
}

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
impl Entry {
    #[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == self.regular,))]
    pub(crate) fn is_regular(self) -> bool {
        self.regular
    }
}

// Native fixtures exercise the public Rustix fields, including their order.
#[allow(clippy::unnecessary_cast)]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == entry_value(observed_stat(&info)),))]
#[inline]
fn entry_from_raw(info: RawStat) -> Entry {
    Entry {
        version: Version {
            #[cfg(any(feature = "wrapper", verus_keep_ghost))]
            identity: (info.st_dev as u64, info.st_ino as u64),
            size: info.st_size as u64,
            #[cfg(any(feature = "wrapper", verus_keep_ghost))]
            modified: (info.st_mtime as i64, info.st_mtime_nsec as i64),
            #[cfg(any(feature = "wrapper", verus_keep_ghost))]
            changed: (info.st_ctime as i64, info.st_ctime_nsec as i64),
        },
        regular: FileType::from_raw_mode(info.st_mode) == FileType::RegularFile,
        #[cfg(any(feature = "wrapper", verus_keep_ghost))]
        links: info.st_nlink as u64,
    }
}

#[cfg(all(feature = "wrapper", not(verus_keep_ghost)))]
const _: () = {
    assert!(AtFlags::SYMLINK_NOFOLLOW.bits() == 256);
};

verus! {
    #[verus::trusted]
    pub(crate) open spec fn directory_slot(directory: Option<&File>) -> i32 {
        match directory { Some(file) => slot(file), None => -100i32 }
    }

    #[verus::trusted]
    pub(crate) open spec fn path_flags(follow:bool) -> u32 { if follow { 0 } else { 256 } }
}

// Rustix validates the byte spelling before calling statat. The two bases
// select the process working directory or the actual borrowed directory.
// Pathname status describes the entry selected at the time of statat.
#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires request@ == (directory_slot(directory),path@,at_bits(flags)),
    ensures path@.contains(0u8) ==> (r matches Err(e) && errno(e) == 22),
))]
#[inline]
fn status_path(
    directory: Option<&File>,
    path: &[u8],
    flags: AtFlags,
    #[cfg(verus_keep_ghost)] request: Ghost<(i32, Seq<u8>, u32)>,
) -> rx::Result<RawStat> {
    let path = OsStr::from_bytes(path);
    match directory {
        Some(file) => statat(file, path, flags),
        None => statat(CWD, path, flags),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum StatusSource<'a> {
    Descriptor(&'a File),
    #[cfg(any(feature = "wrapper", verus_keep_ghost))]
    Path(Option<&'a File>, &'a [u8], bool),
}

verus! {
    impl<'a> StatusSource<'a> {
        pub(crate) open spec fn request(self) -> Option<Call> {
            match self {
                Self::Descriptor(file) => Some(stat_fd(abi(),slot(file))),
                Self::Path(dir,path,follow) => if path@.contains(0u8) { None } else {
                    Some(stat_at(abi(),directory_slot(dir),path@,path_flags(follow)))
                },
            }
        }

        pub(crate) open spec fn recorded(self, slots:DescriptorTable, before:Seq<(Call,Reply)>,
            after:Seq<(Call,Reply)>, result:Result<Entry,i32>) -> bool {
            match self.request() {
                None => after == before && result == Err(22),
                Some(call) => after == before.push((call,after.last().1))
                    && entry_reply(result,after.last().1) && sampled(slots,after.last()),
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures r matches Err(e) ==> io_errno(&e) is Some,
        stable_slots(old(state)@,final(state)@),
        source.request() is None ==> final(state)@ == old(state)@,
        source.recorded(old(state)@.1.last(),old(state)@.0,final(state)@.0,
            crate::installed_open::convert(r)),
))]
#[inline]
pub(crate) fn status(
    source: StatusSource<'_>,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<Entry> {
    let reply = match source {
        StatusSource::Descriptor(file) => status_file(
            file,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(state@.1.last())),
        ),
        #[cfg(any(feature = "wrapper", verus_keep_ghost))]
        StatusSource::Path(directory, path, follow) => {
            let flags = if follow {
                AtFlags::empty()
            } else {
                AtFlags::SYMLINK_NOFOLLOW
            };
            status_path(
                directory,
                path,
                flags,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost((directory_slot(directory), path@, path_flags(follow)))),
            )
        }
    };
    proof! {
        if let Some(call) = source.request() {
            let slots = state@.1.last();
            record(state.borrow_mut(),call,0,stat_reply(reported(reply)),slots);
        }
    }
    match reply {
        Ok(info) => Ok(entry_from_raw(info)),
        Err(e) => Err(io::Error::from(e)),
    }
}

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == same_identity(left,right), result == (left == right),
))]
pub(crate) fn same_identity(left: FileIdentity, right: FileIdentity) -> bool {
    left.0 == right.0 && left.1 == right.1
}
