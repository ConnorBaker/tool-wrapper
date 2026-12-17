//! Returning cleanup of the temporary staging owner.

use std::io;
use tempfile::TempDir;

#[cfg(verus_keep_ghost)]
use {crate::std_path::spelling, crate::std_wait::io_errno, std::path::Path, vstd::prelude::*};

verus! {
    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExTempDir(TempDir);

    #[verus::trusted]
    pub uninterp spec fn owner_path(directory: &TempDir) -> Seq<u8>;

    // Builder's default and the only state admitted by publication.
    #[verus::trusted]
    pub uninterp spec fn cleanup_enabled(directory: &TempDir) -> bool;

    #[verus::trusted]
    pub assume_specification[TempDir::path](directory:&TempDir) -> (r:&Path)
        ensures spelling(r) == owner_path(directory);

    #[verus::trusted]
    pub struct Removal {
        pub path: Seq<u8>,
        pub raw: Result<(),i32>,
        pub returned: io::Result<()>,
    }

    // Tempfile's private PathError retains the source and coordinates.
    #[verus::trusted]
    pub uninterp spec fn wraps(error:&io::Error,path:Seq<u8>,errno:i32) -> bool;

    #[verus::trusted]
    pub tracked struct Retired { ghost removal: Removal }

    impl Retired {
        #[verus::trusted(spec)]
        pub closed spec fn observation(self) -> Removal { self.removal }
    }
}

// Pinned TempDir::close attempts remove_dir_all and suppresses its own Drop
// on return, including after an I/O error.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !owner_path(&directory).contains(0u8),
    ensures final(receipt)@ matches Some(retired) && ({
        let removal = retired.observation();
        &&& removal.path == owner_path(&directory) && removal.returned == r
        &&& match r {
            Ok(()) => removal.raw == Ok(()),
            Err(error) => removal.raw matches Err(errno) && 1<=errno<=4095
                && io_errno(&error) == None && wraps(&error,removal.path,errno),
        }
    }),
))]
pub(crate) fn close_stage(
    directory: TempDir,
    #[cfg(verus_keep_ghost)] receipt: &mut Tracked<Option<Retired>>,
) -> io::Result<()> {
    directory.close()
}
