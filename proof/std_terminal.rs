//! The read-only Unix OpenOptions request used for the controlling terminal.

use crate::{installed_open::slot, std_wait::io_errno};
use std::{
    fs::{File, OpenOptions},
    io,
    os::unix::fs::OpenOptionsExt,
    path::Path,
};
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOpenOptions(OpenOptions);

// Some means default mode and no append, write, truncate or creation options.
#[verus::trusted]
pub uninterp spec fn options(o:&OpenOptions) -> Option<(bool,i32)>;
#[verus::trusted]
pub uninterp spec fn pathname<P>(path:P) -> Option<Seq<u8>>;
#[verus::trusted]
pub uninterp spec fn returned(path:Seq<u8>, read:bool, flags:i32, r:io::Result<File>) -> bool;

#[verus::trusted]
#[verifier::external_body]
pub proof fn string_path(path:&str)
    ensures pathname(path) == Some(path.spec_bytes()),
{}

#[verus::trusted]
pub assume_specification[OpenOptions::new]() -> (r:OpenOptions)
    ensures options(&r) == Some((false,0));

#[verus::trusted]
pub assume_specification<'a>[OpenOptions::read](o:&'a mut OpenOptions, read:bool) -> (r:&'a mut OpenOptions)
    ensures options(r) == (match options(old(o)) { Some((_,flags)) => Some((read,flags)), None => None }),
        *final(o) == *final(r);

#[verus::trusted]
pub assume_specification<'a>[<OpenOptions as OpenOptionsExt>::custom_flags](
    o:&'a mut OpenOptions, flags:i32,
) -> (r:&'a mut OpenOptions)
    ensures options(r) == (match options(old(o)) { Some((read,_)) => Some((read,flags)), None => None }),
        *final(o) == *final(r);

#[verus::trusted]
pub assume_specification<P:AsRef<Path>>[OpenOptions::open::<P>](o:&OpenOptions, path:P) -> (r:io::Result<File>)
    requires pathname(path) is Some, options(o) is Some,
    ensures returned(pathname(path)->Some_0, options(o)->Some_0.0,options(o)->Some_0.1,r),
        pathname(path)->Some_0 == b"/dev/tty"@ && options(o) == Some((true,256)) ==> match r {
            Ok(file) => slot(&file) >= 0,
            Err(error) => io_errno(&error) matches Some(code) && 0 < code <= 4095 && code != 4,
        };
}
