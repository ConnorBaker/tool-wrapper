//! Read one open file using a seek measurement and a capped stream read.

use crate::{
    file_identity::{StatusSource, Version, status},
    installed_open::{OPEN_INPUT, open_file, retire_file},
    regular_file::read_bounded,
};
use std::{ffi::OsStr, fs::File, io, os::unix::ffi::OsStrExt, path::Path};

#[cfg(verus_keep_ghost)]
use {
    crate::file_identity::Entry,
    crate::native_direct_output::PathIo,
    crate::regular_file::Stream,
    crate::response_open::{self, RegularInput},
    crate::trace::{Trace, consume, end, event, start, then},
    vstd::prelude::*,
};

verus! {
    pub(super) enum ReadState {
        Open,
        AtEnd(u64),
        Rewound(u64),
        Observed(u64, Seq<u8>),
        Failed(ReadOperation,io::Error),
    }

    pub(super) open spec fn read_cap(length: u64) -> int {
        if length == u64::MAX { u64::MAX as int } else { length as int + 1 }
    }

    pub(super) open spec fn settled(state: ReadState, before: usize, after: usize,
        result: Result<Seq<u8>,ReadError>) -> bool {
        &&& result is Err ==> before == after
        &&& match state {
            ReadState::Failed(at,e) => result == Err(ReadError::Io(at,e)) && match at {
                ReadOperation::Measure => true,
                ReadOperation::Rewind(size) | ReadOperation::Read(size) => size <= before,
                _ => false,
            },
            ReadState::AtEnd(measured) => measured > before &&
                result == Err(ReadError::TooLarge { measured, remaining:before }),
            ReadState::Observed(size,bytes) if bytes.len()==size =>
                result == Ok(bytes) && before == after as int + size,
            ReadState::Observed(size,bytes) => result matches Err(ReadError::LengthMismatch { measured,collected })
                && size<=before && measured==size && collected==bytes.len() && collected<=read_cap(size),
            _ => false,
        }
    }
}

/// The operation that returned an I/O error on a regular input.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(verus_keep_ghost), derive(Eq, PartialEq))]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub enum ReadOperation {
    /// Inspect the path before opening it.
    Lookup,
    /// Open the input without blocking on a special file.
    Open,
    /// Check the opened file.
    Metadata,
    /// Seek to the end to measure the file.
    Measure,
    /// Return to offset zero after measuring this length in bytes.
    Rewind(u64),
    /// Collect a bounded stream for this measured length in bytes.
    Read(u64),
}

/// Why opening or reading a regular input failed.
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
pub enum ReadError {
    /// The indicated operation returned its original error.
    Io(ReadOperation, io::Error),
    /// The path did not name a regular file at the initial lookup.
    PathNotRegular,
    /// The opened descriptor failed the regular-file check.
    OpenedNotRegular,
    /// The measured length exceeded the unspent budget.
    TooLarge {
        /// Length reported by the seek.
        measured: u64,
        /// Remaining byte allowance.
        remaining: usize,
    },
    /// The observed byte count differed from the measured length.
    LengthMismatch {
        /// Length reported by the seek.
        measured: u64,
        /// Bytes collected before the cap or EOF.
        collected: usize,
    },
}

include!("read_error.rs");

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match reply { Ok(value) => Ok(value), Err(e) => Err(ReadError::Io(at,e)) },
))]
pub(super) fn observe_io<T>(at: ReadOperation, reply: io::Result<T>) -> Result<T, ReadError> {
    match reply {
        Ok(value) => Ok(value),
        Err(error) => Err(ReadError::Io(at, error)),
    }
}

verus! {
    // Retain each actual reply. The descriptor, file version, read state and
    // public error are views of these observations.
    pub(super) enum FileEvent {
        Path(Seq<u8>, io::Result<Entry>),
        Open(Seq<u8>, io::Result<File>),
        Stat(File, io::Result<Entry>),
        Closed(Stream),
    }

    type FileTrace<R> = Trace<FileEvent,ReadError,R>;

    // An initial regular lookup authorizes open. Only the opened owner's
    // metadata determines the version and whether that owner may be used.
    pub(super) open spec fn opening<R>(t:FileTrace<R>,path:Seq<u8>,
        ready:spec_fn(FileTrace<R>,File,Version)->bool) -> bool {
        event(t) matches FileEvent::Path(p,reply) && p==path && then(t,match reply {
            Err(e) => Err(ReadError::Io(ReadOperation::Lookup,e)),
            Ok(entry) => if entry.regular { Ok(()) } else { Err(ReadError::PathNotRegular) },
        },|t,_| event(t) matches FileEvent::Open(p,reply) && p==path && then(t,match reply {
            Err(e) => Err(ReadError::Io(ReadOperation::Open,e)),
            Ok(file) => Ok(file),
        },|t,file| event(t) matches FileEvent::Stat(target,meta) && target==file && consume(t,|t|
            match meta {
                Ok(info) if info.regular => ready(t,file,info.version),
                outcome => {
                    let cause = match outcome {
                        Err(e) => ReadError::Io(ReadOperation::Metadata,e),
                        _ => ReadError::OpenedNotRegular,
                    };
                    event(t)==FileEvent::Closed(Stream::unread(file)) && consume(t,|t| end(t,Err(cause)))
                },
            })))
    }

    pub(super) open spec fn opened(log:Seq<FileEvent>,path:Seq<u8>,result:OpenResult) -> bool {
        opening(start(log,result),path,|t,file,version| end(t,Ok((file,version))))
    }

    pub(super) open spec fn read_result(log:Seq<FileEvent>,path:Seq<u8>,
        before:usize,after:usize,r:Result<Seq<u8>,ReadError>) -> bool {
        &&& r is Err ==> after==before
        &&& opening(start(log,r),path,|t,file,_|
            event(t) matches FileEvent::Closed(stream) && stream.initial==file && consume(t,|t|
                end(t,r) && settled(stream.state(),before,after,r)))
    }
}

pub(super) type OpenResult = Result<(File, Version), ReadError>;

// Borrow the walker's descriptor history for exactly one installed operation.
// Keep its original operands and reply in the receipt.
macro_rules! observe {
    ($files:ident, $operation:ident($($arg:expr),+) => $record:ident($($data:tt)*)) => {{
        proof_decl! { let ghost before = *$files; }
        #[cfg(verus_keep_ghost)]
        let trace = $files.storage.file_trace();
        proof_decl! { let ghost first = trace@; }
        let reply = $operation(
            $($arg,)+
            #[cfg(verus_keep_ghost)]
            trace,
        );
        proof_decl! { let ghost last = trace@; }
        proof_decl! {
            let ghost observed = response_open::$record(
                &before.storage,&$files.storage,first,last,reply,$($data)*
            );
        }
        #[cfg(verus_keep_ghost)]
        $files.append(verus_exec_expr!(Ghost(before)),verus_exec_expr!(Ghost(observed)));
        reply
    }};
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).events().len() == 0,
    ensures final(files).origin()==old(files).origin(), final(files).recorded(),
        opened(final(files).events(),path@,r),
        r matches Ok((h,_)) ==> response_open::bound(&final(files).actor(),&h),
))]
pub(super) fn open<#[cfg(verus_keep_ghost)] N: PathIo>(
    #[cfg(verus_keep_ghost)] files: &mut RegularInput<N>,
    path: &[u8],
) -> OpenResult {
    // Check before opening special devices, then check the descriptor to handle rebinding.
    let entry = observe!(files, status(StatusSource::Path(None, path, true)) => looked_up(path));
    if !observe_io(ReadOperation::Lookup, entry)?.regular {
        return Err(ReadError::PathNotRegular);
    }
    let word = OsStr::from_bytes(path);
    proof! { crate::std_os_str::borrowed_argument(word); }
    let opened = observe!(files, open_file(Path::new(word), OPEN_INPUT) => acquired(path@));
    let file = observe_io(ReadOperation::Open, opened)?;
    let entry = observe!(files, status(StatusSource::Descriptor(&file)) => inspected(&file));
    let error = match observe_io(ReadOperation::Metadata, entry) {
        Ok(info) if info.regular => return Ok((file, info.version)),
        Ok(_) => ReadError::OpenedNotRegular,
        Err(error) => error,
    };
    observe!(files, retire_file(file) => closed(Stream::unread(file)));
    Err(error)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).events().len() == 0,
    ensures final(files).origin()==old(files).origin(), final(files).recorded(),
        read_result(final(files).events(),path@,*old(remaining),*final(remaining),
        match r { Ok(data) => Ok(data@), Err(e) => Err(e) }),
))]
pub(super) fn regular<#[cfg(verus_keep_ghost)] N: PathIo>(
    #[cfg(verus_keep_ghost)] files: &mut RegularInput<N>,
    path: &[u8],
    remaining: &mut usize,
) -> Result<Vec<u8>, ReadError> {
    let (mut file, _) = with_actor!(files, open(path))?;
    proof_decl! { let ghost initial = file; }
    #[cfg(verus_keep_ghost)]
    let mut collection = verus_exec_expr!(Ghost(None));
    let result = read_bounded(
        &mut file,
        remaining,
        #[cfg(verus_keep_ghost)]
        &mut collection,
    );
    observe!(files, retire_file(file) => closed(Stream { initial, owner:file, stream:collection@ }));
    result
}
