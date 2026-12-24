//! Read one open file using a seek measurement and a capped stream read.

use crate::{
    file_identity::{StatusSource, Version, status},
    installed_open::{OPEN_INPUT, open_file, retire_file},
    regular_file::read_bounded,
};
use std::{ffi::OsStr, fs::File, io, os::unix::ffi::OsStrExt, path::Path};

#[cfg(verus_keep_ghost)]
use {
    crate::native_commit::Observations,
    crate::native_direct_output::PathIo,
    crate::regular_file::Stream,
    crate::response_open::{self, RegularInput},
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
    // A refusal stops at the first rejecting probe. Only an admitted
    // descriptor may supply a measured stream or spend the byte budget.
    pub(super) open spec fn read_result<N:PathIo>(input:&RegularInput<N>,path:Seq<u8>,
        before:usize,after:usize,result:Result<Seq<u8>,ReadError>) -> bool {
        &&& result is Err ==> before==after
        &&& input.restored() && input.stream_bound()
        &&& (result matches Err(e) && input.refused(path,e)) || {
            &&& input.closed(path) && input.error@ is None
            &&& input.sample() matches Some(info) && info.regular
            &&& input.retired() matches Some(stream) && settled(stream.state(),before,after,result)
        }
    }
}

pub(super) type OpenResult = Result<(File, Version), ReadError>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).unused(),
    ensures final(files).origin()==old(files).origin(), match r {
        Ok((file,info)) => final(files).handed_over(path@,file,info),
        Err(e) => final(files).refused(path@,e),
    },
))]
pub(super) fn open<#[cfg(verus_keep_ghost)] N: PathIo>(
    #[cfg(verus_keep_ghost)] files: &mut RegularInput<N>,
    path: &[u8],
) -> OpenResult {
    // Check before opening special devices, then check the descriptor to handle rebinding.
    #[cfg(verus_keep_ghost)]
    let storage = &mut files.storage;
    let entry = status(
        StatusSource::Path(None, path, true),
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        if let Err(e)=&entry { files.error=Ghost(Some(*e)); }
        let log=storage.history();
        let from=old(files).actor().history().len() as int;
        if !path@.contains(0u8) {
            assert(log.skip(from) =~= seq![log.last()]);
        }
    }
    if !observe_io(ReadOperation::Lookup, entry)?.regular {
        return Err(ReadError::PathNotRegular);
    }
    let word = OsStr::from_bytes(path);
    proof! { crate::std_os_str::borrowed_argument(word); }
    proof_decl! { let ghost allowed = *storage; }
    let opened = open_file(
        Path::new(word),
        OPEN_INPUT,
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        assert(crate::native_commit::opening(&allowed,storage,response_open::input_call(path@),storage.history().last().1));
        if let Err(e)=&opened { files.error=Ghost(Some(*e)); }
    }
    let file = observe_io(ReadOperation::Open, opened)?;
    proof_decl! { let ghost acquired = *storage; }
    let entry = status(
        StatusSource::Descriptor(&file),
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        if let Err(e)=&entry { files.error=Ghost(Some(*e)); }
        let log = storage.history();
        let n = log.len();
        let i = old(files).actor().history().len() as int;
        assert(log[i]==allowed.history().last());
        assert(log.take(i+1) =~= allowed.history());
        assert(log.drop_last() =~= acquired.history());
        assert(log[n-2]==acquired.history().last());
        let extra=if crate::native_task::HOST is Arm {0o400000u32} else {0o100000u32};
        assert(((0o2004400u32 | extra) & 0o2000000u32) != 0) by (bit_vector);
        assert(response_open::input_call(path@)->Open_3 & 0o2000000u32 != 0);
        assert(crate::native_commit::unchanged_slots(&acquired,storage));
        assert(crate::native_commit::retains(&files.origin(),storage));
        assert(files.inspected(path@,file));
    }
    let error = match observe_io(ReadOperation::Metadata, entry) {
        Ok(info) if info.regular => return Ok((file, info.version)),
        Ok(_) => ReadError::OpenedNotRegular,
        Err(error) => error,
    };
    proof_decl! { let ghost live = *files; }
    #[cfg(verus_keep_ghost)]
    let storage = &mut files.storage;
    retire_file(
        file,
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        let stream = Stream::unread(file);
        files.stream = Ghost(Some(stream));
        files.finish_close(&live,path@,stream);
    }
    Err(error)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).unused(),
    ensures final(files).origin()==old(files).origin(),
        read_result(final(files),path@,*old(remaining),*final(remaining),
        match r { Ok(data) => Ok(data@), Err(e) => Err(e) }),
))]
pub(super) fn regular<#[cfg(verus_keep_ghost)] N: PathIo>(
    #[cfg(verus_keep_ghost)] files: &mut RegularInput<N>,
    path: &[u8],
    remaining: &mut usize,
) -> Result<Vec<u8>, ReadError> {
    let (mut file, _) = with_actor!(files, open(path))?;
    proof_decl! { let ghost initial = file; let ghost live = *files; }
    #[cfg(verus_keep_ghost)]
    let mut collection = verus_exec_expr!(Ghost(None));
    let result = read_bounded(
        &mut file,
        remaining,
        #[cfg(verus_keep_ghost)]
        &mut collection,
    );
    #[cfg(verus_keep_ghost)]
    let storage = &mut files.storage;
    retire_file(
        file,
        #[cfg(verus_keep_ghost)]
        storage.file_trace(),
    );
    proof! {
        let stream = Stream { initial, owner:file, stream:collection@ };
        files.stream = Ghost(Some(stream));
        files.finish_close(&live,path@,stream);
    }
    result
}

/// Read a regular tool input whose seekable length agrees with its bytes at EOF.
/// Charge the budget only after a complete, unambiguous read.
///
/// # Errors
/// Returns errors from opening, seeking, or reading. An input larger than the
/// remaining budget or with a length inconsistent with its contents is rejected.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures response_open::read(old(files),final(files),path,*old(remaining),*final(remaining),r),
))]
pub fn read_regular<#[cfg(verus_keep_ghost)] N: PathIo>(
    #[cfg(verus_keep_ghost)] files: &mut RegularInput<N>,
    path: &OsStr,
    remaining: &mut usize,
) -> Result<Vec<u8>, ReadError> {
    #[cfg(verus_keep_ghost)]
    files.begin();
    let bytes = path.as_bytes();
    let result = with_actor!(files, regular(bytes, remaining));
    proof! {
        files.finish(bytes@,*old(remaining),*remaining,match &result { Ok(data)=>Ok(data@),Err(e)=>Err(*e) });
    }
    result
}
