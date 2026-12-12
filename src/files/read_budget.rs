//! Read one open file using a seek measurement and a capped stream read.

#[cfg(verus_keep_ghost)]
use {
    crate::trace::{Trace, consume, end, event, start, then},
    vstd::prelude::*,
};

verus! {
    pub(super) enum ReadState<E> {
        Open,
        AtEnd(u64),
        Rewound(u64),
        Observed(u64, Seq<u8>),
        Failed(ReadOperation,E),
    }

    pub(super) open spec fn read_cap(length: u64) -> int {
        if length == u64::MAX { u64::MAX as int } else { length as int + 1 }
    }

    pub(super) open spec fn settled<E>(state: ReadState<E>, before: usize, after: usize,
        result: Result<Seq<u8>,ReadError<E>>) -> bool {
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
pub enum ReadError<E = std::io::Error> {
    /// The indicated operation returned its original error.
    Io(ReadOperation, E),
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
fn io<T, E>(at: ReadOperation, reply: Result<T, E>) -> Result<T, ReadError<E>> {
    match reply {
        Ok(value) => Ok(value),
        Err(error) => Err(ReadError::Io(at, error)),
    }
}

proof_trait! {
    trait ReadSource {
        spec {
            spec fn state(&self) -> ReadState<Self::Error>;
            spec fn handle(&self) -> int;
            type Initial;
            spec fn initial(&self) -> Self::Initial;
            spec fn witnessed(&self) -> bool;
        }

        type Error;

        fn seek_end(&mut self) -> (result: Result<u64, Self::Error>) {
            requires old(self).witnessed(), old(self).state() is Open,
            ensures final(self).initial()==old(self).initial(), final(self).handle()==old(self).handle(),
                final(self).witnessed(), final(self).state() == match result {
                Ok(length) => ReadState::AtEnd(length),
                Err(error) => ReadState::Failed(ReadOperation::Measure,error),
            },
        }

        fn rewind(&mut self) -> (result: Result<(), Self::Error>) {
            requires old(self).witnessed(), old(self).state() is AtEnd,
            ensures final(self).initial()==old(self).initial(), final(self).handle()==old(self).handle(),
                final(self).witnessed(), final(self).state() == match result {
                Ok(()) => ReadState::Rewound(old(self).state()->AtEnd_0),
                Err(error) => ReadState::Failed(ReadOperation::Rewind(old(self).state()->AtEnd_0),error),
            },
        }

        fn read_capped(&mut self, limit: u64) -> (result: Result<Vec<u8>, Self::Error>) {
            requires
                old(self).witnessed(), old(self).state() is Rewound,
                limit as int == read_cap(old(self).state()->Rewound_0),
            ensures final(self).initial()==old(self).initial(), final(self).handle()==old(self).handle(),
                final(self).witnessed(), match result {
                Ok(bytes) => bytes@.len() <= limit
                    && final(self).state() == ReadState::Observed(old(self).state()->Rewound_0, bytes@),
                Err(error) => final(self).state() == ReadState::Failed(ReadOperation::Read(old(self).state()->Rewound_0),error),
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(reader).witnessed(), old(reader).state() is Open,
    ensures final(reader).initial()==old(reader).initial(), final(reader).handle()==old(reader).handle(),
        final(reader).witnessed(),
        settled(final(reader).state(),*old(remaining),*final(remaining),
            match result { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }),
))]
pub(super) fn read_bounded<R: ReadSource>(
    reader: &mut R,
    remaining: &mut usize,
) -> Result<Vec<u8>, ReadError<R::Error>> {
    let length = io(ReadOperation::Measure, reader.seek_end())?;
    if length > *remaining as u64 {
        return Err(ReadError::TooLarge {
            measured: length,
            remaining: *remaining,
        });
    }
    io(ReadOperation::Rewind(length), reader.rewind())?;
    let bytes = io(
        ReadOperation::Read(length),
        reader.read_capped(length.saturating_add(1)),
    )?;
    if bytes.len() as u64 != length {
        return Err(ReadError::LengthMismatch {
            measured: length,
            collected: bytes.len(),
        });
    }
    *remaining -= bytes.len();
    Ok(bytes)
}

verus! {
    pub(super) enum FileEvent<M,E> {
        Path(Seq<u8>, Result<bool,E>),
        Open(Seq<u8>, Result<int,E>),
        Stat(int, Result<(M,bool),E>),
        Closed(int, ReadState<E>),
    }
}

proof_trait! {
    trait RegularFiles {
        spec {
            // One origin ties all events to the same native descriptor history.
            type Origin;
            spec fn origin(&self) -> Self::Origin;
            spec fn recorded(&self) -> bool;
            spec fn events(&self) -> Seq<FileEvent<Self::Metadata,Self::Error>>;
        }
        type Error;
        type Metadata;
        type File: ReadSource<Error = Self::Error>;

        fn path_regular(&mut self, path: &[u8]) -> (r: Result<bool, Self::Error>) {
            requires old(self).events().len()==0,
            ensures final(self).origin()==old(self).origin(), final(self).recorded(),
                final(self).events() == old(self).events().push(FileEvent::Path(path@,r)),
        }
        fn open(&mut self, path: &[u8]) -> (r: Result<Self::File, Self::Error>) {
            requires old(self).recorded(), old(self).events().len()>0, old(self).events().last() == FileEvent::Path(path@,Ok(true)),
            ensures final(self).origin()==old(self).origin(), final(self).recorded(),
                final(self).events() == old(self).events().push(FileEvent::Open(path@, match r {
                Err(e) => Err(e), Ok(h) => Ok(h.handle()),
            })), r matches Ok(h) ==> h.state() is Open && h.witnessed(),
        }
        fn stat(&mut self, file: &Self::File) -> (r: Result<(Self::Metadata, bool), Self::Error>) {
            requires old(self).recorded(), old(self).events().len()>0, old(self).events().last() matches FileEvent::Open(_, Ok(handle)) && handle == file.handle(),
            ensures final(self).origin()==old(self).origin(), final(self).recorded(),
                final(self).events() == old(self).events().push(FileEvent::Stat(file.handle(), r)),
        }
        fn close(&mut self, file: Self::File) -> (r: ()) {
            requires file.witnessed(), old(self).recorded(), old(self).events().len()>0, old(self).events().last() matches FileEvent::Stat(h, _) && h == file.handle(),
            ensures final(self).origin()==old(self).origin(), final(self).recorded(),
                final(self).events() == old(self).events().push(FileEvent::Closed(file.handle(),file.state())),
        }
    }
}

verus! {
    type FileTrace<I,R> = Trace<FileEvent<<I as RegularFiles>::Metadata,<I as RegularFiles>::Error>,
        ReadError<<I as RegularFiles>::Error>,R>;

    // Continue on the same descriptor only after checking both the path and the opened file.
    pub(super) open spec fn opening<I: RegularFiles,R>(t: FileTrace<I,R>, path: Seq<u8>,
        ready: spec_fn(FileTrace<I,R>,int,I::Metadata)->bool) -> bool {
        event(t) matches FileEvent::Path(p,reply) && p == path && then(t, match reply {
            Err(e) => Err(ReadError::Io(ReadOperation::Lookup,e)), Ok(false) => Err(ReadError::PathNotRegular), Ok(true) => Ok(()),
        }, |t,_| event(t) matches FileEvent::Open(p,reply) && p == path && then(t,match reply {
            Err(e) => Err(ReadError::Io(ReadOperation::Open,e)), Ok(h) => Ok(h),
        },|t,h|
            event(t) matches FileEvent::Stat(target,meta) && target == h && consume(t, |t|
                match meta {
                    Ok((m,true)) => ready(t,h,m),
                    outcome => {
                        let cause = match outcome { Err(e) => ReadError::Io(ReadOperation::Metadata,e), _ => ReadError::OpenedNotRegular };
                        event(t) == FileEvent::Closed(h,ReadState::Open)
                            && consume(t, |t| end(t,Err(cause)))
                    },
                })))
    }

    pub(super) open spec fn opened<I: RegularFiles>(log: Seq<FileEvent<I::Metadata,I::Error>>, path: Seq<u8>,
        result: Result<(int,I::Metadata),ReadError<I::Error>>) -> bool {
        opening::<I,_>(start(log,result),path, |t,h,m| end(t,Ok((h,m))))
    }

    pub(super) open spec fn read_result<I: RegularFiles>(log: Seq<FileEvent<I::Metadata,I::Error>>,
        path: Seq<u8>, before: usize, after: usize, r: Result<Seq<u8>,ReadError<I::Error>>) -> bool {
        &&& r is Err ==> after == before
        &&& opening::<I,_>(start(log,r),path, |t,h,_|
            event(t) matches FileEvent::Closed(target,state) && target == h && consume(t, |t|
                end(t,r) && settled(state,before,after,r)))
    }
}

pub(super) type OpenResult<I> = Result<
    (<I as RegularFiles>::File, <I as RegularFiles>::Metadata),
    ReadError<<I as RegularFiles>::Error>,
>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).events().len() == 0,
    ensures final(files).origin()==old(files).origin(), final(files).recorded(),
        opened::<I>(final(files).events(),path@,match r { Ok((h,m)) => Ok((h.handle(),m)), Err(e) => Err(e) }),
        r matches Ok((h,_)) ==> h.state() is Open && h.witnessed(),
))]
pub(super) fn open<I: RegularFiles>(files: &mut I, path: &[u8]) -> OpenResult<I> {
    // Check before opening special devices, then check the descriptor to handle rebinding.
    if !io(ReadOperation::Lookup, files.path_regular(path))? {
        return Err(ReadError::PathNotRegular);
    }
    let file = io(ReadOperation::Open, files.open(path))?;
    let error = match files.stat(&file) {
        Ok((metadata, true)) => return Ok((file, metadata)),
        Ok((_, false)) => ReadError::OpenedNotRegular,
        Err(error) => ReadError::Io(ReadOperation::Metadata, error),
    };
    files.close(file);
    Err(error)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(files).events().len() == 0,
    ensures final(files).origin()==old(files).origin(), final(files).recorded(),
        read_result::<I>(final(files).events(),path@,*old(remaining),*final(remaining),
        match r { Ok(data) => Ok(data@), Err(e) => Err(e) }),
))]
pub(super) fn regular<I: RegularFiles>(
    files: &mut I,
    path: &[u8],
    remaining: &mut usize,
) -> Result<Vec<u8>, ReadError<I::Error>> {
    let (mut file, _) = open(files, path)?;
    let result = read_bounded(&mut file, remaining);
    files.close(file);
    result
}
