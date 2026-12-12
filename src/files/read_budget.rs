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
        Failed(E),
    }

    pub(super) open spec fn read_cap(length: u64) -> int {
        if length == u64::MAX { u64::MAX as int } else { length as int + 1 }
    }

    pub(super) open spec fn settled<E,F>(state: ReadState<E>, before: usize, after: usize,
        result: Result<Seq<u8>,F>, io: spec_fn(E)->F, too_large: F, mismatch: F) -> bool {
        &&& result is Err ==> before == after
        &&& match state {
            ReadState::Failed(e) => result == Err(io(e)),
            ReadState::AtEnd(size) => size > before && result == Err(too_large),
            ReadState::Observed(size,bytes) if bytes.len() == size =>
                result == Ok(bytes) && before == after as int + size,
            ReadState::Observed(_,_) => result == Err(mismatch),
            _ => false,
        }
    }
}

pub(super) enum ReadError<E> {
    Io(E),
    TooLarge,
    LengthMismatch,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match reply { Ok(value) => Ok(value), Err(e) => Err(ReadError::Io(e)) },
))]
fn io<T, E>(reply: Result<T, E>) -> Result<T, ReadError<E>> {
    match reply {
        Ok(value) => Ok(value),
        Err(error) => Err(ReadError::Io(error)),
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
                Err(error) => ReadState::Failed(error),
            },
        }

        fn rewind(&mut self) -> (result: Result<(), Self::Error>) {
            requires old(self).witnessed(), old(self).state() is AtEnd,
            ensures final(self).initial()==old(self).initial(), final(self).handle()==old(self).handle(),
                final(self).witnessed(), final(self).state() == match result {
                Ok(()) => ReadState::Rewound(old(self).state()->AtEnd_0),
                Err(error) => ReadState::Failed(error),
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
                Err(error) => final(self).state() == ReadState::Failed(error),
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(reader).witnessed(), old(reader).state() is Open,
    ensures final(reader).initial()==old(reader).initial(), final(reader).handle()==old(reader).handle(),
        final(reader).witnessed(),
        settled(final(reader).state(),*old(remaining),*final(remaining),
            match result { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) },
            |e| ReadError::Io(e), ReadError::TooLarge, ReadError::LengthMismatch),
))]
pub(super) fn read_bounded<R: ReadSource>(
    reader: &mut R,
    remaining: &mut usize,
) -> Result<Vec<u8>, ReadError<R::Error>> {
    let length = io(reader.seek_end())?;
    if length > *remaining as u64 {
        return Err(ReadError::TooLarge);
    }
    io(reader.rewind())?;
    let bytes = io(reader.read_capped(length.saturating_add(1)))?;
    if bytes.len() as u64 != length {
        return Err(ReadError::LengthMismatch);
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
            spec fn not_regular_error(path: Seq<u8>) -> Self::Error;
            spec fn too_large_error() -> Self::Error;
            spec fn mismatch_error() -> Self::Error;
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
        fn not_regular(path: &[u8]) -> (e: Self::Error) { ensures e == Self::not_regular_error(path@), }
        fn too_large() -> (e: Self::Error) { ensures e == Self::too_large_error(), }
        fn mismatch() -> (e: Self::Error) { ensures e == Self::mismatch_error(), }
    }
}

verus! {
    type FileTrace<I,R> = Trace<FileEvent<<I as RegularFiles>::Metadata,<I as RegularFiles>::Error>,
        <I as RegularFiles>::Error,R>;

    // Continue on the same descriptor only after checking both the path and the opened file.
    pub(super) open spec fn opening<I: RegularFiles,R>(t: FileTrace<I,R>, path: Seq<u8>,
        ready: spec_fn(FileTrace<I,R>,int,I::Metadata)->bool) -> bool {
        let rejected = I::not_regular_error(path);
        event(t) matches FileEvent::Path(p,reply) && p == path && then(t, match reply {
            Err(e) => Err(e), Ok(false) => Err(rejected), Ok(true) => Ok(()),
        }, |t,_| event(t) matches FileEvent::Open(p,reply) && p == path && then(t,reply,|t,h|
            event(t) matches FileEvent::Stat(target,meta) && target == h && consume(t, |t|
                match meta {
                    Ok((m,true)) => ready(t,h,m),
                    outcome => {
                        let cause = match outcome { Err(e) => e, _ => rejected };
                        event(t) == FileEvent::Closed(h,ReadState::Open)
                            && consume(t, |t| end(t,Err(cause)))
                    },
                })))
    }

    pub(super) open spec fn opened<I: RegularFiles>(log: Seq<FileEvent<I::Metadata,I::Error>>, path: Seq<u8>,
        result: Result<(int,I::Metadata),I::Error>) -> bool {
        opening::<I,_>(start(log,result),path, |t,h,m| end(t,Ok((h,m))))
    }

    pub(super) open spec fn read_result<I: RegularFiles>(log: Seq<FileEvent<I::Metadata,I::Error>>,
        path: Seq<u8>, before: usize, after: usize, r: Result<Seq<u8>,I::Error>) -> bool {
        &&& r is Err ==> after == before
        &&& opening::<I,_>(start(log,r),path, |t,h,_|
            event(t) matches FileEvent::Closed(target,state) && target == h && consume(t, |t|
                end(t,r) && settled(state,before,after,r, |e| e, I::too_large_error(), I::mismatch_error())))
    }
}

pub(super) type OpenResult<I> =
    Result<(<I as RegularFiles>::File, <I as RegularFiles>::Metadata), <I as RegularFiles>::Error>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).events().len() == 0,
    ensures final(io).origin()==old(io).origin(), final(io).recorded(),
        opened::<I>(final(io).events(),path@,match r { Ok((h,m)) => Ok((h.handle(),m)), Err(e) => Err(e) }),
        r matches Ok((h,_)) ==> h.state() is Open && h.witnessed(),
))]
pub(super) fn open<I: RegularFiles>(io: &mut I, path: &[u8]) -> OpenResult<I> {
    // Check before opening special devices, then check the descriptor to handle rebinding.
    if !io.path_regular(path)? {
        return Err(I::not_regular(path));
    }
    let file = io.open(path)?;
    let error = match io.stat(&file) {
        Ok((metadata, true)) => return Ok((file, metadata)),
        Ok((_, false)) => I::not_regular(path),
        Err(error) => error,
    };
    io.close(file);
    Err(error)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).events().len() == 0,
    ensures final(io).origin()==old(io).origin(), final(io).recorded(),
        read_result::<I>(final(io).events(),path@,*old(remaining),*final(remaining),
        match r { Ok(data) => Ok(data@), Err(e) => Err(e) }),
))]
pub(super) fn regular<I: RegularFiles>(
    io: &mut I,
    path: &[u8],
    remaining: &mut usize,
) -> Result<Vec<u8>, I::Error> {
    let (mut file, _) = open(io, path)?;
    let result = read_bounded(&mut file, remaining);
    io.close(file);
    match result {
        Ok(data) => Ok(data),
        Err(ReadError::Io(error)) => Err(error),
        Err(ReadError::TooLarge) => Err(I::too_large()),
        Err(ReadError::LengthMismatch) => Err(I::mismatch()),
    }
}
