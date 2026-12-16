//! Establish the file and byte length available to a positioned artifact edit.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) enum Rejection<E> {
    Io(E),
    NotRegular,
    Append,
    ChangedLength,
}

proof_trait! {
    trait Inspection<H,E> {
        spec {
            type Frame;
            spec fn frame(&self) -> Self::Frame;
            spec fn events(&self) -> Seq<Observation<H,E>>;
        }
        fn metadata(&mut self, file: &H) -> (r: Result<(bool,u64),E>) {
            ensures final(self).frame() == old(self).frame(),
                final(self).events() == old(self).events().push(Observation::Metadata(*file,r)),
        }
        fn appends(&mut self, file: &H) -> (r: Result<bool,E>) {
            ensures final(self).frame() == old(self).frame(),
                final(self).events() == old(self).events().push(Observation::Appends(*file,r)),
        }
    }
}

verus! {
    pub(super) enum Observation<H,E> {
        Metadata(H,Result<(bool,u64),E>),
        Appends(H,Result<bool,E>),
        Editor(H,u64),
    }

    pub(super) open spec fn admitted<H,E>(
        log: Seq<Observation<H,E>>, file: H, expected: Option<u64>, result: Result<u64,Rejection<E>>,
    ) -> bool {
        &&& log.len() > 0
        &&& match log[0] {
            Observation::Metadata(handle, stat) if handle == file => match stat {
                Err(e) => log.len() == 1 && result == Err(Rejection::Io(e)),
                Ok((false,_)) => log.len() == 1 && result == Err(Rejection::NotRegular),
                Ok((true,size)) => log.len() == 2 && match log[1] {
                    Observation::Appends(handle, flags) if handle == file => match flags {
                        Err(e) => result == Err(Rejection::Io(e)),
                        Ok(true) => result == Err(Rejection::Append),
                        Ok(false) => if expected.is_none() || expected == Some(size) {
                            result == Ok(size)
                        } else {
                            result == Err(Rejection::ChangedLength)
                        },
                    },
                    _ => false,
                },
            },
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match observed {
        Err(error) => Err(Rejection::Io(error)),
        Ok(true) => Err(Rejection::Append),
        Ok(false) => Ok(()),
    },
))]
pub(super) fn require_positioned<E>(observed: Result<bool, E>) -> Result<(), Rejection<E>> {
    match observed {
        Err(error) => Err(Rejection::Io(error)),
        Ok(true) => Err(Rejection::Append),
        Ok(false) => Ok(()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(io).frame() == old(io).frame(), final(io).events().len() > old(io).events().len(),
        admitted(final(io).events().skip(old(io).events().len() as int), *file, expected, r),
))]
pub(super) fn admit<H, E, I: Inspection<H, E>>(
    io: &mut I,
    file: &H,
    expected: Option<u64>,
) -> Result<u64, Rejection<E>> {
    let (regular, size) = match io.metadata(file) {
        Ok(metadata) => metadata,
        Err(error) => return Err(Rejection::Io(error)),
    };
    if !regular {
        return Err(Rejection::NotRegular);
    }
    require_positioned(io.appends(file))?;
    if matches!(expected, Some(expected) if expected != size) {
        return Err(Rejection::ChangedLength);
    }
    Ok(size)
}

#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
proof_trait! {
    trait Editing<H,E,C,R>: Inspection<H,E> {
        spec { spec fn callback(editor: C, file: &H, size: u64, reply: R) -> bool; }
        fn invoke(&mut self, file: &H, size: u64, editor: C) -> (r: R) {
            ensures final(self).events() == old(self).events().push(Observation::Editor(*file,size)),
                Self::callback(editor,file,size,r),
        }
    }
}

#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures {
        let trace = final(io).events().skip(old(io).events().len() as int);
        &&& final(io).events().len() > old(io).events().len()
        &&& match r {
            Ok(reply) => trace.len() > 0 && admitted(trace.drop_last(), *file, Some(expected), Ok(expected))
                && trace.last() == Observation::Editor(*file,expected) && I::callback(editor,file,expected,reply),
            Err(error) => admitted(trace, *file, Some(expected), Err(error)),
        }
    },
))]
pub(super) fn edit_checked<H, E, R, I: Editing<H, E, C, R>, C>(
    io: &mut I,
    file: &H,
    expected: u64,
    editor: C,
) -> Result<R, Rejection<E>> {
    let size = admit(io, file, Some(expected))?;
    proof_decl! { let ghost before = io.events(); }
    let reply = io.invoke(file, size, editor);
    proof! {
        let trace = io.events().skip(old(io).events().len() as int);
        assert(trace.drop_last() =~= before.skip(old(io).events().len() as int));
    }
    Ok(reply)
}
