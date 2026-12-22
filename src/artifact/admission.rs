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
            type Key;
            spec fn key(file:&H) -> Self::Key;
            spec fn preserved(before:&Self,after:&Self) -> bool;
            proof fn preserve(before:&Self,middle:&Self,after:&Self)
                requires Self::preserved(before,middle), Self::preserved(middle,after),
                ensures Self::preserved(before,after);
            spec fn events(&self) -> Seq<Observation<Self::Key,E>>;
        }
        fn metadata(&mut self, file: &H) -> (r: Result<(bool,u64),E>) {
            ensures Self::preserved(old(self),final(self)),
                final(self).events() == old(self).events().push(Observation::Metadata(Self::key(file),r)),
        }
        fn appends(&mut self, file: &H) -> (r: Result<bool,E>) {
            ensures Self::preserved(old(self),final(self)),
                final(self).events() == old(self).events().push(Observation::Appends(Self::key(file),r)),
        }
    }
}

verus! {
    pub(super) enum Observation<H,E> {
        Metadata(H,Result<(bool,u64),E>),
        Appends(H,Result<bool,E>),
        Unrelated,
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
    ensures I::preserved(old(io),final(io)), final(io).events().len() > old(io).events().len(),
        admitted(final(io).events().skip(old(io).events().len() as int), I::key(file), expected, r),
))]
pub(super) fn admit<H, E, I: Inspection<H, E>>(
    io: &mut I,
    file: &H,
    expected: Option<u64>,
) -> Result<u64, Rejection<E>> {
    proof_decl! { let ghost start = *io; }
    let (regular, size) = match io.metadata(file) {
        Ok(metadata) => metadata,
        Err(error) => return Err(Rejection::Io(error)),
    };
    if !regular {
        return Err(Rejection::NotRegular);
    }
    proof_decl! { let ghost middle = *io; }
    let append = io.appends(file);
    proof! { I::preserve(&start,&middle,io); }
    require_positioned(append)?;
    if matches!(expected, Some(expected) if expected != size) {
        return Err(Rejection::ChangedLength);
    }
    Ok(size)
}

#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
proof_trait! {
    trait Editing<H,C,R> {
        spec {
            spec fn ready(&self, file: &H, size: u64, checked: Self::Witness) -> bool;
            #[verifier::prophetic]
            spec fn completed(&self, after: &Self, file: &H, editor: C, invocation: Option<(u64,R)>) -> bool;
        }
        type Witness;
        fn invoke(&mut self, file: &H, size: u64, editor: C, checked: Self::Witness) -> (r: R) {
            requires old(self).ready(file,size,checked),
            ensures old(self).completed(final(self),file,editor,Some((size,r))),
        }
        fn discard(&mut self, file: &H, editor: C) -> (r: ()) {
            ensures old(self).completed(final(self),file,editor,None),
        }
    }
}

#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires observation matches Ok(size) ==> old(io).ready(file,size,checked),
    ensures match (observation,r) {
        (Ok(size),Ok(reply)) => old(io).completed(final(io),file,editor,Some((size,reply))),
        (Err(error),Err(reply)) => reply == error && old(io).completed(final(io),file,editor,None),
        _ => false,
    },
))]
pub(super) fn complete_edit<H, E, C, R, I: Editing<H, C, R>>(
    io: &mut I,
    file: &H,
    observation: Result<u64, Rejection<E>>,
    editor: C,
    checked: I::Witness,
) -> Result<R, Rejection<E>> {
    match observation {
        Ok(size) => Ok(io.invoke(file, size, editor, checked)),
        Err(error) => {
            io.discard(file, editor);
            Err(error)
        }
    }
}
