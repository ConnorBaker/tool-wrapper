//! Initial output observations and named edit failures.

#[cfg(not(verus_keep_ghost))]
use super::direct;
#[cfg(verus_keep_ghost)]
use crate::direct;
use crate::file_identity::{Entry, Version};
use direct::DirectEditCause;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) struct Tracked<P> {
    pub(crate) path: P,
    pub(crate) before: Option<Version>,
}

/// The pathname of a failed direct edit and the observations made for that path.
#[derive(Debug)]
pub struct Error<P, E> {
    /// The output path used for this invocation.
    pub path: P,
    /// The original cause and any cleanup result.
    pub cause: DirectEditCause<E>,
}

verus! {
    pub(crate) open spec fn public_result<P,E,O>(p:P,raw:Result<O,DirectEditCause<E>>,out:Result<O,Error<P,E>>)->bool {
        match (raw,out) {
            (Ok(value),Ok(observed)) => value == observed,
            (Err(c),Err(e)) => e.path == p && e.cause == c,
            _ => false,
        }
    }

    pub(crate) open spec fn inner<P,E,O>(out:Result<O,Error<P,E>>)->Result<O,DirectEditCause<E>> {
        match out { Ok(value) => Ok(value), Err(e) => Err(e.cause) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<P> Tracked<P> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match (r, direct::initial(sample)) {
            (Ok(output), Ok(before)) => output.path == path && output.before == before,
            (Err(error), Err(cause)) => error.path == path && error.cause == cause,
            _ => false,
        },
    ))]
    pub(crate) fn capture<E>(
        path: P,
        sample: Result<Option<Entry>, E>,
    ) -> Result<Self, Error<P, E>> {
        match direct::observe(sample) {
            Ok(before) => Ok(Self { path, before }),
            Err(cause) => Err(Error { path, cause }),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(io).active(),
        ensures final(io).active(), final(io).scope()==old(io).scope(),
            final(io).events().take(old(io).events().len() as int)==old(io).events(),
            public_result(self.path, inner(r), r) &&
                direct::finished(final(io).events().skip(old(io).events().len() as int),
                    self.path, self.before, update, inner(r)),
    ))]
    pub(crate) fn edit<H, C, E, I: direct::Output<P, H, C, E>>(
        self,
        io: &mut I,
        update: C,
    ) -> Result<(), Error<P, E>> {
        match direct::edit(io, &self.path, self.before, update) {
            Ok(()) => Ok(()),
            Err(cause) => Err(Error {
                path: self.path,
                cause,
            }),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<P, E> Error<P, E> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match self.cause {
            DirectEditCause::BeforeEdit(e) | DirectEditCause::CloseFailed(e)
            | DirectEditCause::EditFailed { error: e, .. } => r matches Some(error) && *error == e,
            _ => r is None,
        },
    ))]
    pub(crate) fn primary(&self) -> Option<&E> {
        use DirectEditCause::*;
        match &self.cause {
            BeforeEdit(error) | EditFailed { error, .. } | CloseFailed(error) => Some(error),
            _ => None,
        }
    }
}
