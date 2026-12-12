//! One callback invocation consumes one reborrow of a mutable receiver.
//! Passing it by value lets the contract name both ends of that borrow.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires f.requires((a,)), ensures f.ensures((a,),r),
))]
pub(crate) fn one<A, R>(f: impl FnOnce(A) -> R, a: A) -> R {
    f(a)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires f.requires((a,b)), ensures f.ensures((a,b),r),
))]
pub(crate) fn two<A, B, R>(f: impl FnOnce(A, B) -> R, a: A, b: B) -> R {
    f(a, b)
}
