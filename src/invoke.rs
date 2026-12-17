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

// Moving the tuple carries the argument loans into the callback contract.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires f.requires(args), ensures f.ensures(args,r),
))]
pub(crate) fn two<A, B, R>(f: impl FnOnce(A, B) -> R, args: (A, B)) -> R {
    f(args.0, args.1)
}
