// Verus supplies these macros via vstd. Cargo and Kani compile the shared
// modules with the ghost items, statements and declarations erased.
#[cfg(not(verus_keep_ghost))]
macro_rules! verus {
    ($($tokens:tt)*) => {};
}
#[cfg(not(verus_keep_ghost))]
macro_rules! proof {
    ($($tokens:tt)*) => {};
}
#[cfg(not(verus_keep_ghost))]
macro_rules! proof_decl {
    ($($tokens:tt)*) => {};
}
#[cfg(all(not(verus_keep_ghost), feature = "wrapper"))]
macro_rules! proof_with {
    ($($tokens:tt)*) => {};
}

#[cfg(all(not(verus_keep_ghost), feature = "wrapper"))]
macro_rules! verus_exec_expr {
    (move || -> ($result:ident: $typ:ty) ensures $contract:expr, $body:block) => {
        move || $body
    };
    (move || -> ($result:ident: $typ:ty) requires ($($pre:tt)*), ensures ($($post:tt)*), $body:block) => {
        move || $body
    };
}

// Pass the observer and its context through a shared driver. Erasure
// leaves the callee and all runtime operands in the call.
macro_rules! with_actor {
    ($actor:ident, $($callee:ident)::+($($arg:expr),* $(,)?)) => {
        with_actor!(($actor), $($callee)::+($($arg),*))
    };
    (($($context:expr),+), $($callee:ident)::+($($arg:expr),* $(,)?)) => {
        $($callee)::+($(#[cfg(verus_keep_ghost)] $context,)+ $($arg),*)
    };
}

// Share the Rust effect declarations with the verifier. Only the contracts
// and their logical state are erased from the normal build.
macro_rules! proof_trait {
    (trait $($declaration:tt)*) => { proof_trait!(pub(super) trait $($declaration)*); };
    (
        $visibility:vis trait $name:ident $(<$($parameter:tt $(: $parameter_bound:path)?),+>)? $(: $parent:path)? {
            spec { $($spec:tt)* }
            $(type $assoc:ident $(<$life:lifetime>)? $(: $bound:path)?;)*
            $(const $constant:ident : $constant_type:ty;)*
            $(
                fn $method:ident $(<$generic:tt>)? ($($args:tt)*) -> ($result:ident: $ret:ty) {
                    $($contract:tt)*
                }
            )*
        }
    ) => {
        #[cfg(verus_keep_ghost)]
        ::vstd::prelude::verus! {
            $visibility trait $name $(<$($parameter $(: $parameter_bound)?),+>)? $(: $parent)? {
                $($spec)*
                $(type $assoc $(<$life>)? $(: $bound)?;)*
                $(const $constant: $constant_type;)*
                $(
                    fn $method $(<$generic>)? ($($args)*) -> ($result: $ret)
                        $($contract)*
                    ;
                )*
            }
        }

        #[cfg(not(verus_keep_ghost))]
        $visibility trait $name $(<$($parameter $(: $parameter_bound)?),+>)? $(: $parent)? {
            $(type $assoc $(<$life>)? $(: $bound)?;)*
            $(const $constant: $constant_type;)*
            $(fn $method $(<$generic>)? ($($args)*) -> $ret;)*
        }
    };
}

// Only the proof carries the descriptor and allocation histories in
// the type. The public borrow and each operation stay in shared Rust.
#[cfg(not(verus_keep_ghost))]
macro_rules! artifact {
    () => { Artifact<'_> };
    (file) => { FileArtifact<'_> };
    (borrow $handle:expr) => { $handle };
}
#[cfg(verus_keep_ghost)]
macro_rules! artifact {
    () => { Artifact<'_, K, A> };
    (file) => { FileArtifact<K, A> };
    (borrow $handle:expr) => { &mut $handle };
}

// The verification build supplies the observer and its descriptor table.
#[cfg(all(not(verus_keep_ghost), feature = "wrapper"))]
macro_rules! walker {
    () => { Walker<S, F> };
}
#[cfg(verus_keep_ghost)]
macro_rules! walker {
    () => { Walker<S, F, D, K> };
}
