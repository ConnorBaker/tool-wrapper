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

// Share the Rust effect declarations with the verifier. Only the contracts
// and their logical state are erased from the normal build.
macro_rules! proof_trait {
    (trait $($declaration:tt)*) => { proof_trait!(pub(super) trait $($declaration)*); };
    (
        $visibility:vis trait $name:ident $(<$parameter:ident>)? $(: $parent:path)? {
            spec { $($spec:tt)* }
            $(type $assoc:ident $(<$life:lifetime>)? $(: $bound:path)?;)*
            $(
                fn $method:ident $(<$generic:tt>)? ($($args:tt)*) -> ($result:ident: $ret:ty) {
                    $($contract:tt)*
                }
            )*
        }
    ) => {
        #[cfg(verus_keep_ghost)]
        ::vstd::prelude::verus! {
            $visibility trait $name $(<$parameter>)? $(: $parent)? {
                $($spec)*
                $(type $assoc $(<$life>)? $(: $bound)?;)*
                $(
                    fn $method $(<$generic>)? ($($args)*) -> ($result: $ret)
                        $($contract)*
                    ;
                )*
            }
        }

        #[cfg(not(verus_keep_ghost))]
        $visibility trait $name $(<$parameter>)? $(: $parent)? {
            $(type $assoc $(<$life>)? $(: $bound)?;)*
            $(fn $method $(<$generic>)? ($($args)*) -> $ret;)*
        }
    };
}
