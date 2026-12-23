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

// Each primitive contributes one event containing its arguments and its reply.
#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
macro_rules! observed_trait {
    (trait $trait:ident <$($parameter:ident),+> observes $event:ident $(scope $(#[$activity:meta])? $active:ident $($retired:ident $finish:ident ($owner:ident))?)? {
        $(fn $fn:ident($($arg:ident: $pass:ident $ty:ty),*) -> $reply:ty => $variant:ident;)*
    }) => {
        observed_trait!(@spec [$($(#[$activity])? $active $($retired $finish ($owner))?)?] [$($active $($owner)?)?]
            trait $trait <$($parameter),+> observes $event {
            $(fn $fn($($arg: $pass $ty),*) -> $reply => $variant;)*
        });
    };
    (@spec [$($(#[$activity:meta])? $active:ident $($retired:ident $finish:ident ($owner:ident))?)?] $guard:tt
        trait $trait:ident <$($parameter:ident),+> observes $event:ident {
        $(fn $fn:ident($($arg:ident: $pass:ident $ty:ty),*) -> $reply:ty => $variant:ident;)*
    }) => {
        verus! {
            pub(super) enum $event <$($parameter),+> { $($variant($(observed_trait!(@trace $pass $ty),)* $reply)),* }
        }
        proof_trait! {
            trait $trait <$($parameter),+> {
                spec {
                    spec fn events(&self) -> Seq<$event <$($parameter),+>>;
                    $(type Scope;
                      spec fn scope(&self) -> Self::Scope;
                      $(#[$activity])? spec fn $active(&self) -> bool;
                      $(#[verifier::prophetic] spec fn $retired(&self) -> bool;
                      #[verifier::prophetic] spec fn releasing(&self) -> bool;
                      type OwnerKey;
                      spec fn owner_key(owner: &$owner) -> Self::OwnerKey;
                      spec fn releases(&self) -> Seq<Self::OwnerKey>;
                      fn $finish(&mut self)
                        requires old(self).$active() || old(self).releasing(),
                        ensures final(self).$retired(), final(self).events() == old(self).events(), final(self).scope() == old(self).scope(),
                            final(self).releases() == old(self).releases(),
                      ;)? )?
                }
                $( $(fn retire(&mut self, owner: $owner) -> (r: ()) {
                    requires old(self).$active() || old(self).releasing(),
                    ensures final(self).releasing(), final(self).events() == old(self).events(),
                        final(self).scope() == old(self).scope(),
                        final(self).releases() == old(self).releases().push(Self::owner_key(&owner)),
                })? )?
                $(fn $fn(&mut self $(, $arg: observed_trait!(@type $pass $ty))*) -> (r: $reply) {
                    requires observed_trait!(@active [old(self)] $guard),
                    ensures final(self).events() ==
                        old(self).events().push($event::$variant($(observed_trait!(@value $pass $arg),)* r)),
                        observed_trait!(@active [final(self)] $guard),
                        observed_trait!(@scope [old(self)] [final(self)] $guard),
                        observed_trait!(@unreleased [final(self)] $guard),
                })*
            }
        }
    };
    (@active [$($io:tt)*] []) => { true };
    (@active [$($io:tt)*] [$active:ident $($owner:ident)?]) => { ::vstd::prelude::verus_proof_expr!(($($io)*).$active()) };
    (@scope [$($before:tt)*] [$($after:tt)*] []) => { true };
    (@scope [$($before:tt)*] [$($after:tt)*] [$active:ident $($owner:ident)?]) => {
        ::vstd::prelude::verus_proof_expr!(($($after)*).scope() == ($($before)*).scope())
    };
    (@unreleased [$($io:tt)*] [$active:ident $owner:ident]) => {
        ::vstd::prelude::verus_proof_expr!(($($io)*).releases().len() == 0)
    };
    (@unreleased [$($io:tt)*] $guard:tt) => { true };
    (@trace bytes $ty:ty) => { ::vstd::seq::Seq<u8> };
    (@trace $pass:ident $ty:ty) => { $ty };
    (@type bytes $ty:ty) => { &$ty };
    (@type borrowed $ty:ty) => { &$ty };
    (@type owned $ty:ty) => { $ty };
    (@value bytes $arg:ident) => { $arg.view() };
    (@value borrowed $arg:ident) => { *$arg };
    (@value owned $arg:ident) => { $arg };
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
