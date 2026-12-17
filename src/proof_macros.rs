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
macro_rules! verus_exec_expr {
    (move || -> ($result:ident: $typ:ty) ensures $contract:expr, $body:block) => { move || $body };
}

// Share the Rust effect declarations with the verifier. Only the contracts
// and their logical state are erased from the normal build.
macro_rules! proof_trait {
    (trait $($declaration:tt)*) => { proof_trait!(pub(super) trait $($declaration)*); };
    (
        $visibility:vis trait $name:ident $(<$($parameter:tt $(: $parameter_bound:path)?),+>)? $(: $parent:path)? {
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
            $visibility trait $name $(<$($parameter $(: $parameter_bound)?),+>)? $(: $parent)? {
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
        $visibility trait $name $(<$($parameter $(: $parameter_bound)?),+>)? $(: $parent)? {
            $(type $assoc $(<$life>)? $(: $bound)?;)*
            $(fn $method $(<$generic>)? ($($args)*) -> $ret;)*
        }
    };
}

// Each primitive contributes one event containing its arguments and its reply.
#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
macro_rules! observed_trait {
    (trait $trait:ident <$($parameter:ident),+> observes $event:ident $(scope $active:ident $($retired:ident $finish:ident ($owner:ident))?)? {
        $(fn $fn:ident($($arg:ident: $pass:ident $ty:ty),*) -> $reply:ty => $variant:ident;)*
    }) => {
        observed_trait!(@spec [$($active $($retired $finish ($owner))?)?] [$($active $($owner)?)?]
            trait $trait <$($parameter),+> observes $event {
            $(fn $fn($($arg: $pass $ty),*) -> $reply => $variant;)*
        });
    };
    (@spec [$($active:ident $($retired:ident $finish:ident ($owner:ident))?)?] $guard:tt
        trait $trait:ident <$($parameter:ident),+> observes $event:ident {
        $(fn $fn:ident($($arg:ident: $pass:ident $ty:ty),*) -> $reply:ty => $variant:ident;)*
    }) => {
        verus! {
            pub(super) enum $event <$($parameter),+> { $($variant($(observed_trait!(@trace $pass $ty),)* $reply)),* }
            impl <$($parameter),+> $event <$($parameter),+> {
                $(pub(super) open spec fn $fn(self) -> Option<($(observed_trait!(@trace $pass $ty),)* $reply,)> {
                    match self {
                        Self::$variant($($arg,)* reply) => Some(($($arg,)* reply,)),
                        _ => None,
                    }
                })*
            }
        }
        proof_trait! {
            trait $trait <$($parameter),+> {
                spec {
                    spec fn events(&self) -> Seq<$event <$($parameter),+>>;
                    $(type Scope;
                      spec fn scope(&self) -> Self::Scope;
                      spec fn $active(&self) -> bool;
                      $(spec fn $retired(&self) -> bool;
                      spec fn releasing(&self) -> bool;
                      spec fn releases(&self) -> Seq<$owner>;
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
                        final(self).releases() == old(self).releases().push(owner),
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

// Interpret the same sequence of requests against a native adapter or a
// trace. A fallible pure decision either supplies the next argument or
// terminates with the exact error; a returning trace must be exhausted.
// Arguments can be references already (@), borrowed here (&), or moved (=).
#[cfg(any(verus_keep_ghost, feature = "wrapper"))]
macro_rules! effect_flow {
    ($mode:ident $source:ident; request $value:pat =
        $method:ident ($($args:tt)*) => |$reply:ident| $decision:expr; $($rest:tt)*) => {
        effect_flow!($mode $source;
            take $reply = $method($($args)*); check $value = $decision; $($rest)*)
    };
    (trace $trace:ident; take $reply:pat = $method:ident($($pass:tt $arg:ident),*); $($rest:tt)*) => {{
        let expected = ($($arg,)*);
        crate::trace::pending($trace) && match crate::trace::event($trace).$method() {
            Some(($($arg,)* $reply,)) => {
                let $trace = crate::trace::tail($trace);
                vstd::prelude::equal(($($arg,)*), expected) &&
                    effect_flow!(trace $trace; $($rest)*)
            }
            _ => false,
        }
    }};
    ($mode:ident $io:ident; take $reply:pat = $method:ident($($pass:tt $arg:ident),*); $($rest:tt)*) => {{
        let $reply = $io.$method($(effect_flow!(@argument $pass $arg)),*);
        effect_flow!($mode $io; $($rest)*)
    }};
    (run $io:ident; check $value:pat = $decision:expr; $($rest:tt)*) => {{
        let $value = $decision?;
        effect_flow!(run $io; $($rest)*)
    }};
    (scoped $io:ident; check $value:pat = $decision:expr; $($rest:tt)*) => {{
        match $decision {
            Ok($value) => effect_flow!(scoped $io; $($rest)*),
            Err(error) => Err(error),
        }
    }};
    (scoped $io:ident; own $owner:ident =
        $method:ident ($($pass:tt $arg:ident),*) => |$reply:ident| $decision:expr; $($rest:tt)*) => {{
        let $reply = $io.$method($(effect_flow!(@argument $pass $arg)),*);
        match $decision {
            Ok($owner) => {
                let result = effect_flow!(scoped $io; $($rest)*);
                $io.retire($owner);
                result
            }
            Err(error) => Err(error),
        }
    }};
    (trace $trace:ident; own $owner:ident =
        $method:ident ($($args:tt)*) => |$reply:ident| $decision:expr; $($rest:tt)*) => {
        effect_flow!(trace $trace; request $owner = $method($($args)*) => |$reply| $decision; $($rest)*)
    };
    (trace $trace:ident; check $value:pat = $decision:expr; $($rest:tt)*) => {{
        match $decision {
            Ok($value) => effect_flow!(trace $trace; $($rest)*),
            Err(error) => crate::trace::end($trace, Err(error)),
        }
    }};
    ($mode:ident $source:ident; let $value:pat = $expr:expr; $($rest:tt)*) => {{
        let $value = $expr;
        effect_flow!($mode $source; $($rest)*)
    }};
    ($mode:ident $source:ident; choose $($choice:tt)*) =>
        { effect_flow!(@choose [$mode $source] $($choice)*) };
    (@choose $header:tt ($value:expr) {
        $($pattern:pat $(if $guard:expr)? => { $($branch:tt)* }),+ $(,)?
    }) => {
        match $value {
            $($pattern $(if $guard)? => effect_flow!(@branch $header $($branch)*)),+
        }
    };
    (@branch [$($header:tt)*] $($branch:tt)*) => { effect_flow!($($header)*; $($branch)*) };
    ($mode:ident $source:ident; continue $continuation:ident($($arg:tt)*)) =>
        { $continuation!($mode $source; $($arg)*) };
    (trace $trace:ident; done $result:expr) => { crate::trace::end($trace, $result) };
    ($mode:ident $io:ident; done $result:expr) => { $result };
    (@argument @ $arg:ident) => { $arg };
    (@argument & $arg:ident) => { &$arg };
    (@argument = $arg:ident) => { $arg };
}
