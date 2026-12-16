//! Assemble Unix command names and pass byte arguments to the vendor in order.

#[cfg(verus_keep_ghost)]
use super::entry::Executable;
use super::{caller::CallerState, entry};
use crate::unix_path::directory_prefix;
#[cfg(verus_keep_ghost)]
use crate::unix_path::prefix;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

pub(super) struct Names<'a> {
    pub name: &'a [u8],
    pub argv0: Vec<u8>,
    pub installed: Vec<u8>,
    pub vendor: Vec<u8>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[allow(
    clippy::byte_char_slices,
    reason = "Verus uses the individual elements of this array."
)]
pub(super) const WRAPPED: [u8; 8] = [b'-', b'w', b'r', b'a', b'p', b'p', b'e', b'd'];

verus! {
    pub(super) open spec fn installed(dir: Seq<u8>, name: Seq<u8>) -> Seq<u8> {
        if name.len() > 0 && name[0] == b'/' { name } else { prefix(dir) + name }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures match replacement {
        None => *final(args) == *old(args) && *final(owners) == *old(owners),
        Some((words, files)) => *final(args) == words && final(owners)@ == old(owners)@ + files@,
    },
))]
pub(crate) fn prepared<F>(
    args: &mut Vec<Vec<u8>>,
    owners: &mut Vec<F>,
    replacement: Option<(Vec<Vec<u8>>, Vec<F>)>,
) {
    if let Some((words, mut files)) = replacement {
        *args = words;
        owners.append(&mut files);
    }
}

verus! {
    pub(super) enum Setting<F> {
        Arg0(Seq<u8>),
        Restore(CallerState),
        Inherit(F),
        Arg(Seq<u8>),
    }
}

// The first supplied word is argv[0], including when it is empty.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires original.obeys_prophetic_iter_laws(),
    ensures match r.0 {
        None => original.remaining().len() == 0 && r.1.len() == 0,
        Some(first) => original.remaining() == seq![first] + r.1@,
    },
))]
pub(super) fn capture(
    mut original: impl Iterator<Item = Vec<u8>>,
) -> (Option<Vec<u8>>, Vec<Vec<u8>>) {
    (original.next(), original.collect())
}

pub(super) struct LauncherArgs<P = Vec<u8>> {
    pub options: Vec<Vec<u8>>,
    pub path: P,
    pub arguments: Vec<Vec<u8>>,
}

#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum Mode<N> {
    Standalone(Option<N>),
    Launcher,
}

impl<N> Mode<N> {
    verus! {
        pub(super) open spec fn explicit(&self) -> Option<N> {
            match self { Self::Standalone(name) => *name, Self::Launcher => None }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.explicit(),))]
    pub(super) fn name(self) -> Option<N> {
        match self {
            Self::Standalone(name) => name,
            Self::Launcher => None,
        }
    }
}

pub(super) enum LaunchError<E> {
    Executable(E),
    LauncherOperand,
}

proof_trait! {
    trait LaunchSource {
        spec {
            spec fn spelling(path: Self::Path) -> Seq<u8>;
            spec fn lookup_receipt(&self, after: &Self, observation: Result<Self::Path, Self::Error>) -> bool;
        }
        type Path: UnixName;
        type Error;

        fn executable(&mut self) -> (r: Result<Self::Path, Self::Error>) {
            ensures old(self).lookup_receipt(final(self), r),
        }

        fn path(word: Vec<u8>) -> (path: Self::Path) {
            ensures Self::spelling(path) == word@,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match mode {
        Mode::Standalone(_) => match r {
            Ok(launch) => old(io).lookup_receipt(final(io), Ok(launch.path))
                && launch.options.len() == 0 && launch.arguments == args,
            Err(LaunchError::Executable(error)) => old(io).lookup_receipt(final(io), Err(error)),
            _ => false,
        },
        Mode::Launcher => *final(io) == *old(io) && match r {
            Ok(launch) => {
                let path = S::spelling(launch.path);
                &&& exists|word:Vec<u8>| #[trigger] word@ == path
                    && args@ == launch.options@ + seq![word] + launch.arguments@
                &&& path.len() > 0 && path[0] == b'/' && S::Path::named(path)
                &&& forall|i:int| 0 <= i < launch.options.len()
                    ==> launcher_option(#[trigger] launch.options@[i]@)
            },
            Err(LaunchError::LauncherOperand) => forall|i:int| #[trigger] first_operand(args@,i)
                ==> args@[i].len() == 0 || args@[i]@[0] != b'/' || !S::Path::named(args@[i]@),
            _ => false,
        },
    },
))]
pub(super) fn launch<N, S: LaunchSource>(
    mode: Mode<N>,
    args: Vec<Vec<u8>>,
    io: &mut S,
) -> Result<LauncherArgs<S::Path>, LaunchError<S::Error>> {
    match mode {
        Mode::Standalone(_) => match io.executable() {
            Ok(path) => Ok(LauncherArgs {
                path,
                options: Vec::new(),
                arguments: args,
            }),
            Err(error) => Err(LaunchError::Executable(error)),
        },
        Mode::Launcher => {
            let Some(parts) = launcher::<S::Path>(args) else {
                return Err(LaunchError::LauncherOperand);
            };
            let path = S::path(parts.path);
            Ok(LauncherArgs {
                path,
                options: parts.options,
                arguments: parts.arguments,
            })
        }
    }
}

verus! {
    pub(super) open spec fn launcher_option(word: Seq<u8>) -> bool {
        word.len() >= 2 && word[0] == b'-' && word[1] == b'-'
    }

    pub(super) open spec fn first_operand(input: Seq<Vec<u8>>, i: int) -> bool {
        0 <= i < input.len() && !launcher_option(input[i]@)
            && forall|j:int| 0 <= j < i ==> launcher_option(#[trigger] input[j]@)
    }
}

proof_trait! {
    trait UnixName {
        spec { spec fn named(path: Seq<u8>) -> bool; }
        fn has_name(path: &[u8]) -> (r: bool) {
            ensures r == Self::named(path@),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Some(parts) => {
            &&& input@ == parts.options@ + seq![parts.path] + parts.arguments@
            &&& parts.path.len() > 0 && parts.path@[0] == b'/' && P::named(parts.path@)
            &&& forall|i:int| 0 <= i < parts.options.len() ==> launcher_option(#[trigger] parts.options@[i]@)
        },
        None => forall|i:int| #[trigger] first_operand(input@,i) ==>
            input@[i].len() == 0 || input@[i]@[0] != b'/' || !P::named(input@[i]@),
    },
))]
pub(super) fn launcher<P: UnixName>(input: Vec<Vec<u8>>) -> Option<LauncherArgs> {
    let mut options = input;
    let i = options.iter().position({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == !launcher_option(word@),))]
        |word: &Vec<u8>| word.len() < 2 || word[0] != b'-' || word[1] != b'-'
    })?;
    let arguments = options.split_off(i + 1);
    let path = options.pop()?;
    proof! {
        assert(input@ =~= options@ + seq![path] + arguments@);
        assert forall|j:int| 0 <= j < options.len() implies launcher_option(#[trigger] options@[j]@) by {
            assert(options@[j] == input@[j]);
        }
        assert forall|j:int| #[trigger] first_operand(input@,j) implies j == i by {
            if i < j { assert(launcher_option(input@[i as int]@)); }
        }
    }
    if path.first() == Some(&b'/') && P::has_name(&path) {
        Some(LauncherArgs {
            options,
            path,
            arguments,
        })
    } else {
        None
    }
}

proof_trait! {
    trait Image: entry::Executable {
        spec {
            spec fn materialized(&self) -> bool;
            spec fn settings(&self) -> Seq<Setting<Self::Inputs>>;
        }
        type Inputs;
        fn create(program: &[u8]) -> (r: Self) {
            ensures r.materialized(), r.program() == program@, r.settings().len() == 0,
        }
        fn arg0(&mut self, word: &[u8]) -> (r: ()) {
            requires old(self).materialized(),
            ensures final(self).materialized(), final(self).program() == old(self).program(),
                final(self).settings() == old(self).settings().push(Setting::Arg0(word@)),
        }
        fn restore(&mut self, state: CallerState) -> (r: ()) {
            requires old(self).materialized(),
            ensures final(self).materialized(), final(self).program() == old(self).program(),
                final(self).settings() == old(self).settings().push(Setting::Restore(state)),
        }
        fn inherit(&mut self, inputs: &Self::Inputs) -> (r: ()) {
            requires old(self).materialized(),
            ensures final(self).materialized(), final(self).program() == old(self).program(),
                final(self).settings() == old(self).settings().push(Setting::Inherit(*inputs)),
        }
        fn argument(&mut self, word: &[u8]) -> (r: ()) {
            requires old(self).materialized(),
            ensures final(self).materialized(), final(self).program() == old(self).program(),
                final(self).settings() == old(self).settings().push(Setting::Arg(word@)),
        }
    }
}

verus! {
    pub(super) open spec fn settings<F>(argv0: Seq<u8>, state: CallerState, owners: F, words: Seq<Seq<u8>>) -> Seq<Setting<F>> {
        seq![Setting::Arg0(argv0), Setting::Restore(state), Setting::Inherit(owners)]
            + words.map_values(|w:Seq<u8>| Setting::Arg(w))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.obeys_prophetic_iter_laws(), words.decrease() is Some,
    ensures r.materialized(), r.program() == vendor@, words.produces().all(|p| p),
        r.settings() == settings(argv0@,state,*inputs,words.remaining().map_values(|w: &[u8]| w@)),
))]
pub(super) fn command<'a, C: Image>(
    vendor: &[u8],
    argv0: &[u8],
    state: CallerState,
    inputs: &C::Inputs,
    words: impl Iterator<Item = &'a [u8]>,
) -> C {
    let mut command = C::create(vendor);
    command.arg0(argv0);
    command.restore(state);
    command.inherit(inputs);
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant iter.iter.obeys_prophetic_iter_laws(), iter.iter.decrease() is Some, command.materialized(), command.program() == vendor@,
            command.settings() == settings(argv0@,state,*inputs,iter.seq().take(iter.index()).map_values(|w: &[u8]| w@)),
    ))]
    for word in words {
        command.argument(word);
        proof! {
            broadcast use Seq::lemma_push_map_commute;
            iter.seq().lemma_map_take_succ(|w: &[u8]| w@,iter.index());
        }
    }
    command
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.obeys_prophetic_iter_laws(), r.decrease() is Some, r.remaining().len() == args.len() == r.produces().len(),
        forall|i:int| 0 <= i < args.len() && r.produces()[i] ==> #[trigger] r.remaining()[i]@ == args@[i]@,
))]
pub(super) fn borrowed(args: &[Vec<u8>]) -> impl Iterator<Item = &[u8]> {
    args.iter().map(Vec::as_slice)
}

#[cfg_attr(verus_keep_ghost, verus_spec(image =>
    ensures image.materialized() && image.program() == vendor@ &&
        image.settings() == settings(argv0@,state,*inputs,args@.map_values(|w: Vec<u8>| w@)),
))]
pub(super) fn command_slice<C: Image>(
    vendor: &[u8],
    argv0: &[u8],
    state: CallerState,
    inputs: &C::Inputs,
    args: &[Vec<u8>],
) -> C {
    let words = borrowed(args);
    let command = command(vendor, argv0, state, inputs, words);
    proof! { assert(words.remaining().map_values(|w: &[u8]| w@) =~= args@.map_values(|w: Vec<u8>| w@)); }
    command
}

proof_trait! {
    trait Location {
        spec {
            spec fn base(&self) -> Seq<u8>;
            spec fn name(&self) -> Option<Seq<u8>>;
        }
        fn directory(&self) -> (r: &[u8]) {
            ensures r@ == self.base(),
        }
        fn basename(&self) -> (r: Option<&[u8]>) {
            ensures self.name() == match r {Some(s) => Some(s@), None => None},
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        None => explicit is None && location.name() is None,
        Some(n) => {
            &&& match explicit { Some(x) => n.name == x, None => location.name() == Some(n.name@) }
            &&& n.argv0@ == match caller { Some(x) => x@, None => n.name@ }
            &&& n.installed@ == installed(location.base(), n.name@)
            &&& n.vendor@ == vendor_path(location.base(),n.name@)
        },
    },
))]
pub(super) fn tool_names<'a, L: Location>(
    location: &'a L,
    explicit: Option<&'a [u8]>,
    caller: Option<Vec<u8>>,
) -> Option<Names<'a>> {
    let dir = location.directory();
    let inferred = location.basename();
    let name = match explicit {
        Some(name) => name,
        None => inferred?,
    };
    let argv0 = match caller {
        Some(word) => word,
        None => {
            let mut word = Vec::new();
            word.extend_from_slice(name);
            word
        }
    };
    let mut vendor = directory_prefix(dir);
    let mut installed = if name.first() == Some(&b'/') {
        Vec::new()
    } else {
        vendor.clone()
    };
    installed.extend_from_slice(name);
    vendor.push(b'.');
    vendor.extend_from_slice(name);
    vendor.extend_from_slice(&WRAPPED);
    Some(Names {
        name,
        argv0,
        installed,
        vendor,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == label(
    mode.explicit(), match launcher { Some(p) => p.name(), None => None },
),))]
pub(super) fn diagnostic_label<'a, P: Location>(
    mode: Mode<&'a [u8]>,
    launcher: Option<&'a P>,
) -> &'a [u8] {
    let basename = match launcher {
        Some(path) => path.basename(),
        None => None,
    };
    match basename {
        Some(name) => name,
        None => mode.name().unwrap_or(b"tool"),
    }
}

verus! {
    pub(super) open spec fn label(name: Option<&[u8]>, basename: Option<Seq<u8>>) -> Seq<u8> {
        match basename {
            Some(name) => name,
            None => match name { Some(name) => name@, None => b"tool"@ },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures *final(slot) == if mode is Launcher { Some(path) } else { *old(slot) },
))]
pub(super) fn remember_launcher<N, P>(mode: Mode<N>, slot: &mut Option<P>, path: P) {
    if matches!(mode, Mode::Launcher) {
        *slot = Some(path);
    }
}

verus! {
    pub(super) open spec fn vendor_path(directory: Seq<u8>, name: Seq<u8>) -> Seq<u8> {
        prefix(directory).push(b'.') + name + WRAPPED@
    }
}

pub(super) struct StandalonePlan {
    pub vendor: Vec<u8>,
    pub argv0: Vec<u8>,
    pub arguments: Vec<Vec<u8>>,
    pub name: Vec<u8>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StandalonePlan {
    #[cfg_attr(verus_keep_ghost, verus_spec(parts =>
        ensures parts.0@ == self.vendor@, parts.1@ == self.argv0@, parts.2@ == self.arguments@,
    ))]
    pub(super) fn command_arguments(&self) -> (&[u8], &[u8], &[Vec<u8>]) {
        (&self.vendor, &self.argv0, &self.arguments)
    }
}

// Selection depends only on the captured words and the executable lookup.
// A missing name is distinct from a failed lookup.
verus! {
    pub(super) open spec fn standalone<L: Location, E>(
        captured: (Option<Vec<u8>>, Vec<Vec<u8>>), executable: Result<L,E>,
        result: Result<StandalonePlan,Option<E>>,
    ) -> bool {
        match executable {
        Err(error) => result == Err(Some(error)),
        Ok(path) => match path.name() {
            None => result == Err(None),
            Some(name) => result matches Ok(plan) &&
                plan.name@ == name && plan.vendor@ == vendor_path(path.base(),name)
                && plan.argv0@ == (match captured.0 {Some(w)=>w@, None=>name})
                && plan.arguments == captured.1,
        },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures standalone(captured,executable,result),
))]
fn prepare_standalone<L: Location, E>(
    captured: (Option<Vec<u8>>, Vec<Vec<u8>>),
    executable: Result<L, E>,
) -> Result<StandalonePlan, Option<E>> {
    proof_decl! { let ghost observed = captured; }
    let path = match executable {
        Ok(path) => path,
        Err(error) => return Err(Some(error)),
    };
    let Some(names) = tool_names(&path, None, captured.0) else {
        return Err(None);
    };
    let mut name = Vec::new();
    name.extend_from_slice(names.name);
    let plan = StandalonePlan {
        name,
        vendor: names.vendor,
        argv0: names.argv0,
        arguments: captured.1,
    };
    proof! {
        assert(executable == Ok(path));
        assert(path.name() == Some(names.name@));
        assert(plan.name@ =~= names.name@);
        assert(plan.argv0@ == match observed.0 { Some(w) => w@, None => names.name@ });
    }
    Ok(plan)
}

proof_trait! {
    trait ForwardDiagnostic<E> {
        spec {
            spec fn ready(&self) -> bool;
            spec fn reported(&self, after: &Self, error: Option<E>, failure: Self::Failure) -> bool;
        }
        type Failure;

        fn startup_failed(&mut self, error: Option<E>) -> (failure: Self::Failure) {
            requires old(self).ready(),
            ensures old(self).reported(final(self),error,failure),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan =>
    requires old(diagnostic).ready(),
    ensures match plan {
        Ok(p) => standalone(captured,executable,Ok(p)) && *final(diagnostic) == *old(diagnostic),
        Err(failure) => exists|error:Option<E>| #[trigger] standalone(captured,executable,Err(error))
            && old(diagnostic).reported(final(diagnostic),error,failure),
    },
))]
pub(super) fn forward_plan<L: Location, E, D: ForwardDiagnostic<E>>(
    captured: (Option<Vec<u8>>, Vec<Vec<u8>>),
    executable: Result<L, E>,
    diagnostic: &mut D,
) -> Result<StandalonePlan, D::Failure> {
    match prepare_standalone(captured, executable) {
        Ok(plan) => Ok(plan),
        Err(error) => Err(diagnostic.startup_failed(error)),
    }
}
