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

proof_trait! {
    trait Standalone: entry::Exec {
        spec {
            spec fn original(&self) -> Seq<Vec<u8>>;
            spec fn executable(&self) -> Result<Self::Path,Self::Error>;
            spec fn caller(&self) -> CallerState;
            spec fn empty_inputs(&self) -> Self::Inputs;
            spec fn startup_error(&self) -> Option<Option<Self::Error>>;
        }
        type Source: Iterator<Item = Vec<u8>>;
        type Path: Location;
        type Inputs;
        fn arguments(&self) -> (r: Self::Source) {
            ensures r.obeys_prophetic_iter_laws(), r.remaining() == self.original(),
        }
        fn installed_executable(&self) -> (r: Result<Self::Path,Self::Error>) {
            ensures r == self.executable(),
        }
        fn caller_state(&self) -> (r: CallerState) {
            ensures r == self.caller(),
        }
        fn unprepared(&self) -> (r: Self::Inputs) {
            ensures r == self.empty_inputs(),
        }
        fn label(&mut self, name: &[u8]) -> (r: ()) {
            ensures old(self).valid() ==> final(self).valid(), final(self).events() == old(self).events(), final(self).diagnostic_name() == name@,
                final(self).empty_inputs() == old(self).empty_inputs(),
        }
        fn startup_failed(&mut self, error: Option<Self::Error>) -> (r: ()) {
            ensures old(self).valid() ==> final(self).valid(), final(self).events() == old(self).events(), final(self).startup_error() == Some(error),
                final(self).empty_inputs() == old(self).empty_inputs(),
        }
    }
}

verus! {
    pub(super) open spec fn vendor_path(directory: Seq<u8>, name: Seq<u8>) -> Seq<u8> {
        prefix(directory).push(b'.') + name + WRAPPED@
    }

    // Interpreted before exec, including on runs where exec never returns.
    pub(super) open spec fn standalone_image<S: Standalone>(io: &S, path: S::Path, name: Seq<u8>, image: S::Command) -> bool
        where S::Command: Image<Inputs = S::Inputs>
    {
        let original = io.original();
        let zero = if original.len() == 0 { name } else { original[0]@ };
        let tail = if original.len() == 0 { Seq::<Vec<u8>>::empty() } else { original.skip(1) };
        &&& path.name() == Some(name)
        &&& image.program() == vendor_path(path.base(),name)
        &&& image.settings() == settings(zero,io.caller(),io.empty_inputs(),tail.map_values(|w:Vec<u8>| w@))
    }
}

pub(super) struct StandalonePlan {
    pub vendor: Vec<u8>,
    pub argv0: Vec<u8>,
    pub arguments: Vec<Vec<u8>>,
    pub caller: CallerState,
}

verus! {
    pub(super) open spec fn plan_for<S: Standalone>(io: &S, path: S::Path, name: Seq<u8>, plan: StandalonePlan) -> bool {
        let original = io.original();
        &&& path.name() == Some(name)
        &&& plan.vendor@ == vendor_path(path.base(),name)
        &&& plan.caller == io.caller()
        &&& if original.len() == 0 { plan.argv0@ == name && plan.arguments.len() == 0 }
            else { plan.argv0@ == original[0]@ && plan.arguments@ == original.skip(1) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan =>
    requires old(io).events().len() == 0,
    ensures old(io).valid() ==> final(io).valid(), final(io).events().len() == 0, match old(io).executable() {
        Err(error) => plan is None && final(io).startup_error() == Some(Some(error)),
        Ok(path) => match path.name() {
            None => plan is None && final(io).startup_error() == Some(None),
            Some(name) => final(io).diagnostic_name() == name &&
                (plan matches Some(chosen) && plan_for(old(io),path,name,chosen)),
        },
    }, final(io).empty_inputs() == old(io).empty_inputs(),
))]
pub(super) fn prepare_standalone<S: Standalone>(io: &mut S) -> Option<StandalonePlan> {
    let (argv0, args) = capture(io.arguments());
    let path = match io.installed_executable() {
        Ok(path) => path,
        Err(error) => {
            io.startup_failed(Some(error));
            return None;
        }
    };
    let Some(names) = tool_names(&path, None, argv0) else {
        io.startup_failed(None);
        return None;
    };
    let state = io.caller_state();
    io.label(names.name);
    proof! {
        if old(io).original().len() > 0 {
            assert(args@ =~= old(io).original().skip(1));
            assert(argv0 matches Some(w) && w == old(io).original()[0]);
        }
    }
    Some(StandalonePlan {
        vendor: names.vendor,
        argv0: names.argv0,
        arguments: args,
        caller: state,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(status =>
    requires old(io).valid(), old(io).events().len() == 0,
    ensures final(io).valid(), match old(io).executable() {
        Err(error) => status == 1 && final(io).events().len() == 0 && final(io).startup_error() == Some(Some(error)),
        Ok(path) => match path.name() {
            None => status == 1 && final(io).events().len() == 0 && final(io).startup_error() == Some(None),
            Some(name) => status == entry::LAUNCH_FAILED as u8 &&
                (final(io).events()[0] matches entry::ExecEvent::Failed(_, tried, _) &&
                    standalone_image(old(io), path, name, tried) && entry::overlay_failure(final(io).events(), tried, name)),
        },
    },
))]
pub(super) fn standalone<S: Standalone>(io: &mut S) -> u8
where
    S::Command: Image<Inputs = S::Inputs>,
{
    match prepare_standalone(io) {
        Some(plan) => {
            let image = command_slice(
                &plan.vendor,
                &plan.argv0,
                plan.caller,
                &io.unprepared(),
                &plan.arguments,
            );
            entry::overlay(io, image) as u8
        }
        None => 1,
    }
}
