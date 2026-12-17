//! Assemble Unix command names and pass byte arguments to the vendor in order.

#[cfg(verus_keep_ghost)]
use crate::native_arguments::byte_words;
#[cfg(verus_keep_ghost)]
use crate::path_coordinates::{name_bytes, parent_bytes};
#[cfg(verus_keep_ghost)]
use crate::std_path::path_bytes;
use crate::unix_path::file_name;
#[cfg(verus_keep_ghost)]
use crate::unix_path::prefix;
#[cfg(verus_keep_ghost)]
use crate::{std_command as unix, std_os_str};
use std::ffi::{OsStr, OsString};
use std::os::unix::{
    ffi::{OsStrExt, OsStringExt},
    process::CommandExt,
};
use std::path::PathBuf;
use std::process::Command;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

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

pub(super) struct LauncherArgs {
    pub options: Vec<Vec<u8>>,
    pub path: PathBuf,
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

proof_trait! {
    trait LaunchSource {
        spec {
            spec fn read_ready(&self) -> bool;
            spec fn lookup_receipt(&self, after: &Self, observation: Result<PathBuf, Self::Error>) -> bool;
        }
        type Error;

        fn executable(&mut self) -> (r: Result<PathBuf, Self::Error>) {
            requires old(self).read_ready(),
            ensures old(self).lookup_receipt(final(self), r),
        }

    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode is Standalone ==> old(io).read_ready(),
        mode is Launcher ==> invalid.requires(()),
    ensures match mode {
        Mode::Standalone(_) => match r {
            Ok(launch) => old(io).lookup_receipt(final(io), Ok(launch.path))
                && launch.options.len() == 0 && launch.arguments == args,
            Err(error) => old(io).lookup_receipt(final(io), Err(error)),
        },
        Mode::Launcher => *final(io) == *old(io) && match r {
            Ok(launch) => launcher_arguments(byte_words(args@),Some(launch)),
            Err(error) => invalid.ensures((), error) && launcher_arguments(byte_words(args@),None),
        },
    },
))]
pub(super) fn launch<N, S: LaunchSource>(
    mode: Mode<N>,
    args: Vec<Vec<u8>>,
    io: &mut S,
    invalid: impl FnOnce() -> S::Error,
) -> Result<LauncherArgs, S::Error> {
    match mode {
        Mode::Standalone(_) => match io.executable() {
            Ok(path) => Ok(LauncherArgs {
                path,
                options: Vec::new(),
                arguments: args,
            }),
            Err(error) => Err(error),
        },
        Mode::Launcher => launcher(args).ok_or_else(invalid),
    }
}

verus! {
    pub(super) open spec fn launcher_option(word: Seq<u8>) -> bool {
        word.len() >= 2 && word[0] == b'-' && word[1] == b'-'
    }

    pub(super) open spec fn first_operand(input: Seq<Seq<u8>>, i: int) -> bool {
        0 <= i < input.len() && !launcher_option(input[i])
            && forall|j:int| 0 <= j < i ==> launcher_option(#[trigger] input[j])
    }

    pub(super) open spec fn launcher_arguments(input: Seq<Seq<u8>>, result: Option<LauncherArgs>) -> bool {
        match result {
            Some(parts) => {
                let path = path_bytes(&parts.path);
                &&& input == byte_words(parts.options@) + seq![path] + byte_words(parts.arguments@)
                &&& path.len() > 0 && path[0] == b'/' && name_bytes(path) is Some
                &&& forall|i:int| 0 <= i < parts.options.len() ==> launcher_option(#[trigger] parts.options@[i]@)
            },
            None => forall|i:int| #[trigger] first_operand(input,i) ==>
                input[i].len() == 0 || input[i][0] != b'/' || name_bytes(input[i]) is None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures launcher_arguments(byte_words(input@), r),))]
fn launcher(input: Vec<Vec<u8>>) -> Option<LauncherArgs> {
    let mut options = input;
    let i = options.iter().position({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == !launcher_option(word@),))]
        |word: &Vec<u8>| word.len() < 2 || word[0] != b'-' || word[1] != b'-'
    })?;
    let arguments = options.split_off(i + 1);
    let path = options.pop()?;
    proof! {
        assert(byte_words(input@) =~= byte_words(options@) + seq![path@] + byte_words(arguments@));
        assert forall|j:int| 0 <= j < options.len() implies launcher_option(#[trigger] options@[j]@) by {
            assert(options@[j] == input@[j]);
        }
        assert forall|j:int| #[trigger] first_operand(byte_words(input@),j) implies j == i by {
            if i < j { assert(launcher_option(byte_words(input@)[i as int])); }
        }
    }
    if path.first() == Some(&b'/') && file_name(&path).is_some() {
        let word = path;
        let path = PathBuf::from(OsString::from_vec(word));
        proof! { assert(path_bytes(&path) == word@); }
        Some(LauncherArgs {
            options,
            path,
            arguments,
        })
    } else {
        None
    }
}

verus! {
    pub(super) open spec fn same_words(before: &Command, after: &Command) -> bool {
        &&& unix::readable(before) == unix::readable(after)
        &&& unix::program(before) == unix::program(after)
        &&& unix::first(before) == unix::first(after)
        &&& unix::tail(before) == unix::tail(after)
        &&& unix::rejected(before) == unix::rejected(after)
    }

    pub(super) open spec fn rejected(program: Seq<u8>, first: Seq<u8>, words: Seq<Seq<u8>>) -> bool {
        ||| program.contains(0u8)
        ||| first.contains(0u8)
        ||| exists|i: int| 0 <= i < words.len() && (#[trigger] words[i]).contains(0u8)
    }

    pub(super) open spec fn words_of(command: &Command, program: Seq<u8>, first: Seq<u8>, words: Seq<Seq<u8>>) -> bool {
        &&& unix::readable(command)
        &&& unix::program(command) == unix::stored(program)
        &&& unix::first(command) == unix::stored(first)
        &&& unix::tail(command) == words.map_values(|word: Seq<u8>| unix::stored(word))
        &&& unix::rejected(command) == rejected(program, first, words)
    }

    proof fn rejected_push(program: Seq<u8>, first: Seq<u8>, words: Seq<Seq<u8>>, word: Seq<u8>)
        ensures rejected(program, first, words.push(word)) == (rejected(program, first, words) || word.contains(0u8)),
    {
        if rejected(program,first,words.push(word)) && !rejected(program,first,words) {
            let i = choose|i: int| 0 <= i < words.push(word).len() && (#[trigger] words.push(word)[i]).contains(0u8);
            if i < words.len() { assert(words[i] == words.push(word)[i]); }
        }
        if rejected(program,first,words) && !program.contains(0u8) && !first.contains(0u8) {
            let i = choose|i: int| 0 <= i < words.len() && (#[trigger] words[i]).contains(0u8);
            assert(words[i] == words.push(word)[i]);
        }
        if word.contains(0u8) { assert(words.push(word)[words.len() as int] == word); }
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures std_os_str::os_bytes(r) == word@, std_os_str::transparent_argument(r),
))]
fn borrowed_word(word: &[u8]) -> &OsStr {
    let word = OsStr::from_bytes(word);
    proof! { std_os_str::borrowed_argument(word); }
    word
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.obeys_prophetic_iter_laws(), words.decrease() is Some,
        forall|command: Command| #[trigger] words_of(&command, vendor@, argv0@, Seq::empty()) ==> restore.requires((command,)) && inherit.requires((command,)),
        forall|command: Command, reply: (Command, A)| #[trigger] restore.ensures((command,), reply)
            ==> same_words(&command, &reply.0),
        forall|command: Command, reply: (Command, B)| #[trigger] inherit.ensures((command,), reply)
            ==> same_words(&command, &reply.0),
    ensures words_of(&r.0, vendor@, argv0@, words.remaining().map_values(|w: &[u8]| w@)),
        words.produces().all(|p| p),
        final(hooks)@ matches Some((bare, restored, inherited)) && {
            &&& words_of(&bare, vendor@, argv0@, Seq::empty())
            &&& unix::callbacks(&bare).len() == 0 && unix::process_group(&bare) is None
            &&& unix::callbacks(&r.0) == unix::callbacks(&inherited)
            &&& unix::process_group(&r.0) == unix::process_group(&inherited)
            &&& restore.ensures((bare,), (restored, r.1))
            &&& inherit.ensures((restored,), (inherited, r.2))
        },
))]
pub(super) fn command<'a, A, B>(
    vendor: &[u8],
    argv0: &[u8],
    words: impl Iterator<Item = &'a [u8]>,
    restore: impl FnOnce(Command) -> (Command, A),
    inherit: impl FnOnce(Command) -> (Command, B),
    #[cfg(verus_keep_ghost)] hooks: &mut Ghost<Option<(Command, Command, Command)>>,
) -> (Command, A, B) {
    proof! {
        let input = words.remaining();
        let view = |word: &[u8]| word@;
        assert(input.take(0).map_values(view) =~= Seq::<Seq<u8>>::empty());
        assert(input.take(input.len() as int).map_values(view) =~= input.map_values(view));
    }
    let mut command = Command::new(borrowed_word(vendor));
    command.arg0(borrowed_word(argv0));
    proof! {
        assert(Seq::<Seq<u8>>::empty().map_values(|word: Seq<u8>| unix::stored(word)) =~= Seq::<Seq<u8>>::empty());
        assert(words_of(&command, vendor@, argv0@, Seq::empty()));
    }
    proof_decl! { let ghost bare = command; }
    let (command, restored_receipt) = restore(command);
    proof_decl! { let ghost after_restore = command; }
    proof! {
        assert(restore.ensures((bare,), (after_restore, restored_receipt)));
        assert(words_of(&command, vendor@, argv0@, Seq::empty()));
    }
    let (mut command, inherited_receipt) = inherit(command);
    proof_decl! { let ghost after_inherit = command; }
    proof! {
        assert(inherit.ensures((after_restore,), (after_inherit, inherited_receipt)));
        assert(words_of(&command, vendor@, argv0@, Seq::empty()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant iter.iter.obeys_prophetic_iter_laws(), iter.iter.decrease() is Some,
            words_of(&command, vendor@, argv0@, iter.seq().take(iter.index()).map_values(|w: &[u8]| w@)),
            unix::callbacks(&command) == unix::callbacks(&after_inherit),
            unix::process_group(&command) == unix::process_group(&after_inherit),
    ))]
    for word in words {
        proof_decl! { let ghost prior = iter.seq().take(iter.index()).map_values(|w: &[u8]| w@); }
        command.arg(borrowed_word(word));
        proof! {
            broadcast use Seq::lemma_push_map_commute;
            iter.seq().lemma_map_take_succ(|w: &[u8]| w@,iter.index());
            rejected_push(vendor@, argv0@, prior, word@);
        }
    }
    proof! { *hooks = Ghost(Some((bare, after_restore, after_inherit))); }
    (command, restored_receipt, inherited_receipt)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.obeys_prophetic_iter_laws(), r.decrease() is Some, r.remaining().len() == args.len() == r.produces().len(),
        forall|i:int| 0 <= i < args.len() && r.produces()[i] ==> #[trigger] r.remaining()[i]@ == args@[i]@,
))]
pub(super) fn borrowed(args: &[Vec<u8>]) -> impl Iterator<Item = &[u8]> {
    args.iter().map(Vec::as_slice)
}

verus! {
    pub(super) open spec fn tool_directory(location: Seq<u8>) -> Seq<u8> {
        match (name_bytes(location),parent_bytes(location)) {
            (Some(_),Some(parent)) => parent,
            _ => location,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == label(
    explicit, match launcher { Some(p) => name_bytes(p@), None => None },
),))]
pub(super) fn diagnostic_label<'a>(
    explicit: Option<&'a [u8]>,
    launcher: Option<&'a [u8]>,
) -> &'a [u8] {
    let basename = match launcher {
        Some(path) => file_name(path),
        None => None,
    };
    match basename {
        Some(name) => name,
        None => explicit.unwrap_or(b"tool"),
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
pub(super) fn remember_launcher<N>(mode: Mode<N>, slot: &mut Option<PathBuf>, path: PathBuf) {
    if matches!(mode, Mode::Launcher) {
        *slot = Some(path);
    }
}

verus! {
    pub(super) open spec fn vendor_path(directory: Seq<u8>, name: Seq<u8>) -> Seq<u8> {
        prefix(directory).push(b'.') + name + WRAPPED@
    }
}
