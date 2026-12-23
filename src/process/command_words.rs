//! Assemble Unix command names and pass byte arguments to the vendor in order.

#[cfg(not(verus_keep_ghost))]
use super::CallerState;
use super::tool::{PreparedArgs, Tool};
#[cfg(verus_keep_ghost)]
use crate::caller::CallerState;
use crate::inheritance::Hook;
#[cfg(verus_keep_ghost)]
use crate::native_arguments::byte_words;
#[cfg(verus_keep_ghost)]
use crate::path_coordinates::{name_bytes, parent_bytes};
use crate::staged::InputFiles;
#[cfg(verus_keep_ghost)]
use crate::std_path::path_bytes;
use crate::unix_path::file_name;
#[cfg(verus_keep_ghost)]
use crate::unix_path::prefix;
#[cfg(verus_keep_ghost)]
use crate::{
    caller, command_runtime::CommandLine, native_pipes::Command as Built,
    public_producer::tool_image, quoting::word_bytes, supervised_command, tool::selected,
};
#[cfg(verus_keep_ghost)]
use crate::{std_command as unix, std_os_str};
use std::ffi::{OsStr, OsString};
use std::os::unix::{
    ffi::{OsStrExt, OsStringExt},
    process::CommandExt,
};
use std::path::PathBuf;
#[cfg(not(verus_keep_ghost))]
use std::process::Command as Built;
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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(explicit), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.explicit()))]
    pub(super) fn name(self) -> Option<N> {
        match self {
            Self::Standalone(name) => name,
            Self::Launcher => None,
        }
    }
}

// Only standalone startup consults procfs. A missing launcher operand
// is distinct from an operating-system error resolving the executable.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode is Standalone ==> executable.requires(()),
    ensures match mode {
        Mode::Standalone(_) => final(lookup)@ matches Some(reply) && executable.ensures((),reply) &&
            match reply {
                Ok(path) => r matches Ok(Some(launch)) && launch.path == path &&
                    launch.options.len() == 0 && launch.arguments == args,
                Err(e) => r == Err(e),
            },
        Mode::Launcher => final(lookup)@ is None &&
            (r matches Ok(launch) && launcher_arguments(byte_words(args@),launch)),
    },
))]
pub(super) fn launch<N, E>(
    mode: Mode<N>,
    args: Vec<Vec<u8>>,
    executable: impl FnOnce() -> Result<PathBuf, E>,
    #[cfg(verus_keep_ghost)] lookup: &mut Ghost<Option<Result<PathBuf, E>>>,
) -> Result<Option<LauncherArgs>, E> {
    match mode {
        Mode::Standalone(_) => {
            let reply = executable();
            proof! { *lookup = Ghost(Some(reply)); }
            Ok(Some(LauncherArgs {
                path: reply?,
                options: Vec::new(),
                arguments: args,
            }))
        }
        Mode::Launcher => {
            proof! { *lookup = Ghost(None); }
            Ok(launcher(args))
        }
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tool {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires caller::decodes(capture@,state),
        ensures r.line.restores(state), supervised_command::admissible_native(&r),
            ({
                let (args,owners) = selected(current@,prepared);
                tool_image(self,owners,word_bytes(args),capture@,identity@,&r)
            }),
    ))]
    pub(super) fn assemble_slice(
        &self,
        state: CallerState,
        current: &[Vec<u8>],
        prepared: Option<PreparedArgs>,
        #[cfg(verus_keep_ghost)] capture: Ghost<u8>,
        #[cfg(verus_keep_ghost)] identity: Ghost<int>,
    ) -> Built {
        let (args, files) = match prepared {
            Some(PreparedArgs { ref args, inputs }) => (args.as_slice(), inputs),
            None => (current, InputFiles::default()),
        };
        let words = args.iter().map(Vec::as_slice);
        let built = self.assemble(
            state,
            files.0,
            words,
            #[cfg(verus_keep_ghost)]
            capture,
            #[cfg(verus_keep_ghost)]
            identity,
        );
        proof! { assert(words.remaining().map_values(|w:&[u8]| w@) =~= word_bytes(args@)); }
        built
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires caller::decodes(capture@,state), words.obeys_prophetic_iter_laws(), words.decrease() is Some,
        ensures words.produces().all(|p|p), r.line.restores(state), supervised_command::admissible_native(&r),
            tool_image(self,files@,words.remaining().map_values(|w:&[u8]| w@),capture@,identity@,&r),
    ))]
    pub(super) fn assemble<'a>(
        &self,
        state: CallerState,
        files: Vec<std::fs::File>,
        words: impl Iterator<Item = &'a [u8]>,
        #[cfg(verus_keep_ghost)] capture: Ghost<u8>,
        #[cfg(verus_keep_ghost)] identity: Ghost<int>,
    ) -> Built {
        let vendor = self.vendor().as_os_str().as_bytes();
        let argv0 = self.argv0().as_bytes();
        #[cfg(verus_keep_ghost)]
        let mut staged = None;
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
        state.restore(&mut command);
        if !files.is_empty() {
            let hook = Hook::capture(files);
            // The native proof runs the retained hook against the child descriptor table.
            #[cfg(verus_keep_ghost)]
            {
                staged = Some(hook);
            }
            #[cfg(not(verus_keep_ghost))]
            hook.install(&mut command);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant iter.iter.obeys_prophetic_iter_laws(), iter.iter.decrease() is Some,
                words_of(&command, vendor@, argv0@, iter.seq().take(iter.index()).map_values(|w: &[u8]| w@)),
                crate::caller_hook::installed(&command,state),
                unix::process_group(&command) is None,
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
        #[cfg(verus_keep_ghost)]
        {
            let restore = if caller::needs_restore(state) {
                Some(state)
            } else {
                None
            };
            let built = Built::from_tool(CommandLine { command }, restore, staged, identity);
            proof! {
                supervised_command::tool_admissible(&built,vendor@,argv0@,
                    words.remaining().map_values(|w:&[u8]| w@),state);
            }
            built
        }
        #[cfg(not(verus_keep_ghost))]
        command
    }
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
