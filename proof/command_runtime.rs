//! Materialize the packaged command in the pinned Unix C-string array.

use vstd::prelude::*;

use crate::caller::{self, CallerState};
use crate::exec_runtime::{copy_word, pinned_args};

// An occupied slot owns a C string, including the empty C string. None is
// the null pointer. Rust supplies live NUL-terminated storage for each entry
// and preserves it until the array replaces or drops it.
struct CStringArray {
    ptrs: Vec<Option<Vec<u8>>>,
}

verus! {
    impl CStringArray {
        closed spec fn slots(&self) -> Seq<Option<Vec<u8>>> { self.ptrs@ }
    }

    closed spec fn terminated(words: Seq<Option<Vec<u8>>>) -> bool {
        &&& words.len() > 0
        &&& words.last() is None
        &&& forall|i:int| 0 <= i < words.len() - 1 ==> (#[trigger] words[i]) is Some
    }
}

verus! {
impl CStringArray {
    fn with_capacity(capacity: usize) -> (array: Self)
        requires capacity < usize::MAX,
        ensures array.slots() == seq![None],
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/array_new.rs"))
    }

    fn write(&mut self, index: usize, item: Vec<u8>)
        requires terminated(old(self).slots()), index < old(self).slots().len() - 1,
        ensures final(self).slots() == old(self).slots().update(index as int, Some(item)),
            terminated(final(self).slots()),
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/array_write.rs"));
        proof! { assert(self.slots().last() == old(self).slots().last()); }
    }

    fn push(&mut self, item: Vec<u8>)
        requires terminated(old(self).slots()),
        ensures final(self).slots() == old(self).slots().drop_last().push(Some(item)).push(None),
            terminated(final(self).slots()),
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/array_push.rs"));
        proof! { assert(self.slots() =~= old(self).slots().drop_last().push(Some(item)).push(None)); }
    }
}
}

pub(super) struct Command {
    program: Vec<u8>,
    args: CStringArray,
    env_clear: bool,
    env_modified: bool,
    cwd: Option<()>,
    chroot: Option<()>,
    uid: Option<()>,
    gid: Option<()>,
    saw_nul: bool,
    closures: Vec<CallerState>,
    groups: Option<()>,
    stdin: Option<Stdio>,
    stdout: Option<Stdio>,
    stderr: Option<Stdio>,
    pgroup: Option<()>,
    setsid: bool,
}

enum Stdio {
    Inherit,
    Null,
}

enum ChildStdio {
    Inherit,
}

struct StdioPipes {
    stdin: Option<()>,
    stdout: Option<()>,
    stderr: Option<()>,
}

struct ChildPipes {
    stdin: ChildStdio,
    stdout: ChildStdio,
    stderr: ChildStdio,
}

verus! {
    impl Stdio {
        fn to_child_stdio(&self, readable: bool) -> (reply: Result<(ChildStdio, Option<()>), ()>)
            requires self is Inherit,
            ensures reply == Ok((ChildStdio::Inherit, None)),
        {
            include!(concat!(env!("RUST_EXEC_TAIL"), "/inherited_stdio.rs"))
        }
    }

    impl ChildPipes {
        spec fn inherited(&self) -> bool {
            self.stdin is Inherit && self.stdout is Inherit && self.stderr is Inherit
        }
    }

    impl StdioPipes {
        spec fn empty(&self) -> bool {
            self.stdin is None && self.stdout is None && self.stderr is None
        }
    }

    impl Command {
        fn is_unchanged(&self) -> (result: bool)
            ensures result == (!self.env_clear && !self.env_modified),
        {
            include!(concat!(env!("RUST_EXEC_TAIL"), "/env_unchanged.rs"))
        }

        fn capture_if_changed(&self) -> (env: Option<()>)
            ensures env is None <==> !self.env_clear && !self.env_modified,
        {
            include!(concat!(env!("RUST_EXEC_TAIL"), "/env_capture.rs"))
        }

        fn capture_env(&self) -> (env: Option<()>)
            ensures env is None <==> !self.env_clear && !self.env_modified,
        {
            include!(concat!(env!("RUST_EXEC_TAIL"), "/capture_env.rs"))
        }

        fn setup_io(&self, default: Stdio, needs_stdin: bool) -> (reply: Result<(StdioPipes, ChildPipes), ()>)
            requires self.inherits(), default is Inherit, needs_stdin,
            ensures reply matches Ok((ours, theirs)) && ours.empty() && theirs.inherited(),
        {
            include!(concat!(env!("RUST_EXEC_TAIL"), "/setup_io.rs"))
        }

        fn exec_setup(&self, default: Stdio) -> (reply: Result<(Option<()>, StdioPipes, ChildPipes), ()>)
            requires self.inherits(), default is Inherit,
            ensures reply matches Ok((envp, ours, theirs)) && envp is None && ours.empty() && theirs.inherited(),
        {
            include!(concat!(env!("RUST_EXEC_TAIL"), "/exec_setup.rs"))
        }

        pub(super) fn verify_inherited_setup(&self) -> (envp: Option<()>)
            requires self.inherits(),
            ensures envp is None,
        {
            // The public CommandExt entry selects the inherited default.
            let Ok((envp, _, _)) = self.exec_setup(Stdio::Inherit) else { unreachable!() };
            envp
        }
    }
}

verus! {
    impl Command {
        pub(super) closed spec fn argv(&self) -> Seq<Option<Vec<u8>>> { self.args.slots() }
        pub(super) closed spec fn program(&self) -> Seq<u8> { self.program@ }
        pub(super) closed spec fn hooks(&self) -> Seq<CallerState> { self.closures@ }
        pub(super) closed spec fn inherits(&self) -> bool {
            &&& !self.env_clear && !self.env_modified && !self.saw_nul
            &&& self.cwd is None && self.chroot is None && self.pgroup is None && !self.setsid
            &&& self.groups is None && self.uid is None && self.gid is None
            &&& self.stdin is None && self.stdout is None && self.stderr is None
        }
    }

    pub(super) open spec fn nul_free(bytes: Seq<u8>) -> bool { !bytes.contains(0u8) }
    pub(super) open spec fn caller_hooks(state: CallerState) -> Seq<CallerState> {
        if caller::restore_needed(state) { seq![state] } else { Seq::empty() }
    }
}

// For supported kernel strings, carry the successful CString::new value.
#[verus_spec(word =>
    requires nul_free(bytes@),
    ensures word@ == bytes@, *final(saw_nul) == *old(saw_nul),
)]
fn os2c(bytes: &[u8], saw_nul: &mut bool) -> Vec<u8> {
    copy_word(bytes)
}

#[verus_spec(hook => ensures hook == if caller::restore_needed(state) { Some(state) } else { None },)]
fn restore_hook(state: CallerState) -> Option<CallerState> {
    if caller::needs_restore(state) {
        Some(state)
    } else {
        None
    }
}

verus! {
impl Command {
    fn new(program: &[u8]) -> (command: Self)
        requires nul_free(program@),
        ensures command.program() == program@, command.inherits(), command.closures@.len() == 0,
            terminated(command.argv()), command.argv().len() == 2,
            command.argv()[0] matches Some(initial) && initial@ == program@,
    {
        let command = include!(concat!(env!("RUST_EXEC_TAIL"), "/command_new.rs"));
        proof! { assert(command.argv()[0] matches Some(initial) && initial@ == program@); }
        command
    }

    fn set_arg_0(&mut self, arg: &[u8])
        requires nul_free(arg@), terminated(old(self).argv()), old(self).argv().len() > 1,
        ensures final(self).program() == old(self).program(),
            final(self).inherits() == old(self).inherits(), terminated(final(self).argv()),
            final(self).hooks() == old(self).hooks(),
            final(self).argv().len() == old(self).argv().len(),
            final(self).argv()[0] matches Some(first) && first@ == arg@,
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/command_arg0.rs"));
    }

    fn arg(&mut self, arg: &[u8])
        requires nul_free(arg@), terminated(old(self).argv()),
        ensures final(self).program() == old(self).program(), terminated(final(self).argv()),
            final(self).inherits() == old(self).inherits(),
            final(self).hooks() == old(self).hooks(),
            final(self).argv().len() == old(self).argv().len() + 1,
            final(self).argv().take(old(self).argv().len() - 1) == old(self).argv().drop_last(),
            final(self).argv()[old(self).argv().len() - 1] matches Some(last) && last@ == arg@,
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/command_arg.rs"));
        proof! { assert(self.argv().take(old(self).argv().len() - 1) =~= old(self).argv().drop_last()); }
    }

    fn register(&mut self, f: CallerState)
        ensures final(self).hooks() == old(self).hooks().push(f),
            final(self).program() == old(self).program(), final(self).argv() == old(self).argv(),
            final(self).inherits() == old(self).inherits(),
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/register.rs"));
    }

    fn restore(&mut self, state: CallerState)
        ensures final(self).hooks() == old(self).hooks() + caller_hooks(state),
            final(self).program() == old(self).program(), final(self).argv() == old(self).argv(),
            final(self).inherits() == old(self).inherits(),
    {
        include!(concat!(env!("RUST_EXEC_TAIL"), "/caller_hook.rs"));
        proof { assert(self.hooks() =~= old(self).hooks() + caller_hooks(state)); }
    }

    // The standalone supplies InputFiles::default(). The shared attach
    // contract has no registration for that empty owner sequence.
    fn inherit_empty(&mut self)
        ensures *final(self) == *old(self),
    {}
}

    pub(super) closed spec fn kernel_words(command: &Command, first: Seq<u8>, tail: Seq<Vec<u8>>) -> bool {
        &&& terminated(command.argv())
        &&& command.argv().len() == tail.len() + 2
        &&& command.argv()[0] matches Some(word) && word@ == first
        &&& forall|i: int| 0 <= i < tail.len() ==>
            ((#[trigger] command.argv()[i + 1]) matches Some(word) && word@ == tail[i]@)
    }
}

#[verus_spec(command =>
    requires nul_free(program@), nul_free(first@),
        forall|i: int| 0 <= i < tail.len() ==> nul_free((#[trigger] tail@[i])@),
    ensures command.program() == program@, command.inherits(), kernel_words(&command, first@, tail@),
        command.hooks() == caller_hooks(state),
)]
pub(super) fn prepare(
    program: &[u8],
    first: &[u8],
    state: CallerState,
    tail: &[Vec<u8>],
) -> Command {
    let mut command = include!(concat!(env!("RUST_EXEC_TAIL"), "/build_command.rs"));
    proof! { assert(kernel_words(&command, first@, tail@.take(0))); }
    #[verus_spec(invariant
        command.program() == program@, command.inherits(), kernel_words(&command, first@, tail@.take(index as int)),
        command.hooks() == caller_hooks(state),
        forall|i: int| 0 <= i < tail.len() ==> nul_free((#[trigger] tail@[i])@),
    )]
    for index in 0..tail.len() {
        proof_decl! { let ghost before = command.argv(); }
        include!(concat!(env!("RUST_EXEC_TAIL"), "/append_word.rs"));
        proof! {
            let prior = command.argv().take(before.len() - 1);
            assert(before.drop_last()[0] == before[0]);
            assert(prior[0] == command.argv()[0]);
            assert forall|i: int| 0 <= i < index + 1 implies
                ((#[trigger] command.argv()[i + 1]) matches Some(word) && word@ == tail@.take(index + 1)[i]@) by {
                if i < index {
                    assert(prior[i + 1] == command.argv()[i + 1]);
                    assert(before.drop_last()[i + 1] == before[i + 1]);
                }
            }
        }
    }
    proof! { assert(tail@.take(tail.len() as int) =~= tail@); }
    command
}

// Interpret the C array that the native runtime hands to execve. The count
// here is the proven extent up to the sole null pointer.
#[verus_spec(words =>
    requires kernel_words(command, first@, tail@),
    ensures words@.map_values(|word: Vec<u8>| word@) == seq![first@] + tail@.map_values(|word: Vec<u8>| word@),
)]
pub(super) fn argv_words(
    command: &Command,
    first: Ghost<Seq<u8>>,
    tail: Ghost<Seq<Vec<u8>>>,
) -> Vec<Vec<u8>> {
    let pointers = &command.args.ptrs;
    let words = pinned_args(pointers.len() - 1, pointers);
    proof! {
        assert(words.len() == pointers.len() - 1) by {
            if words.len() < pointers.len() - 1 {
                assert(pointers@[words.len() as int] is Some);
            }
        }
        let expected = seq![first@] + tail@.map_values(|word: Vec<u8>| word@);
        assert forall|i: int| 0 <= i < words.len() implies
            (#[trigger] words@[i])@ == expected[i] by {
            if i == 0 {
                assert(pointers@[0] matches Some(word) && word@ == first@);
            } else {
                assert(pointers@[(i - 1) + 1] matches Some(word) && word@ == tail@[i - 1]@);
            }
        }
        assert(words@.map_values(|word:Vec<u8>| word@) =~= expected);
    }
    words
}
