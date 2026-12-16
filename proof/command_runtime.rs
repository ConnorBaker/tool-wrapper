//! Byte and hook observations of the packaged command under the Unix Command contract.

use vstd::{prelude::*, std_specs::iter::IteratorSpec};

use crate::caller::{self, CallerState};
use crate::exec_runtime::{copy_word, pinned_args};

// An occupied slot owns a C string, including the empty C string. None is
// the null pointer. Rust supplies live NUL-terminated storage for each entry
// and preserves it until the array replaces or drops it.
pub(super) struct CStringArray {
    ptrs: Vec<Option<Vec<u8>>>,
}

verus! {
    impl CStringArray {
        pub(super) closed spec fn slots(&self) -> Seq<Option<Vec<u8>>> { self.ptrs@ }

        pub(super) closed spec fn terminated(&self) -> bool { terminated(self.slots()) }
    }

    impl View for CStringArray {
        type V = Seq<Vec<u8>>;

        closed spec fn view(&self) -> Self::V {
            self.slots().drop_last().map_values(|slot:Option<Vec<u8>>| slot->Some_0)
        }
    }

    closed spec fn terminated(words: Seq<Option<Vec<u8>>>) -> bool {
        &&& words.len() > 0
        &&& words.last() is None
        &&& forall|i:int| 0 <= i < words.len() - 1 ==> (#[trigger] words[i]) is Some
    }
}

verus! {
impl CStringArray {
    fn words(&self)->(r:&[Option<Vec<u8>>])
        requires terminated(self.slots()),
        ensures r@==self.slots().drop_last(),
    { vstd::slice::slice_subrange(self.ptrs.as_slice(),0,self.ptrs.len()-1) }
    pub(super) fn with_capacity(capacity: usize) -> (array: Self)
        requires capacity < usize::MAX,
        ensures array.slots() == seq![None], array.terminated(), array@ == Seq::<Vec<u8>>::empty(),
    {
        { let mut ptrs = Vec::with_capacity(capacity + 1); ptrs.push(None); Self { ptrs } }
    }

    fn write(&mut self, index: usize, item: Vec<u8>)
        requires terminated(old(self).slots()), index < old(self).slots().len() - 1,
        ensures final(self).slots() == old(self).slots().update(index as int, Some(item)),
            terminated(final(self).slots()),
    {
        self.ptrs.set(index, Some(item));
        proof! { assert(self.slots().last() == old(self).slots().last()); }
    }

    pub(super) fn push(&mut self, item: Vec<u8>)
        requires old(self).terminated(),
        ensures final(self).slots() == old(self).slots().drop_last().push(Some(item)).push(None),
            final(self).terminated(), final(self)@ == old(self)@.push(item),
    {
        { let index = self.ptrs.len() - 1; self.ptrs.set(index, Some(item)); self.ptrs.push(None); };
        proof! {
            assert(self.slots() =~= old(self).slots().drop_last().push(Some(item)).push(None));
            assert(self.slots().drop_last() =~= old(self).slots().drop_last().push(Some(item)));
            assert(self@ =~= old(self)@.push(item));
        }
    }
}
}

pub(super) struct Command {
    line: CommandLine,
    saw_nul: bool,
    closures: Vec<CallerState>,
}

pub(super) struct CommandLine {
    program: Vec<u8>,
    args: CStringArray,
}

verus! {
    impl Command {
        pub(super) closed spec fn argv(&self) -> Seq<Option<Vec<u8>>> { self.line.args.slots() }
        pub(super) closed spec fn program(&self) -> Seq<u8> { self.line.program@ }
        pub(super) closed spec fn hooks(&self) -> Seq<CallerState> { self.closures@ }
        pub(super) closed spec fn inherits(&self) -> bool { !self.saw_nul }

        fn rejected_word(&self) -> (r: Option<&'static str>)
            ensures if self.saw_nul { r matches Some(message) && message@ == "nul byte found in provided data"@ }
                else { r is None },
        {
            if self.saw_nul { Some("nul byte found in provided data") } else { None }
        }
    }

    pub(super) open spec fn nul_free(bytes: Seq<u8>) -> bool { !bytes.contains(0u8) }
    pub(super) open spec fn caller_hooks(state: CallerState) -> Seq<CallerState> {
        if caller::restore_needed(state) { seq![state] } else { Seq::empty() }
    }
}

verus! {
    pub(crate) open spec fn native_word(bytes:Seq<u8>)->Seq<u8> {
        if nul_free(bytes) { bytes } else { (b"<string-with-nul>")@ }
    }
    // CString storage owns its terminating NUL; logical byte views omit it.
    fn c_string(bytes:&[u8])->(r:Result<Vec<u8>,()>)
        ensures match r { Ok(word)=>nul_free(bytes@) && word@==bytes@, Err(())=>!nul_free(bytes@) },
    {
        if crate::supervised_command::safe_string(bytes) { Ok(copy_word(bytes)) } else { Err(()) }
    }
    pub(crate) fn os2c(bytes:&[u8],saw_nul:&mut bool)->(r:Vec<u8>)
        ensures r@==native_word(bytes@), *final(saw_nul)==(*old(saw_nul) || !nul_free(bytes@)),
    { match c_string(bytes) {
    Ok(word) => word,
    Err(()) => { *saw_nul = true; copy_word(b"<string-with-nul>") },
} }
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
    fn get_program(&self)->(r:&[u8])
        ensures r@==self.program(),
    { self.line.get_program_cstr() }
    fn get_args(&self)->(r:std::slice::Iter<'_,Option<Vec<u8>>>)
        requires terminated(self.argv()), self.argv().len()>=2,
        ensures r.remaining().len()+2==self.argv().len(), r.remaining().map_values(|v:&Option<Vec<u8>>|*v)==self.argv().drop_last().skip(1),
    { vstd::slice::slice_subrange(self.line.args.words(),1,self.line.args.words().len()).iter() }
    fn new(program: &[u8]) -> (command: Self)
        ensures command.program() == native_word(program@),
            command.saw_nul == !nul_free(program@), command.hooks().len() == 0,
            terminated(command.argv()), command.argv().len() == 2,
            command.argv()[0] matches Some(initial) && initial@ == native_word(program@),
    {
        let command = {
    let mut saw_nul = false;
    let program = os2c(program,&mut saw_nul);
    let mut args = CStringArray::with_capacity(1);
    args.push(copy_word(&program));
    Command { line:CommandLine { program,args }, saw_nul, closures:Vec::new() }
};
        proof! { assert(command.argv()[0] matches Some(initial) && initial@ == native_word(program@)); }
        command
    }

    fn set_arg_0(&mut self, arg: &[u8])
        requires terminated(old(self).argv()), old(self).argv().len() > 1,
        ensures final(self).program() == old(self).program(),
            final(self).saw_nul == (old(self).saw_nul || !nul_free(arg@)), terminated(final(self).argv()),
            final(self).hooks() == old(self).hooks(),
            final(self).argv().len() == old(self).argv().len(),
            final(self).argv() == old(self).argv().update(0, final(self).argv()[0]),
            final(self).argv()[0] matches Some(first) && first@ == native_word(arg@),
    {
        { let word = os2c(arg,&mut self.saw_nul); self.line.args.write(0,word); };
    }

    fn arg(&mut self, arg: &[u8])
        requires terminated(old(self).argv()),
        ensures final(self).program() == old(self).program(), terminated(final(self).argv()),
            final(self).saw_nul == (old(self).saw_nul || !nul_free(arg@)),
            final(self).hooks() == old(self).hooks(),
            final(self).argv().len() == old(self).argv().len() + 1,
            final(self).argv().take(old(self).argv().len() - 1) == old(self).argv().drop_last(),
            final(self).argv()[old(self).argv().len() - 1] matches Some(last) && last@ == native_word(arg@),
    {
        { let word = os2c(arg,&mut self.saw_nul); self.line.args.push(word); };
        proof! { assert(self.argv().take(old(self).argv().len() - 1) =~= old(self).argv().drop_last()); }
    }

    fn register(&mut self, f: CallerState)
        ensures final(self).hooks() == old(self).hooks().push(f),
            final(self).program() == old(self).program(), final(self).argv() == old(self).argv(),
            final(self).saw_nul == old(self).saw_nul,
    {
        self.closures.push(f);
    }

    fn restore(&mut self, state: CallerState)
        ensures final(self).hooks() == old(self).hooks() + caller_hooks(state),
            final(self).program() == old(self).program(), final(self).argv() == old(self).argv(),
            final(self).saw_nul == old(self).saw_nul,
    {
        if let Some(hook) = restore_hook(state) { self.register(hook); };
        proof { assert(self.hooks() =~= old(self).hooks() + caller_hooks(state)); }
    }

    // The static command has inherited streams and only caller-state hooks.
    pub(super) fn release(self) -> (word:Vec<u8>)
        requires self.inherits(),
        ensures word@==self.program(),
    {
        copy_word(self.get_program())
    }
}

impl CommandLine {
    pub(super) closed spec fn program(&self) -> Seq<u8> { self.program@ }

    pub(super) closed spec fn argv(&self) -> Seq<Seq<u8>> {
        self.args.slots().drop_last().map_values(|word:Option<Vec<u8>>| word.unwrap()@)
    }

    pub(super) closed spec fn readable(&self) -> bool { terminated(self.args.slots()) }

    pub(super) open spec fn live(&self) -> bool {
        &&& self.readable()
        &&& crate::execvp::live_arguments(self.program(),self.argv())
    }

    pub(super) fn get_program_cstr(&self) -> (r:&[u8])
        ensures r@ == self.program(),
    { self.program.as_slice() }

    fn get_argv(&self) -> (r:&CStringArray)
        ensures *r == self.args,
    { &self.args }

    pub(super) fn read_argv(&self) -> (words:Vec<Vec<u8>>)
        requires self.readable(),
        ensures words@.map_values(|word:Vec<u8>| word@) == self.argv(),
    {
        let pointers = &self.get_argv().ptrs;
        let words = pinned_args(pointers.len() - 1,pointers);
        proof {
            assert(words.len() == pointers.len() - 1) by {
                if words.len() < pointers.len() - 1 {
                    assert(pointers@[words.len() as int] is Some);
                }
            }
            assert(words@.map_values(|word:Vec<u8>| word@) =~= self.argv());
        }
        words
    }

}

    pub(super) closed spec fn kernel_words(command: &Command, first: Seq<u8>, tail: Seq<Vec<u8>>) -> bool {
        &&& terminated(command.argv())
        &&& command.argv().len() == tail.len() + 2
        &&& command.argv()[0] matches Some(word) && word@ == first
        &&& forall|i: int| 0 <= i < tail.len() ==>
            ((#[trigger] command.argv()[i + 1]) matches Some(word) && word@ == tail[i]@)
    }
}

pub(super) use materialization::prepare;

// Interpret the C array that the native runtime hands to execve. The count
// here is the proven extent up to the sole null pointer.
#[verus_spec(operands =>
    requires kernel_words(command, first@, tail@),
    ensures operands.0@ == command.program(),
        operands.1@.map_values(|word: Vec<u8>| word@) == seq![first@] + tail@.map_values(|word: Vec<u8>| word@),
)]
pub(super) fn exec_arguments(
    command: &Command,
    first: Ghost<Seq<u8>>,
    tail: Ghost<Seq<Vec<u8>>>,
) -> (&[u8], Vec<Vec<u8>>) {
    let program = command.line.get_program_cstr();
    let words = command.line.read_argv();
    proof! {
        let pointers = command.argv();
        let expected = seq![first@] + tail@.map_values(|word: Vec<u8>| word@);
        let native = command.line.argv();
        assert(native.len() == pointers.len() - 1);
        assert forall|i: int| 0 <= i < native.len() implies
            #[trigger] native[i] == expected[i] by {
            assert(pointers.drop_last()[i] == pointers[i]);
            if i == 0 {
                assert(pointers[0] matches Some(word) && word@ == first@);
            } else {
                assert(0 <= i - 1 < tail@.len());
                assert(command.argv()[(i - 1) + 1] matches Some(word) && word@ == tail@[i - 1]@);
                assert(pointers[i] == command.argv()[(i - 1) + 1]);
            }
        }
        assert(native =~= expected);
    }
    (program, words)
}

#[verus_verify]
#[path = "command_materialization.rs"]
pub(crate) mod materialization;
