//! Byte and hook observations of the packaged command under the Unix Command contract.

use std::process::Command as StdCommand;
use vstd::prelude::*;

use crate::caller::CallerState;
use crate::exec_runtime::copy_word;
use crate::std_command as words;
use crate::supervised_command::safe_string;
use std::os::unix::ffi::OsStrExt;
pub(crate) use words::stored as native_word;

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

pub(super) struct CommandLine {
    command: StdCommand,
}

verus! {
    pub(super) open spec fn nul_free(bytes: Seq<u8>) -> bool { !bytes.contains(0u8) }

}

verus! {
    // CString storage owns its terminating NUL; logical byte views omit it.
    fn c_string(bytes:&[u8])->(r:Result<Vec<u8>,()>)
        ensures match r { Ok(word)=>nul_free(bytes@) && word@==bytes@, Err(())=>!nul_free(bytes@) },
    {
        if safe_string(bytes) { Ok(copy_word(bytes)) } else { Err(()) }
    }
    pub(crate) fn os2c(bytes:&[u8],saw_nul:&mut bool)->(r:Vec<u8>)
        ensures r@==native_word(bytes@), *final(saw_nul)==(*old(saw_nul) || !nul_free(bytes@)),
    { match c_string(bytes) {
    Ok(word) => word,
    Err(()) => { *saw_nul = true; copy_word(b"<string-with-nul>") },
} }
}

verus! {
impl CommandLine {
    #[verifier::prophetic]
    pub(super) closed spec fn restores(&self,state:CallerState) -> bool {
        crate::caller_hook::installed(&self.command,state)
    }
    pub(super) closed spec fn pgroup(&self) -> Option<i32> { words::process_group(&self.command) }
    pub(super) closed spec fn program(&self) -> Seq<u8> { words::program(&self.command) }
    pub(super) closed spec fn first(&self) -> Seq<u8> { words::first(&self.command) }
    pub(super) closed spec fn tail(&self) -> Seq<Seq<u8>> { words::tail(&self.command) }
    pub(super) closed spec fn rejects(&self) -> bool { words::rejected(&self.command) }
    pub(super) closed spec fn readable(&self) -> bool { words::readable(&self.command) }

    pub(super) open spec fn argv(&self) -> Seq<Seq<u8>> {
        seq![self.first()] + self.tail()
    }

    pub(super) open spec fn live(&self) -> bool {
        self.readable() && !self.rejects() && crate::execvp::live_arguments(self.program(), self.argv())
    }

    pub(super) fn configure(&mut self, group:crate::group::Group)
        ensures final(self).pgroup() == Some(group.configured()),
            final(self).program() == old(self).program(), final(self).argv() == old(self).argv(),
            final(self).rejects() == old(self).rejects(), final(self).readable() == old(self).readable(),
    {
        crate::group::configure(&mut self.command,group);
    }

    pub(super) fn get_program_cstr(&self) -> (r: &[u8])
        ensures r@ == self.program(),
    {
        self.command.get_program().as_bytes()
    }
}
}

use crate::{
    caller, command_words, native_pipes::Command, public_producer::tool_image, staged::InputFiles,
    tool::Tool,
};
use vstd::std_specs::iter::IteratorSpec;

verus! {
impl Tool {
    // The Unix builder's output goes straight to the fork or overlay model.
    pub(crate) fn assemble<'a>(&self, state:CallerState, capture:Ghost<u8>, identity:Ghost<int>,
        inputs:InputFiles, args:impl Iterator<Item=&'a [u8]>) -> (r:Command)
        requires caller::decodes(capture@,state), args.obeys_prophetic_iter_laws(), args.decrease() is Some,
        ensures args.produces().all(|p|p), r.line.restores(state),
            tool_image(self,inputs.0@,args.remaining().map_values(|w:&[u8]| w@),capture@,identity@,&r),
            crate::supervised_command::admissible_native(&r),
    {
        let vendor = self.vendor().as_os_str().as_bytes();
        let first = self.argv0().as_bytes();
        let mut captured = (None,false);
        let command = command_words::command(vendor,first,args,state,inputs.0,&mut captured);
        let restore = if caller::needs_restore(state) { Some(state) } else { None };
        let built = Command::from_tool(CommandLine { command },captured.1,restore,captured.0,identity);
        proof {
            crate::supervised_command::tool_admissible(&built,vendor@,first@,
                args.remaining().map_values(|w:&[u8]| w@),state);
        }
        built
    }

    pub(crate) fn assemble_slice(&self, state:CallerState, capture:Ghost<u8>, identity:Ghost<int>,
        inputs:InputFiles, args:&[Vec<u8>]) -> (r:Command)
        requires caller::decodes(capture@,state),
        ensures r.line.restores(state), crate::supervised_command::admissible_native(&r),
            tool_image(self,inputs.0@,args@.map_values(|w:Vec<u8>| w@),capture@,identity@,&r),
    {
        let words = command_words::borrowed(args);
        let r = self.assemble(state,capture,identity,inputs,words);
        proof { assert(words.remaining().map_values(|w:&[u8]| w@) =~= args@.map_values(|w:Vec<u8>| w@)); }
        r
    }
}
}
