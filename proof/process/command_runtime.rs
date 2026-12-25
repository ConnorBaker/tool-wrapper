//! Byte and hook observations of the packaged command under the Unix Command contract.

use std::process::Command as StdCommand;
use vstd::prelude::*;

use crate::caller::CallerState;
use crate::std_command as words;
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
    pub(super) command: StdCommand,
}

verus! {
pub(super) open spec fn nul_free(bytes: Seq<u8>) -> bool { !bytes.contains(0u8) }

impl CommandLine {
    #[verifier::prophetic]
    pub(super) open spec fn restores(&self,state:CallerState) -> bool {
        crate::caller_hook::installed(&self.command,state)
    }
    pub(super) open spec fn pgroup(&self) -> Option<i32> { words::process_group(&self.command) }
    pub(super) open spec fn program(&self) -> Seq<u8> { words::program(&self.command) }
    pub(super) open spec fn first(&self) -> Seq<u8> { words::first(&self.command) }
    pub(super) open spec fn tail(&self) -> Seq<Seq<u8>> { words::tail(&self.command) }
    pub(super) open spec fn rejects(&self) -> bool { words::rejected(&self.command) }
    pub(super) open spec fn readable(&self) -> bool { words::readable(&self.command) }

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
