//! Contract for the ordinary static Linux startup handoff.

use crate::inheritance::DescriptorTable;
use crate::native_invocation::{Errno, Linux, exec_frame, libc, pipe_attempt};
use vstd::prelude::*;

#[verus_verify]
#[path = "initializer_table.rs"]
mod initializer_table;

pub(super) use initializer_table::WORD;

verus! {
    pub(super) open spec fn startup_stdio(entry: DescriptorTable, runtime: DescriptorTable) -> bool {
        forall|fd: u32| fd < 3 && entry.contains_key(fd) ==> #[trigger] runtime.contains_key(fd)
            && runtime[fd].description == entry[fd].description && !runtime[fd].close_on_exec
    }

    pub(super) open spec fn repairs(entry: DescriptorTable, runtime: DescriptorTable) -> bool {
        &&& forall|fd: u32| #[trigger] entry.contains_key(fd) ==>
            runtime.contains_key(fd) && runtime[fd] == entry[fd]
        &&& forall|fd: u32| #[trigger] runtime.contains_key(fd) && !entry.contains_key(fd) ==>
            fd < 3 && !runtime[fd].close_on_exec
    }

    // Completion happens after capture and before the wrapper uses the
    // saved arguments. Ordinary startup has no other namespace effects
    // observable by the wrapper proof.
    pub(super) open spec fn runtime_ready<R:Linux>(before:&R, after:&R, argc:isize, argv:usize) -> bool {
        &&& exec_frame(before)==exec_frame(after)
        &&& before.installed()==after.installed()
        &&& !(after.errno_state() is Pending)
        &&& startup_stdio(before.image().0,after.image().0)
        &&& repairs(before.image().0,after.image().0)
        &&& pipe_attempt(before,after,libc::SIG_IGN,true)
        &&& after.image().1 == libc::SIG_IGN
        &&& after.startup().arguments == Some((argc,argv))
        &&& !after.startup().broken_pipe_used
    }
}
