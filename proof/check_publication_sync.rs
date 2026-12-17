//! Link the libc ABI model for staged and parent output sync.

#[kani::proof]
#[kani::unwind(8)]
fn publication_sync_preserves_descriptor_and_terminal_reply() {
    tool_wrapper::output::check_publication_sync();
}

fn main() {}
