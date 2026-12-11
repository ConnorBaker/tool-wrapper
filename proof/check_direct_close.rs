//! Link only the ABI model for the direct output close boundary.

#[kani::proof]
fn direct_close_consumes_one_slot_and_preserves_errno() {
    tool_wrapper::files::direct_close_proof::check();
}

fn main() {}
