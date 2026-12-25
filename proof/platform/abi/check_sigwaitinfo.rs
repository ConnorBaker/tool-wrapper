//! Exercise the supervisor's Linux signal receipt adapter against its C ABI.
#[kani::proof]
#[kani::unwind(13)]
fn signal_receipt_matches_linux_abi() {
    tool_wrapper::process::sigwaitinfo_proof::check();
}
fn main() {}
