//! Run the public artifact read against a fallible allocator.

use tool_wrapper::artifact::elf_allocation_proof;

#[kani::proof]
#[kani::unwind(3)]
fn elf_allocation_failure_stops_before_positioned_read() {
    elf_allocation_proof::check();
}

fn main() {}
