//! Byte-preserving artifact edits and optional Linux executable wrapping.

// Cargo also passes library dependencies to the shim and examples.
#![deny(unused_crate_dependencies)]

#[macro_use]
mod proof_macros;

pub mod archive;
pub mod artifact;
mod byte_edits;
mod bytes;
mod decimal;
#[cfg(feature = "wrapper")]
mod diagnostic;
pub use byte_edits::ByteEdits;
mod file_bytes;
mod file_identity;
#[cfg(feature = "wrapper")]
pub mod files;
#[cfg(feature = "wrapper")]
#[path = "files/inheritance.rs"]
mod inheritance;
#[cfg(feature = "wrapper")]
#[path = "files/open.rs"]
mod installed_open;
mod invoke;
pub mod nix_store;
#[cfg(feature = "publish")]
pub mod output;
pub mod path_prefix_map;
#[cfg(feature = "wrapper")]
pub mod process;
pub mod quoting;
#[cfg(feature = "wrapper")]
#[path = "files/read_budget.rs"]
mod read_budget;
#[cfg(feature = "wrapper")]
#[path = "files/regular_file.rs"]
mod regular_file;
#[cfg(feature = "wrapper")]
pub mod response;
#[cfg(feature = "wrapper")]
pub mod scratch;
#[cfg(feature = "wrapper")]
#[path = "files/staged.rs"]
mod staged;
#[cfg(feature = "wrapper")]
mod unix_path;

/// Run an adapter as a standalone CLI shim, preserving the caller's process state.
///
/// Pass `Some("tool")` to select the neighboring `.tool-wrapped` executable or
/// `None` to derive the name from the installed shim. Use
/// `wrap_tool!(launcher => adapter)` to accept private options starting with
/// `--` and then the absolute launcher path before the caller's arguments.
/// Use this macro once in the binary. Applications that only edit artifacts
/// never install the pre-main hook.
#[cfg(feature = "wrapper")]
#[macro_export]
macro_rules! wrap_tool {
    (launcher => $adapt:expr $(,)?) => {
        $crate::wrap_tool!(@invoke $crate::process::Invocation::Launcher, $adapt)
    };
    ($name:expr, $adapt:expr $(,)?) => {
        $crate::wrap_tool!(@invoke $crate::process::Invocation::Standalone($name), $adapt)
    };
    (@invoke $invocation:expr, $adapt:expr) => {
        $crate::wrap_tool!(@initialize $crate::process::wrapper_main($invocation, $adapt))
    };
    (@initialize $main:expr) => {{
        // Rust fills closed stdio descriptors and sets SIGPIPE before main.
        #[used]
        #[unsafe(link_section = ".init_array")]
        static SAVE_INVOCATION: extern "C" fn() = $crate::process::save_invocation;
        $main
    }};
}

#[cfg(all(kani, feature = "wrapper"))]
#[path = "../proof/platform/rustix_retry.rs"]
mod rustix_retry;
#[cfg(test)]
mod tests;
