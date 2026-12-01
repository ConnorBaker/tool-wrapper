//! Supervise an adjacent executable and propagate its termination status.

use std::process::ExitCode;
use tool_wrapper::wrap_tool;

fn main() -> ExitCode {
    wrap_tool!(None, |tool| tool.supervise())
}
