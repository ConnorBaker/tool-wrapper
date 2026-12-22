//! Select deterministic `ar` mode in argv or a nested GNU response file.

use std::mem;
use std::process::ExitCode;
use tool_wrapper::{
    response::{Edit, Gnu, Limits, walk},
    wrap_tool,
};

fn main() -> ExitCode {
    wrap_tool!(Some("ar"), |tool| {
        let mut operation = true;
        let result = walk(&tool.args, Gnu, Limits::default(), |word| {
            // Select deterministic mode for the demonstration's operation.
            Ok(if mem::take(&mut operation) && word == b"crU" {
                Edit::replace(b"crD".to_vec())
            } else {
                Edit::Keep
            })
        })
        .map_err(tool_wrapper::response::Error::into_io_error)?;
        Ok(tool.exec(tool.command_prepared(result.continue_value().flatten())))
    })
}
