//! Select deterministic `ar` mode in argv or a nested GNU response file.

use std::mem;
use std::process::ExitCode;
use tool_wrapper::{
    response::{Edit, Gnu, Limits, rewrite},
    wrap_tool,
};

fn main() -> ExitCode {
    wrap_tool!(Some("ar"), |tool| {
        let mut operation = true;
        let rewritten = rewrite(&tool.args, Gnu, Limits::default(), |word, _| {
            // Select deterministic mode for the demonstration's operation.
            Ok(if mem::take(&mut operation) && word == b"crU" {
                Edit::Replace(b"crD".to_vec())
            } else {
                Edit::Keep
            })
        })
        .map_err(tool_wrapper::response::Error::into_io_error)?;
        Ok(tool.with_prepared_args(rewritten).forward())
    })
}
