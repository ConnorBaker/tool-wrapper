//! Pass anonymous staged contents to `cat` without creating a named input file.

use std::process::ExitCode;
use tool_wrapper::{files::InputFiles, process::PreparedArgs, wrap_tool};

fn main() -> ExitCode {
    wrap_tool!(Some("cat"), |tool| {
        let mut inputs = InputFiles::default();
        let path = inputs
            .stage(c"example-input", b"staged contents\n")
            .map_err(|e| e.source)?;
        let mut args = tool.args.clone();
        args.push(path);
        let command = tool.command_prepared(Some(PreparedArgs::new(args, inputs)));
        tool.run_then(command, None, || Ok(()))
    })
}
