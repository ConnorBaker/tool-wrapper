//! Exercise the public launcher macro and its constructor in a real process.

use std::process::ExitCode;
use std::{fmt, io};
use tool_wrapper::{process::caller_state, wrap_tool};

#[derive(Debug)]
struct AdapterError;

impl fmt::Display for AdapterError {
    #[expect(
        clippy::print_in_format_impl,
        reason = "exercise an independent stderr write from Display"
    )]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        eprintln!("adapter formatter effect");
        f.write_str("injected adapter error")
    }
}

impl std::error::Error for AdapterError {}

fn main() -> ExitCode {
    wrap_tool!(launcher => |tool| {
        assert_eq!(tool.argv0(), "launcher-fixture");
        assert_eq!(tool.launcher_options(), [b"--private".to_vec()]);
        assert_eq!(tool.name(), "my-tool");
        assert!(tool.installed_path().is_absolute());
        assert_eq!(tool.vendor(), tool.installed_path().with_file_name(".my-tool-wrapped"));
        match tool.args.as_slice() {
            [word] if word == b"error" => Err(io::Error::other("injected adapter error")),
            [word] if word == b"effect" => Err(io::Error::other(AdapterError)),
            [word] if word == &[0xff] => Ok(-257),
            [word] if word == b"capture" => Ok(i32::from(caller_state().closed_stdio[0])),
            _ => panic!("unexpected launcher arguments"),
        }
    })
}
