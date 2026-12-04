//! Stage, normalize, and publish an archive copied by `cp`.

use std::ffi::OsStr;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::process::ExitCode;
use tool_wrapper::{artifact::normalize_archive_metadata, output::PublishOutcome, wrap_tool};

fn main() -> ExitCode {
    wrap_tool!(Some("cp"), |tool| {
        if let [input, output] = tool.args.as_slice()
            && !input.starts_with(b"-")
            && !output.starts_with(b"-")
        {
            let output = Path::new(OsStr::from_bytes(output));
            match tool.publish_output(
                output,
                |staged| Ok(tool.command_from([input.as_slice(), staged.as_os_str().as_bytes()])),
                normalize_archive_metadata,
            ) {
                Ok(PublishOutcome::PublishedDurably) => Ok(0),
                Ok(PublishOutcome::ProducerReturned(report)) => report.into_cli_status(),
                Err(e) => Err(io::Error::other(e)),
            }
        } else {
            Ok(tool.forward())
        }
    })
}
