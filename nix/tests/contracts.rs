//! Exercise process and file contracts in isolated wrapper processes.

use std::fs::File;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::process::{Command, ExitCode, Stdio};
use tool_wrapper::{
    artifact::Artifact,
    files::InputFiles,
    process::{PreparedArgs, RunOutcome, Tool, caller_state, exit_status},
    wrap_tool,
};

fn main() -> ExitCode {
    wrap_tool!(None, |tool| {
        let mut args = std::env::args_os().skip(1);
        let Some(mode) = args.next() else {
            return closed_stderr(tool);
        };
        let path = args.next().unwrap();
        match mode.as_bytes() {
            b"missing-exec" => Ok(tool.exec(Command::new(path))),
            b"missing-run" => Ok(exit_status(tool.run(Command::new(path), None)?)),
            b"allocate" => {
                let file = File::open(path)?;
                let size = file.metadata()?.len();
                let mut artifact = Artifact::File { file: &file, size };
                assert_eq!(
                    artifact.read(0, size).unwrap_err().kind(),
                    io::ErrorKind::OutOfMemory
                );
                let error = artifact
                    .rewrite(|_| panic!("called editor without reading the file"))
                    .unwrap_err();
                assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
                Ok(0)
            }
            mode => {
                let mut command = Command::new(path);
                command.args(args);
                match mode {
                    b"stdin" => {
                        command.stdin(Stdio::piped());
                        match Tool::run_command(command, None)? {
                            RunOutcome::Exited(status) => Ok(exit_status(status)),
                            RunOutcome::LaunchFailed(error) => Err(error),
                        }
                    }
                    b"stdout" | b"stderr" => {
                        if mode == b"stdout" {
                            command.stdout(Stdio::piped());
                        } else {
                            command.stderr(Stdio::piped());
                        }
                        let Err(error) = Tool::run_command(command, None) else {
                            panic!("expected rejection of an implicit output pipe");
                        };
                        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
                        use rustix::process::{WaitOptions, waitpid};
                        assert_eq!(
                            waitpid(None, WaitOptions::NOHANG).unwrap_err(),
                            rustix::io::Errno::CHILD
                        );
                        Ok(0)
                    }
                    _ => panic!("unknown test mode"),
                }
            }
        }
    })
}

fn closed_stderr(tool: Tool) -> io::Result<i32> {
    assert!(caller_state().closed_stdio[2]);
    let flags = |fd| {
        // SAFETY: F_GETFD only queries the descriptor and accepts a closed one.
        unsafe { libc::fcntl(fd, libc::F_GETFD) }
    };
    assert!(flags(2) >= 0);

    let mut files = InputFiles::default();
    let path = files.stage(c"failed-exec-test", b"staged contents")?;
    let fd = std::path::Path::new(std::ffi::OsStr::from_bytes(&path))
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .parse()
        .unwrap();
    let mut tool = tool.with_prepared_args(Some(PreparedArgs::new(vec![path], files)));
    tool.set_vendor(tool.installed_path().join("absent"));
    assert_eq!(tool.forward(), 127);
    assert_eq!(flags(2), -1);
    assert_eq!(flags(fd), libc::FD_CLOEXEC);
    Ok(0)
}
