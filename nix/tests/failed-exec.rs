//! Verify subprocess state after a failed exec.

use std::os::unix::ffi::OsStrExt;
use std::process::ExitCode;
use tool_wrapper::{
    files::InputFiles,
    process::{PreparedArgs, caller_state},
    wrap_tool,
};

fn main() -> ExitCode {
    wrap_tool!(None, |tool| {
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
    })
}
