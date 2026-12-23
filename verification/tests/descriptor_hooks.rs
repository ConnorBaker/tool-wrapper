//! Observe the production pre-exec hook in the same process after exec fails.

use std::io::{self, Seek, SeekFrom};
use std::os::fd::{AsRawFd, BorrowedFd};
use std::os::unix::process::CommandExt;
use std::path::Path;
use tool_wrapper::files::InputFiles;
use tool_wrapper::process::{PreparedArgs, Tool};

pub(super) fn probe(mut tool: Tool, missing: &Path) -> io::Result<i32> {
    let mut files = InputFiles::default();
    let mut slots = Vec::new();
    for name in [c"hook-a", c"hook-b", c"hook-c"] {
        let (path, mut writer) = match files.reserve(name) {
            Ok(pair) => pair,
            Err(error) => {
                println!(
                    "reserve {:?} {}",
                    error.operation,
                    error.source.raw_os_error().unwrap()
                );
                return Ok(0);
            }
        };
        let slot: i32 = std::str::from_utf8(&path)
            .unwrap()
            .strip_prefix("/proc/self/fd/")
            .unwrap()
            .parse()
            .unwrap();
        assert!(slot >= 3 && slot != writer.as_raw_fd());
        // SAFETY: files owns this registered slot until it transfers them to the command below.
        let retained = unsafe { BorrowedFd::borrow_raw(slot) };
        assert_eq!(
            rustix::io::fcntl_getfd(&writer)?,
            rustix::io::FdFlags::CLOEXEC
        );
        assert_eq!(
            rustix::io::fcntl_getfd(retained)?,
            rustix::io::FdFlags::CLOEXEC
        );
        writer.seek(SeekFrom::Start(19))?;
        assert_eq!(rustix::fs::tell(retained)?, 19);
        slots.push(slot);
    }
    tool.set_vendor(missing.to_owned());
    let mut command = tool.command_prepared(Some(PreparedArgs::new(Vec::new(), files)));
    let error = command.exec();
    let mut inherited = 0;
    for (i, &slot) in slots.iter().enumerate() {
        // SAFETY: The returning command still owns each registered descriptor.
        let file = unsafe { BorrowedFd::borrow_raw(slot) };
        if rustix::io::fcntl_getfd(file)?.is_empty() {
            inherited |= 1 << i;
        }
    }
    drop(command);
    print!("exec {} {inherited}", error.raw_os_error().unwrap());
    for slot in slots {
        // SAFETY: F_GETFD reports a closed slot as EBADF.
        assert_eq!(unsafe { libc::fcntl(slot, libc::F_GETFD) }, -1);
        assert_eq!(io::Error::last_os_error().raw_os_error(), Some(libc::EBADF));
    }
    println!();
    Ok(0)
}
