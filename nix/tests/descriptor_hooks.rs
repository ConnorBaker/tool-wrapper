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
        // SAFETY: files owns this registered slot until the Tool below is dropped.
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
    tool = tool.with_prepared_args(Some(PreparedArgs::new(Vec::new(), files)));
    tool.set_vendor(missing.to_owned());
    let mut command = tool.command(&[]);
    let error = command.exec();
    drop(command);
    print!("exec {}", error.raw_os_error().unwrap());
    for slot in slots {
        // SAFETY: tool still owns every registered slot in this single-threaded process.
        let retained = unsafe { BorrowedFd::borrow_raw(slot) };
        print!(" {}", rustix::io::fcntl_getfd(retained)?.bits());
    }
    println!();
    Ok(0)
}
