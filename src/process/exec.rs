//! Build and replace a process image through the Unix Command implementation.

use super::{entry, invocation};
use crate::diagnostic;
use std::ffi::OsStr;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

impl entry::Executable for Command {}

pub(super) fn launch_failed(name: &OsStr, program: &OsStr, error: &io::Error) {
    diagnostic::stderr(diagnostic::Line::Exec(name, program, error));
}

pub(super) struct LinuxExec<'a>(pub(super) &'a OsStr);

impl entry::Exec for LinuxExec<'_> {
    fn exec(&mut self, command: &mut Command) -> io::Error {
        entry::unix_exec(command)
    }
}

impl entry::ExecFailure for LinuxExec<'_> {
    type Error = io::Error;
    type Command = Command;

    fn release(&mut self, command: Command) -> Vec<u8> {
        let program = command.get_program().as_bytes().to_vec();
        drop(command); // Restore the descriptors owned by this command's hook.
        program
    }

    fn protect_diagnostic(&mut self) -> bool {
        // Exec can reset SIGPIPE. Protect the write to a disconnected stderr.
        invocation::ignore_sigpipe().is_ok()
    }

    fn report(&mut self, program: Vec<u8>, error: io::Error) {
        launch_failed(self.0, OsStr::from_bytes(&program), &error);
    }
}
