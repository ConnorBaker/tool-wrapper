//! Build and replace a process image through the Unix Command implementation.

use super::{CallerState, command_words, entry, invocation};
use crate::files::InputFiles;
use std::borrow::Cow;
use std::ffi::OsStr;
use std::io::{self, Write};
use std::os::unix::{ffi::OsStrExt, process::CommandExt};
use std::path::Path;
use std::process::Command;

impl entry::Executable for Command {}

impl command_words::Image for Command {
    type Inputs = InputFiles;

    fn create(program: &[u8]) -> Self {
        Command::new(OsStr::from_bytes(program))
    }

    fn arg0(&mut self, word: &[u8]) {
        CommandExt::arg0(self, OsStr::from_bytes(word));
    }

    fn restore(&mut self, state: CallerState) {
        state.restore(self);
    }

    fn inherit(&mut self, inputs: &InputFiles) {
        inputs.attach(self);
    }

    fn argument(&mut self, word: &[u8]) {
        self.arg(OsStr::from_bytes(word));
    }
}

pub(super) fn launch_failed(name: &OsStr, program: &OsStr, error: &io::Error) {
    let _ = writeln!(
        io::stderr().lock(),
        "{} wrapper: error: exec {}: {error}",
        name.to_string_lossy(),
        Path::new(program).display()
    );
}

pub(super) struct LinuxExec<'a>(pub(super) Cow<'a, OsStr>);

impl entry::Exec for LinuxExec<'_> {
    fn exec(&mut self, command: &mut Command) -> io::Error {
        command.exec()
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
        launch_failed(&self.0, OsStr::from_bytes(&program), &error);
    }
}
