use super::{Arguments, CallerState, Tool, caller, command_words, exec::LinuxExec};
use crate::files::InputFiles;
use command_words::{LaunchError, LaunchSource, LauncherArgs};
use libc::SIGPIPE;
use std::borrow::Cow;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, Write};
use std::mem::MaybeUninit;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicU8, Ordering};

static INVOCATION: AtomicU8 = AtomicU8::new(caller::INITIAL_INVOCATION);

const _: () = {
    use caller::abi;

    assert!(libc::EINTR == abi::EINTR);
    assert!(libc::EBADF == abi::EBADF);
    assert!(libc::EPIPE == abi::EPIPE);
    assert!(libc::F_GETFD == abi::F_GETFD);
    assert!(libc::F_SETFD == abi::F_SETFD);
    assert!(libc::FD_CLOEXEC == abi::FD_CLOEXEC);
    assert!(libc::SIGPIPE == abi::SIGPIPE);
    assert!(libc::SIG_DFL == abi::SIG_DFL);
    assert!(libc::SIG_IGN == abi::SIG_IGN);
    assert!(libc::SIG_ERR == abi::SIG_ERR);
};

#[doc(hidden)]
pub extern "C" fn save_invocation() {
    caller::capture(&mut StartupQueries, libc::SIG_IGN);
}

struct StartupQueries;

impl caller::Capture for StartupQueries {
    fn query(&mut self, probe: caller::Probe) -> caller::Reading {
        let mut handler = 0;
        let result = match probe {
            caller::Probe::Flags(fd) => descriptor_flags(fd),
            caller::Probe::Pipe => {
                let mut action = MaybeUninit::<libc::sigaction>::uninit();
                // SAFETY: a null input queries the disposition; output is valid writable storage.
                let code =
                    unsafe { libc::sigaction(SIGPIPE, std::ptr::null(), action.as_mut_ptr()) };
                if code == 0 {
                    // SAFETY: a successful query initialized the handler field.
                    handler = unsafe { (*action.as_ptr()).sa_sigaction };
                }
                code
            }
        };
        let errno = if result < 0 {
            // SAFETY: Linux libc returns this thread's initialized errno slot.
            unsafe { *libc::__errno_location() }
        } else {
            0
        };
        caller::Reading {
            result,
            errno,
            handler,
        }
    }

    fn save(&mut self, bits: u8) {
        INVOCATION.store(bits, Ordering::Relaxed);
    }
}

impl CallerState {
    /// Restore absent standard descriptors and an ignored `SIGPIPE` at exec.
    /// Use this for a command that inherits the caller's standard streams.
    /// For each absent standard slot, defer closure until exec. A flag-setting
    /// error other than `EBADF` stops the hook before subsequent effects.
    pub fn restore(self, command: &mut Command) {
        if let Some(hook) = self.restore_hook() {
            // SAFETY: fcntl and signal are async-signal-safe.
            unsafe { command.pre_exec(hook) };
        }
    }

    fn restore_hook(self) -> Option<impl FnMut() -> io::Result<()>> {
        caller::needs_restore(self).then_some(move || caller::restore(&mut Restore, self))
    }

    /// Exercise the same closure that a command registers with pre_exec.
    #[cfg(kani)]
    #[doc(hidden)]
    pub fn check_restore_hook(self) -> Option<io::Result<()>> {
        self.restore_hook().map(|mut hook| hook())
    }
}

struct Restore;

pub(super) fn descriptor_flags(fd: i32) -> i32 {
    descriptor_control(fd, libc::F_GETFD, 0)
}

fn descriptor_control(fd: i32, command: i32, value: i32) -> i32 {
    // The pinned libcs read one variadic word even for F_GETFD.
    #[cfg(target_env = "gnu")]
    let argument = caller::fcntl_word(value) as *mut libc::c_void;
    #[cfg(not(target_env = "gnu"))]
    let argument = caller::fcntl_word(value) as libc::c_ulong;
    // SAFETY: F_GETFD and F_SETFD accept raw slots, including closed ones.
    // Their third word is never dereferenced.
    unsafe { libc::fcntl(fd, command, argument) }
}

// Kani replaces this typed boundary because its C linker does not transmit the
// variadic operand. The native trace checks the actual F_SETFD call.
#[doc(hidden)]
pub fn set_descriptor_flags(fd: u32, flags: libc::c_int) -> libc::c_int {
    descriptor_control(fd as libc::c_int, libc::F_SETFD, flags)
}

impl caller::RestoreIo for Restore {
    type Error = io::Error;

    fn close_on_exec(&mut self, fd: u32) -> io::Result<()> {
        // Keep its binding until exec in case std uses it to report a launch error.
        if set_descriptor_flags(fd, libc::FD_CLOEXEC) == 0 {
            return Ok(());
        }
        // EBADF already satisfies the requested exec state.
        let error = io::Error::last_os_error();
        if caller::closed_slot(error.raw_os_error()) {
            Ok(())
        } else {
            Err(error)
        }
    }

    fn ignore_pipe(&mut self) -> io::Result<()> {
        ignore_sigpipe()
    }
}

pub(super) fn ignore_sigpipe() -> io::Result<()> {
    // SAFETY: SIGPIPE is a valid catchable signal and SIG_IGN a valid action.
    if unsafe { libc::signal(SIGPIPE, libc::SIG_IGN) } == libc::SIG_ERR {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// Report what `wrap_tool!`'s startup hook captured. Without the hook, nothing is reported closed or ignored.
pub fn caller_state() -> CallerState {
    caller::unpack(INVOCATION.load(Ordering::Relaxed))
}

impl Tool {
    fn new(
        executable: &Path,
        name: Option<&'static str>,
        argv0: Option<Vec<u8>>,
        launcher_options: Arguments,
        args: Arguments,
    ) -> io::Result<Self> {
        let names = command_words::tool_names(&executable, name.map(str::as_bytes), argv0)
            .ok_or_else(invalid_name)?;
        Ok(Self {
            name: OsStr::from_bytes(names.name).to_owned(),
            args,
            launcher_options,
            argv0: OsString::from_vec(names.argv0),
            installed: PathBuf::from(OsString::from_vec(names.installed)),
            vendor: PathBuf::from(OsString::from_vec(names.vendor)),
            inputs: InputFiles::default(),
        })
    }
}

#[doc(hidden)]
pub type Invocation = command_words::Mode<&'static str>;

#[doc(hidden)]
pub fn wrapper_main(
    invocation: Invocation,
    wrapper: impl FnOnce(Tool) -> io::Result<i32>,
) -> ExitCode {
    let mut startup = Startup {
        invocation,
        launcher: None,
    };
    ExitCode::from(super::entry::run(&mut startup, wrapper))
}

// The packaged pass-through has a fixed adapter, so its startup and overlay
// can be checked together against the original process arguments.
#[doc(hidden)]
pub fn forward_main() -> ExitCode {
    let words = command_words::capture(original_arguments());
    let path = executable();
    let plan = match command_words::forward_plan(words, path, &mut ForwardDiagnostic) {
        Ok(plan) => plan,
        Err(code) => return ExitCode::from(code),
    };
    let (program, argv0, arguments) = plan.command_arguments();
    let image = command_words::command_slice(
        program,
        argv0,
        caller_state(),
        &InputFiles::default(),
        arguments,
    );
    let mut io = LinuxExec(Cow::Owned(OsString::from_vec(plan.name)));
    ExitCode::from(super::entry::overlay(&mut io, image) as u8)
}

struct ForwardDiagnostic;

impl command_words::ForwardDiagnostic<io::Error> for ForwardDiagnostic {
    type Failure = u8;

    fn startup_failed(&mut self, error: Option<io::Error>) -> u8 {
        report_startup(OsStr::new("tool"), &error.unwrap_or_else(invalid_name));
        1
    }
}

fn executable() -> io::Result<PathBuf> {
    fs::read_link("/proc/self/exe")
}

fn invalid_name() -> io::Error {
    io::Error::other("invalid installed wrapper name")
}

fn report_startup(label: &OsStr, error: &io::Error) {
    let _ = writeln!(
        io::stderr().lock(),
        "{} wrapper: error: {error}",
        label.to_string_lossy()
    );
}

impl<P: AsRef<Path>> command_words::Location for P {
    fn directory(&self) -> &[u8] {
        let executable = self.as_ref();
        executable
            .file_name()
            .and_then(|_| executable.parent())
            .unwrap_or(executable)
            .as_os_str()
            .as_bytes()
    }

    fn basename(&self) -> Option<&[u8]> {
        self.as_ref().file_name().map(OsStrExt::as_bytes)
    }
}

struct Startup {
    invocation: Invocation,
    // Retain the original executable path for diagnostics after a launcher
    // resolves, including when building the Tool from that launch fails.
    launcher: Option<PathBuf>,
}

struct ProcessExecutable;

impl LaunchSource for ProcessExecutable {
    type Path = PathBuf;
    type Error = io::Error;

    fn executable(&mut self) -> io::Result<PathBuf> {
        executable()
    }

    fn path(word: Vec<u8>) -> PathBuf {
        PathBuf::from(OsString::from_vec(word))
    }
}

impl<C: FnOnce(Tool) -> io::Result<i32>> super::entry::Startup<C> for Startup {
    type Launch = (Option<Vec<u8>>, LauncherArgs<PathBuf>);
    type Tool = Tool;
    type Error = io::Error;

    fn resolve(&mut self) -> io::Result<Self::Launch> {
        let (argv0, args) = command_words::capture(original_arguments());
        resolve_launch(self.invocation, args).map(|launch| (argv0, launch))
    }

    fn prepare(&mut self, (argv0, launch): Self::Launch) -> io::Result<Tool> {
        let tool = Tool::new(
            &launch.path,
            self.invocation.name(),
            argv0,
            launch.options,
            launch.arguments,
        );
        command_words::remember_launcher(self.invocation, &mut self.launcher, launch.path);
        tool
    }

    fn invoke(&mut self, wrapper: C, tool: Tool) -> io::Result<i32> {
        wrapper(tool)
    }

    fn report(&mut self, error: io::Error) {
        let mode = match self.invocation {
            Invocation::Standalone(name) => {
                command_words::Mode::Standalone(name.map(str::as_bytes))
            }
            Invocation::Launcher => command_words::Mode::Launcher,
        };
        let label = command_words::diagnostic_label(mode, self.launcher.as_ref());
        report_startup(OsStr::from_bytes(label), &error);
    }
}

pub(super) struct Original(env::ArgsOs);

fn original_arguments() -> Original {
    Original(env::args_os())
}

impl Iterator for Original {
    type Item = Vec<u8>;

    fn next(&mut self) -> Option<Vec<u8>> {
        self.0.next().map(OsString::into_vec)
    }
}

impl command_words::UnixName for PathBuf {
    fn has_name(path: &[u8]) -> bool {
        Path::new(OsStr::from_bytes(path)).file_name().is_some()
    }
}

fn resolve_launch(invocation: Invocation, args: Arguments) -> io::Result<LauncherArgs<PathBuf>> {
    command_words::launch(invocation, args, &mut ProcessExecutable).map_err(|error| match error {
        LaunchError::Executable(error) => error,
        LaunchError::LauncherOperand => io::Error::other("expected an absolute launcher path"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::process::PreparedArgs;

    #[test]
    fn command_samples_caller_state_before_argument_conversion() -> io::Result<()> {
        const ISOLATED: &str = "TOOL_WRAPPER_TEST_ARGUMENT_CONVERSION";
        if env::var_os(ISOLATED).is_none() {
            let output = Command::new(env::current_exe()?)
                .args(["--exact", "process::invocation::tests::command_samples_caller_state_before_argument_conversion"])
                .env(ISOLATED, "1")
                .stdin(std::process::Stdio::piped())
                .output()?;
            assert!(output.status.success(), "{output:?}");
            return Ok(());
        }

        struct ResetOnConversion;
        impl IntoIterator for ResetOnConversion {
            type Item = &'static [u8];
            type IntoIter = std::array::IntoIter<Self::Item, 2>;

            fn into_iter(self) -> Self::IntoIter {
                INVOCATION.store(0, Ordering::Relaxed);
                [b"".as_slice(), b"raw\xff"].into_iter()
            }
        }

        let mut tool = Tool::new(
            Path::new("/installed/shim"),
            None,
            None,
            vec![b"--private".to_vec()],
            vec![],
        )?;
        tool.set_vendor(env::current_exe()?);
        INVOCATION.store(1, Ordering::Relaxed);
        let mut command = tool.command_from(ResetOnConversion);
        assert_eq!(
            command.get_args().map(OsStr::as_bytes).collect::<Vec<_>>(),
            [b"".as_slice(), b"raw\xff"]
        );
        assert_eq!(INVOCATION.load(Ordering::Relaxed), 0);
        // SAFETY: the observer queries stdin with async-signal-safe fcntl and
        // returns a fixed errno before the test executable is entered.
        unsafe {
            command.pre_exec(|| {
                let flags = libc::fcntl(0, libc::F_GETFD);
                if flags < 0 {
                    return Err(io::Error::last_os_error());
                }
                let observed = if flags & libc::FD_CLOEXEC != 0 {
                    libc::ECANCELED
                } else {
                    libc::EINVAL
                };
                Err(io::Error::from_raw_os_error(observed))
            });
        }
        assert_eq!(
            command.spawn().unwrap_err().raw_os_error(),
            Some(libc::ECANCELED)
        );
        Ok(())
    }

    #[test]
    fn nul_words_change_the_reported_word_and_prevent_launch() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let missing = directory.path().join("absent");
        let mut tool = Tool::new(&missing, None, None, vec![], vec![])?;
        let marker = b"<string-with-nul>".as_slice();
        let invalid = b"left\0right".as_slice();

        tool.set_vendor(PathBuf::from(OsStr::from_bytes(invalid)));
        let mut wrapped = tool.command_from([b"".as_slice(), marker]);
        assert_eq!(wrapped.get_program().as_bytes(), marker);
        assert!(
            wrapped
                .get_args()
                .map(OsStr::as_bytes)
                .eq([b"".as_slice(), marker])
        );
        let error = wrapped.spawn().unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(error.raw_os_error(), None);

        tool.set_vendor(missing);
        let mut wrapped = tool.command_from([invalid, b""]);
        assert!(wrapped.get_args().map(OsStr::as_bytes).eq([marker, b""]));
        assert_eq!(wrapped.exec().kind(), io::ErrorKind::InvalidInput);

        let mut overwritten = tool.command_from([marker, b""]);
        overwritten.arg0(OsStr::from_bytes(invalid)).arg0("valid");
        assert_eq!(
            overwritten.spawn().unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );

        // Identically displayed literal words and an empty argument permit the
        // attempted lookup of the missing executable.
        assert_eq!(
            tool.command_from([marker, b""]).spawn().unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
        Ok(())
    }

    #[test]
    fn command_images_match_unix_path_and_argument_bytes() {
        let arguments = [b"".as_slice(), b"x\xff", b"with space", b"x\xff"];
        for spelling in [
            b"".as_slice(),
            b"/",
            b"//",
            b".",
            b"..",
            b"./tool",
            b"//non\xff",
            b"/bin//shim/./",
            b"/a/b/..",
            b"/a/./b///shim///.",
            b"private/../shim",
        ] {
            let executable = Path::new(OsStr::from_bytes(spelling));
            for explicit in [
                None,
                Some(""),
                Some("."),
                Some(".."),
                Some("/abs/name"),
                Some("a//b"),
            ] {
                let name = explicit.map(OsStr::new).or_else(|| executable.file_name());
                for caller in [None, Some(b"".as_slice()), Some(b"-altered\xff")] {
                    let tool = Tool::new(
                        executable,
                        explicit,
                        caller.map(<[u8]>::to_vec),
                        vec![b"--private".to_vec()],
                        arguments.iter().map(|w| w.to_vec()).collect(),
                    );
                    let Some(name) = name else {
                        assert!(tool.is_err());
                        continue;
                    };
                    let tool = tool.unwrap();
                    let mut hidden = OsString::from(".");
                    hidden.push(name);
                    hidden.push("-wrapped");
                    assert_eq!(tool.name(), name);
                    assert_eq!(
                        tool.installed_path().as_os_str(),
                        executable.with_file_name(name).as_os_str()
                    );
                    assert_eq!(
                        tool.vendor().as_os_str(),
                        executable.with_file_name(hidden).as_os_str()
                    );
                    assert_eq!(tool.argv0().as_bytes(), caller.unwrap_or(name.as_bytes()));
                    let command = tool.command(&tool.args);
                    assert_eq!(command.get_program(), tool.vendor().as_os_str());
                    assert!(command.get_args().map(OsStrExt::as_bytes).eq(arguments));
                    let command = tool.command_from(arguments.into_iter().rev());
                    assert!(
                        command
                            .get_args()
                            .map(OsStrExt::as_bytes)
                            .eq(arguments.into_iter().rev())
                    );
                }
            }
        }
    }

    #[test]
    fn replacing_arguments_keeps_each_prepared_input_alive() -> io::Result<()> {
        let mut tool = Tool::new(Path::new("/bin/shim"), None, None, Vec::new(), Vec::new())?;
        let mut paths = Vec::new();
        for contents in [b"first".as_slice(), b"second"] {
            let mut inputs = InputFiles::default();
            let word = inputs.stage(c"prepared", contents).map_err(|e| e.source)?;
            paths.push(PathBuf::from(OsStr::from_bytes(&word)));
            tool = tool.with_prepared_args(Some(PreparedArgs::new(vec![word.clone()], inputs)));
            tool = tool.with_prepared_args(None);
            assert_eq!(tool.args, [word]);
        }
        assert_eq!(fs::read(&paths[0])?, b"first");
        assert_eq!(fs::read(&paths[1])?, b"second");
        Ok(())
    }

    #[test]
    fn launcher_requires_a_named_absolute_path_and_preserves_the_following_words() {
        for path in [
            b"".as_slice(),
            b"relative",
            b"/",
            b"/a/../.",
            b"/.//",
            b"/name//../",
        ] {
            assert!(
                resolve_launch(Invocation::Launcher, vec![b"--opt".to_vec(), path.to_vec()])
                    .is_err()
            );
        }
        for path in [b"/non\xff".as_slice(), b"//bin///tool/./"] {
            let found = resolve_launch(
                Invocation::Launcher,
                vec![
                    b"--\xff".to_vec(),
                    path.to_vec(),
                    Vec::new(),
                    b"--\xfa".to_vec(),
                ],
            )
            .unwrap();
            assert_eq!(found.path.as_os_str().as_bytes(), path);
            assert_eq!(found.options, [b"--\xff".to_vec()]);
            assert_eq!(found.arguments, [Vec::new(), b"--\xfa".to_vec()]);
        }
    }
}
