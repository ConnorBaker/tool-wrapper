use super::*;
use std::{env, fs, os::unix::ffi::OsStringExt};

const PROBE: [&str; 2] = ["--exact", "process::tests::probe_staged_input"];
const STAGED_PATH: &str = "TOOL_WRAPPER_TEST_STAGED_PATH";
const EXPECT_STAGED: &str = "TOOL_WRAPPER_TEST_EXPECT_STAGED";
const INSTALLED: &str = "/adjacent/probe";

#[test]
fn probe_staged_input() -> io::Result<()> {
    let Some(path) = env::var_os(STAGED_PATH) else {
        return Ok(());
    };
    let present = fs::read_link(&path)
        .is_ok_and(|link| link.as_os_str().as_bytes() == b"/memfd:descriptor-isolation (deleted)");
    assert_eq!(present, env::var_os(EXPECT_STAGED).is_some());
    if present {
        assert_eq!(fs::read(path)?, b"staged input");
        let argv0 = env::args_os().next().unwrap();
        assert_eq!(argv0, OsStr::new(INSTALLED));
    }
    Ok(())
}

#[test]
fn the_relocated_vendor_inherits_the_installed_name_and_staged_input() -> io::Result<()> {
    let mut inputs = InputFiles::default();
    let path = OsString::from_vec(inputs.stage(c"descriptor-isolation", b"staged input")?);
    let executable = env::current_exe()?;
    let mut tool = Tool {
        name: Cow::Borrowed(OsStr::new("probe")),
        args: PROBE.map(|arg| arg.as_bytes().to_vec()).into(),
        launcher_options: Vec::new(),
        argv0: OsString::from("some name"),
        installed: PathBuf::from(INSTALLED),
        vendor: PathBuf::from("/adjacent/.probe-wrapped"),
        inputs,
    };
    tool.set_vendor(executable.clone());
    assert_eq!(tool.installed_path(), Path::new(INSTALLED));
    assert_eq!(tool.argv0(), OsStr::new("some name"));
    tool.use_installed_name();
    let mut prepared = tool.command(&tool.args);
    // The command owns the staged input even after the Tool is dropped.
    drop(tool);
    let unrelated = Command::new(executable)
        .args(PROBE)
        .env(STAGED_PATH, &path)
        .env_remove(EXPECT_STAGED)
        .output()?;
    assert!(unrelated.status.success(), "{unrelated:?}");
    let prepared = prepared
        .env(STAGED_PATH, path)
        .env(EXPECT_STAGED, "")
        .output()?;
    assert!(prepared.status.success(), "{prepared:?}");
    Ok(())
}

#[test]
fn supervised_launch_results() -> io::Result<()> {
    const OUTCOMES: &str = "TOOL_WRAPPER_TEST_LAUNCH_OUTCOMES";
    if env::var_os(OUTCOMES).is_none() {
        let output = Command::new(env::current_exe()?)
            .args([
                "--exact",
                "process::tests::supervised_launch_results",
                "--test-threads=1",
            ])
            .env(OUTCOMES, "1")
            .output()?;
        assert!(output.status.success(), "{output:?}");
        return Ok(());
    }
    let mut fails = Command::new(env::current_exe()?);
    // SAFETY: constructing an OS error from a fixed errno is async-signal-safe.
    unsafe { fails.pre_exec(|| Err(io::Error::from_raw_os_error(libc::EACCES))) };
    let RunOutcome::LaunchFailed(error) = Tool::run_command(fails, None)? else {
        panic!("expected a pre-exec failure")
    };
    assert_eq!(error.raw_os_error(), Some(libc::EACCES));
    let mut child = Command::new(env::current_exe()?);
    child
        .args(["--exact", "process::tests::returns_127"])
        .env("TOOL_WRAPPER_TEST_EXIT_127", "1");
    let RunOutcome::Exited(status) = Tool::run_command(child, None)? else {
        panic!("expected a process exit")
    };
    assert_eq!(status.code(), Some(127));
    Ok(())
}

#[test]
fn returns_127() {
    if env::var_os("TOOL_WRAPPER_TEST_EXIT_127").is_some() {
        std::process::exit(127);
    }
}
