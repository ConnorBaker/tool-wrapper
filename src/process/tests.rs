use super::*;
use crate::file_identity::file_identity;
use crate::files::InputFiles;
use std::ffi::OsString;
use std::{
    env, fs,
    os::unix::{
        ffi::{OsStrExt, OsStringExt},
        process::ExitStatusExt,
    },
    path::Path,
};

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
    let path = OsString::from_vec(
        inputs
            .stage(c"descriptor-isolation", b"staged input")
            .map_err(|e| e.source)?,
    );
    let executable = env::current_exe()?;
    let mut tool = Tool {
        name: OsString::from("probe"),
        args: Vec::new(),
        launcher_options: Vec::new(),
        argv0: OsString::from("some name"),
        installed: PathBuf::from(INSTALLED),
        vendor: PathBuf::from("/adjacent/.probe-wrapped"),
    };
    tool.set_vendor(executable.clone());
    assert_eq!(tool.installed_path(), Path::new(INSTALLED));
    assert_eq!(tool.argv0(), OsStr::new("some name"));
    tool.use_installed_name();
    let mut prepared = tool.command_prepared(Some(PreparedArgs::new(
        PROBE.map(|arg| arg.as_bytes().to_vec()).into(),
        inputs,
    )));
    let id = file_identity(&fs::metadata(&path)?);
    drop(tool);
    let unrelated = Command::new(executable)
        .args(PROBE)
        .env(STAGED_PATH, &path)
        .env_remove(EXPECT_STAGED)
        .output()?;
    assert!(unrelated.status.success(), "{unrelated:?}");
    prepared.env(STAGED_PATH, &path).env(EXPECT_STAGED, "");
    for _ in 0..2 {
        let result = prepared.output()?;
        assert!(result.status.success(), "{result:?}");
        assert_eq!(file_identity(&fs::metadata(&path)?), id);
    }
    drop(prepared);
    assert!(!fs::metadata(&path).is_ok_and(|info| file_identity(&info) == id));
    Ok(())
}

#[test]
fn lease_stays_locked_until_the_command_releases_its_duplicate() -> io::Result<()> {
    const ISOLATED: &str = "TOOL_WRAPPER_TEST_LEASE_LIFETIME";
    if env::var_os(ISOLATED).is_none() {
        // A sibling test can fork while the duplicate is live. Until exec,
        // that child also owns a reference to the locked description.
        let output = Command::new(env::current_exe()?)
            .args([
                "--exact",
                "process::tests::lease_stays_locked_until_the_command_releases_its_duplicate",
            ])
            .env(ISOLATED, "1")
            .output()?;
        assert!(output.status.success(), "{output:?}");
        return Ok(());
    }
    let directory = tempfile::tempdir()?;
    let source = File::open(directory.path())?;
    let probe = File::open(directory.path())?;
    source.lock()?;
    let mut command = Command::new(directory.path().join("missing"));
    let report = linux::supervise(&mut command, Some(&source));
    assert!(matches!(report.outcome, RunOutcome::LaunchFailed(_)));
    drop(source);
    assert!(matches!(
        probe.try_lock(),
        Err(fs::TryLockError::WouldBlock)
    ));
    drop(command);
    probe.try_lock()?;
    Ok(())
}

#[test]
fn wait_status_and_cleanup_diagnostic_use_the_complete_wait_word() {
    for raw in [0, 127 << 8, libc::SIGABRT, libc::SIGABRT | 0x80] {
        let status = WaitStatus(raw).into_exit_status();
        assert_eq!(status.into_raw(), raw);
        assert_eq!(WaitStatus::from_exit_status(status).0, raw);
        assert_eq!(
            ChildCleanup::<io::Error>::Reaped(WaitStatus(raw)).to_string(),
            format!("direct child reaped with {status}"),
        );
    }
}

#[test]
fn independent_prepared_commands_retire_only_their_owners() -> io::Result<()> {
    fn make_batch() -> io::Result<(OsString, PreparedArgs)> {
        let mut inputs = InputFiles::default();
        let path = inputs
            .stage(c"prepared-batch", b"contents")
            .map_err(|e| e.source)?;
        Ok((
            OsString::from_vec(path.clone()),
            PreparedArgs::new(vec![path], inputs),
        ))
    }

    for drop_older_first in [false, true] {
        let tool = Tool::named(Path::new(INSTALLED), None, None, Vec::new(), Vec::new()).unwrap();
        let (first, first_batch) = make_batch()?;
        let old_command = tool.command_prepared(Some(first_batch));
        let (second, second_batch) = make_batch()?;
        let new_command = tool.command_prepared(Some(second_batch));
        let identity = |path: &OsStr| fs::metadata(path).ok().map(|meta| file_identity(&meta));
        let [first_file, second_file] = [identity(&first), identity(&second)];
        assert!(first_file.is_some() && second_file.is_some() && first_file != second_file);
        drop(tool);
        assert_eq!(identity(&first), first_file);
        assert_eq!(identity(&second), second_file);
        if drop_older_first {
            drop(old_command);
            assert_ne!(identity(&first), first_file);
            assert_eq!(identity(&second), second_file);
            drop(new_command);
        } else {
            drop(new_command);
            assert_eq!(identity(&first), first_file);
            assert_ne!(identity(&second), second_file);
            drop(old_command);
        }
        assert_ne!(identity(&first), first_file);
        assert_ne!(identity(&second), second_file);
    }
    Ok(())
}
