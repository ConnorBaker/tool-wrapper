use super::*;
use std::fs;
use std::os::unix::fs::{MetadataExt, symlink};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

#[test]
fn publication_error_keeps_its_knowledge_label_and_original_cause() {
    use std::error::Error as _;
    let cases = [
        (
            PublishError::NotPublished(UnpublishedCause::Io(
                PublicationOperation::SyncStagedFile,
                io::Error::other("failed"),
            )),
            "output not published: sync staged file: failed",
        ),
        (
            PublishError::PublicationUnknown(io::Error::other("failed")),
            "output publication unknown: failed",
        ),
        (
            PublishError::PublishedDurabilityUnknown(io::Error::other("failed")),
            "output published, durability unknown: failed",
        ),
    ];
    for (error, expected) in cases {
        let cause = match &error {
            PublishError::NotPublished(UnpublishedCause::Io(_, e))
            | PublishError::PublicationUnknown(e)
            | PublishError::PublishedDurabilityUnknown(e) => e,
            PublishError::NotPublished(_) => unreachable!(),
        };
        assert_eq!(error.to_string(), expected);
        let source = error.source().unwrap().downcast_ref::<io::Error>().unwrap();
        assert!(std::ptr::eq(source, cause));
    }
    let rejected = PublishError::NotPublished(UnpublishedCause::InvalidPath);
    assert_eq!(
        rejected.to_string(),
        "output not published: invalid output path"
    );
    assert!(rejected.source().is_none());
}

#[test]
fn rejects_destinations_spelled_as_directories() -> TestResult {
    let directory = tempfile::tempdir()?;
    for name in ["out/", "out/.", "out/..", "out///"] {
        assert!(matches!(
            PendingOutput::new(&directory.path().join(name)),
            Err(PublishError::NotPublished(UnpublishedCause::InvalidPath))
        ));
    }
    assert_eq!(directory.path().read_dir()?.count(), 0);
    let valid = directory.path().join("out...");
    let pending = PendingOutput::new(&valid)?;
    fs::write(pending.path(), b"produced")?;
    let report = pending.publish(|_| Ok(()));
    assert!(matches!(report.cleanup, StagingCleanup::Attempted(Ok(()))));
    report.outcome?;
    assert_eq!(fs::read(valid)?, b"produced");
    Ok(())
}

#[test]
fn staging_drop_uses_the_retained_name_without_following_a_link() -> TestResult {
    let directory = tempfile::tempdir()?;
    let pending = PendingOutput::new(&directory.path().join("out"))?;
    let staging = pending.path().parent().expect("staged output has a parent");
    let moved = directory.path().join("moved");
    let target = directory.path().join("target");
    fs::write(pending.path(), b"reserved")?;
    fs::rename(staging, &moved)?;
    fs::create_dir(&target)?;
    fs::write(target.join("kept"), b"target")?;
    symlink(&target, staging)?;

    let staging = staging.to_owned();
    drop(pending);

    assert_eq!(
        fs::symlink_metadata(staging).unwrap_err().kind(),
        io::ErrorKind::NotFound
    );
    assert_eq!(fs::read(moved.join("out"))?, b"reserved");
    assert_eq!(fs::read(target.join("kept"))?, b"target");
    Ok(())
}

#[test]
fn embedded_nul_leaves_the_destination_parent_unmodified() -> TestResult {
    let directory = tempfile::tempdir()?;
    for len in [8, 4096] {
        let mut name = vec![b'x'; len];
        name[3] = 0;
        let destination = directory.path().join(OsStr::from_bytes(&name));
        assert!(matches!(
            PendingOutput::new(&destination),
            Err(PublishError::NotPublished(UnpublishedCause::Io(
                PublicationOperation::InspectDestination,
                error,
            ))) if error.raw_os_error() == Some(libc::EINVAL)
        ));
    }
    assert_eq!(directory.path().read_dir()?.count(), 0);
    Ok(())
}

#[test]
fn staging_creation_preserves_error_kind_and_candidate_context() -> TestResult {
    use std::error::Error as _;

    let directory = tempfile::tempdir()?;
    let parent = directory.path().join("missing");
    let result = PendingOutput::new(&parent.join("output"));
    let Err(PublishError::NotPublished(UnpublishedCause::Io(
        PublicationOperation::CreateStagingDirectory,
        error,
    ))) = result
    else {
        panic!("expected a staging creation error");
    };
    assert_eq!(error.kind(), io::ErrorKind::NotFound);
    assert_eq!(error.raw_os_error(), None);
    assert!(error.source().is_none());
    let cause = io::Error::from_raw_os_error(libc::ENOENT);
    let candidate = format!("{:?}", parent.join(".tool-wrapper-"));
    let prefix = candidate.strip_suffix('"').unwrap();
    let text = error.to_string();
    assert!(
        text.starts_with(&format!("{cause} at path {prefix}")),
        "{text}"
    );
    assert_eq!(directory.path().read_dir()?.count(), 0);
    Ok(())
}

#[test]
fn publication_editor_unwind_releases_stage_and_does_not_install() -> TestResult {
    use std::io::Read as _;
    use std::os::fd::AsRawFd as _;

    let directory = tempfile::tempdir()?;
    let destination = directory.path().join("archive.a");
    for previous in [None, Some(b"old")] {
        if let Some(previous) = previous {
            fs::write(&destination, previous)?;
        }
        let pending = PendingOutput::new(&destination)?;
        let staged = pending.path().to_owned();
        fs::write(&staged, b"new")?;
        let mut reader = File::open(&staged)?;
        let metadata = reader.metadata()?;
        let mut descriptor = None;
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            pending.publish(|artifact| {
                let Artifact::File(file) = artifact else {
                    unreachable!();
                };
                descriptor = Some(file.file.as_raw_fd());
                artifact.write(0, b"bad")?;
                std::panic::panic_any("staged editor")
            })
        }));
        assert_eq!(failure.unwrap_err().downcast_ref(), Some(&"staged editor"));
        if let Some(previous) = previous {
            assert_eq!(fs::read(&destination)?, previous);
        } else {
            assert_eq!(
                fs::read(&destination).unwrap_err().kind(),
                io::ErrorKind::NotFound
            );
        }
        assert!(!staged.parent().unwrap().exists());
        let proc_path = format!("/proc/self/fd/{}", descriptor.unwrap());
        assert!(!fs::metadata(proc_path).is_ok_and(
            |current| (current.dev(), current.ino()) == (metadata.dev(), metadata.ino())
        ));
        let mut committed = Vec::new();
        reader.read_to_end(&mut committed)?;
        assert_eq!(committed, b"bad");
    }
    Ok(())
}

#[test]
fn preserves_previous_output_on_edit_error() -> TestResult {
    let directory = tempfile::tempdir()?;
    let destination = directory.path().join("archive.a");
    fs::write(&destination, b"old")?;

    let pending = PendingOutput::new(&destination)?;
    let staged = pending.path().to_owned();
    assert_eq!(staged.file_name(), destination.file_name());
    fs::write(&staged, b"new")?;
    let report = pending.publish(|output| {
        output.write(0, b"bad")?;
        output.rewrite(|_| Err(io::Error::other("edit failed")))
    });
    assert!(
        matches!(report.outcome, Err(PublishError::NotPublished(UnpublishedCause::Io(PublicationOperation::EditArtifact, e))) if e.to_string() == "edit failed")
    );
    assert!(matches!(report.cleanup, StagingCleanup::Attempted(Ok(()))));
    assert_eq!(fs::read(&destination)?, b"old");
    assert!(!staged.exists());

    let pending = PendingOutput::new(&destination)?;
    fs::write(pending.path(), b"new")?;
    pending
        .publish(|output| {
            output.rewrite(|bytes| {
                assert_eq!(bytes, b"new");
                Ok(Some(b"longer".to_vec()))
            })?;
            assert_eq!(output.size(), 6);
            assert_eq!(output.read(0, 6)?, b"longer");
            output.rewrite(|_| Ok(Some(b"ok".to_vec())))?;
            assert_eq!(output.size(), 2);
            assert!(output.read(0, 3).is_err());
            Ok(())
        })
        .outcome?;
    assert_eq!(fs::read(&destination)?, b"ok");
    Ok(())
}

#[test]
fn refuses_symlinks_and_hardlinked_outputs() -> TestResult {
    let directory = tempfile::tempdir()?;
    let destination = directory.path().join("archive.a");
    fs::write(&destination, b"old")?;

    let pending = PendingOutput::new(&destination)?;
    fs::hard_link(&destination, pending.path())?;
    assert!(
        pending
            .publish(|_| panic!("edited an existing inode"))
            .outcome
            .is_err()
    );
    assert_eq!(fs::read(&destination)?, b"old");
    assert_eq!(destination.metadata()?.nlink(), 1);

    let pending = PendingOutput::new(&destination)?;
    symlink(&destination, pending.path())?;
    assert!(
        pending
            .publish(|_| panic!("followed a symlink"))
            .outcome
            .is_err()
    );
    assert_eq!(fs::read(&destination)?, b"old");

    let alias = directory.path().join("alias.a");
    symlink(&destination, &alias)?;
    assert!(PendingOutput::new(&alias).is_err());
    Ok(())
}

#[test]
fn refuses_a_staged_path_replaced_during_edit() -> TestResult {
    let directory = tempfile::tempdir()?;
    let destination = directory.path().join("archive.a");
    fs::write(&destination, b"old")?;

    let pending = PendingOutput::new(&destination)?;
    let staged = pending.path().to_owned();
    fs::write(&staged, b"first")?;
    let error = pending
        .publish(|output| {
            fs::rename(&staged, staged.with_extension("first"))?;
            fs::write(&staged, b"second")?;
            assert_eq!(output.read(0, 5)?, b"first");
            Ok(())
        })
        .outcome
        .unwrap_err();
    assert!(matches!(
        error,
        PublishError::NotPublished(UnpublishedCause::ChangedStaged)
    ));
    assert_eq!(fs::read(&destination)?, b"old");
    assert!(!staged.parent().unwrap().exists());
    Ok(())
}

#[test]
fn rechecks_destination_after_edit_without_following_a_symlink() -> TestResult {
    let directory = tempfile::tempdir()?;
    let destination = directory.path().join("output");
    let referent = directory.path().join("other");
    fs::write(&referent, b"untouched")?;

    let pending = PendingOutput::new(&destination)?;
    fs::write(pending.path(), b"produced")?;
    let error = pending
        .publish(|_| {
            symlink(&referent, &destination)?;
            Ok(())
        })
        .outcome
        .unwrap_err();

    assert!(matches!(
        error,
        PublishError::NotPublished(UnpublishedCause::InvalidDestination)
    ));
    assert_eq!(fs::read_link(&destination)?, referent);
    assert_eq!(fs::read(&referent)?, b"untouched");
    Ok(())
}

#[test]
fn rename_replaces_only_the_destination_link() -> TestResult {
    let directory = tempfile::tempdir()?;
    let destination = directory.path().join("output");
    let hard_link = directory.path().join("other");
    fs::write(&destination, b"previous")?;
    fs::hard_link(&destination, &hard_link)?;
    let pending = PendingOutput::new(&destination)?;
    fs::write(pending.path(), b"produced")?;
    pending.publish(|_| Ok(())).outcome?;
    assert_eq!(fs::read(&destination)?, b"produced");
    assert_eq!(fs::read(&hard_link)?, b"previous");
    Ok(())
}

#[test]
fn competing_publications_honor_the_destination_seen_at_reservation() -> TestResult {
    for existing in [false, true] {
        let root = tempfile::tempdir()?;
        let destination = root.path().join("output");
        if existing {
            fs::write(&destination, b"previous")?;
        }
        let stage = |contents: &[u8]| -> TestResult<_> {
            let pending = PendingOutput::new(&destination)?;
            fs::write(pending.path(), contents)?;
            Ok(pending)
        };
        let a = stage(b"a")?;
        let b = stage(b"b")?;
        let barrier = std::sync::Barrier::new(2);
        let publish = |pending: PendingOutput| {
            barrier.wait();
            pending.publish(|_| Ok(())).outcome
        };
        let (a, b) = std::thread::scope(|threads| {
            let other = threads.spawn(|| publish(a));
            let b = publish(b);
            (other.join().unwrap(), b)
        });
        let bytes = fs::read(&destination)?;
        let collision = |error: &PublishError| match error {
            PublishError::NotPublished(UnpublishedCause::DestinationExists) => true,
            PublishError::PublicationUnknown(e) => e.kind() == io::ErrorKind::AlreadyExists,
            _ => false,
        };
        match (existing, a, b) {
            (true, Ok(()), Ok(())) => assert!(bytes == b"a" || bytes == b"b"),
            (false, Ok(()), Err(e)) if collision(&e) => {
                assert_eq!(bytes, b"a")
            }
            (false, Err(e), Ok(())) if collision(&e) => {
                assert_eq!(bytes, b"b")
            }
            outcome => panic!("unexpected publication results {outcome:?}"),
        }
        assert_eq!(fs::read_dir(root.path())?.count(), 1);
    }
    Ok(())
}

#[test]
fn reservation_preserves_relative_symlink_parent_coordinates() -> TestResult {
    let root = tempfile::tempdir()?;
    let parent = root.path().join("outer");
    fs::create_dir_all(parent.join("inner"))?;
    symlink("outer/inner", root.path().join("link"))?;

    let cwd = std::env::current_dir()?;
    let mut relative = std::path::PathBuf::new();
    for _ in cwd.components().skip(1) {
        relative.push("..");
    }
    relative.push(root.path().strip_prefix("/")?);
    let spelling = relative.join("link//./../artifact");
    let pending = PendingOutput::new(&spelling)?;
    assert_eq!(pending.path().file_name(), Some(OsStr::new("artifact")));
    assert_eq!(
        pending
            .path()
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .canonicalize()?,
        parent.canonicalize()?
    );

    fs::write(pending.path(), b"produced")?;
    pending.publish(|_| Ok(())).outcome?;
    assert_eq!(fs::read(parent.join("artifact"))?, b"produced");
    assert!(!root.path().join("artifact").try_exists()?);
    Ok(())
}

#[test]
fn reservation_owns_a_private_sibling_and_preserves_the_requested_basename() -> TestResult {
    let root = tempfile::tempdir()?;
    for (basename, stem) in [
        (b"output".as_slice(), b".tool-wrapper-".as_slice()),
        (b".TOOL-WRAPPER-abcdef", b"..tool-wrapper-"),
        (b"..tool-wrapper-abcdef", b".tool-wrapper-"),
        (b"output-\xff", b".tool-wrapper-"),
    ] {
        let name = OsStr::from_bytes(basename);
        let destination = root.path().join(name);
        if name.to_str().is_none() {
            // Some Linux build filesystems reject the filename itself.
            match fs::File::create_new(&destination) {
                Ok(file) => {
                    drop(file);
                    fs::remove_file(&destination)?;
                }
                Err(error) if error.raw_os_error() == Some(libc::EILSEQ) => continue,
                Err(error) => return Err(error.into()),
            }
        }
        let pending = PendingOutput::new(&destination)?;
        let staged = pending.path();
        let directory = staged.parent().unwrap().to_owned();
        assert_eq!(directory.parent(), Some(root.path()));
        assert!(directory.file_name().unwrap().as_bytes().starts_with(stem));
        assert_ne!(directory, destination);
        assert_eq!(directory.metadata()?.mode() & 0o077, 0);
        assert_eq!(staged.file_name(), Some(name));
        assert!(!staged.try_exists()?);
        assert!(!destination.try_exists()?);
        fs::write(staged, b"discard")?;
        drop(pending);
        assert!(!directory.try_exists()?);
        assert!(!destination.try_exists()?);
    }
    Ok(())
}
