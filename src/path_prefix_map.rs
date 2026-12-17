//! Parse and apply byte-preserving `BUILD_PATH_PREFIX_MAP` rules.

#[cfg(verus_keep_ghost)]
use crate::{prefix_map_parse as parse, remap};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
mod parse;
#[cfg(not(verus_keep_ghost))]
mod remap;

#[cfg(not(verus_keep_ghost))]
use std::env;
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::ffi::OsStrExt;

/// Ordered path prefix replacements. The last matching entry takes precedence.
#[derive(Default)]
pub struct PathPrefixMap(pub(crate) Vec<(Vec<u8>, Vec<u8>)>);

verus! {
    impl PathPrefixMap {
        pub closed spec fn rules(&self) -> Seq<(Seq<u8>,Seq<u8>)> { self.0.deep_view() }

        pub closed spec fn remapped(&self, path: Seq<u8>) -> Option<Seq<u8>> {
            remap::mapped(self.rules(), path)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn invalid_map() -> io::Error {
    io::Error::other("invalid BUILD_PATH_PREFIX_MAP")
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PathPrefixMap {
    /// Read `BUILD_PATH_PREFIX_MAP`, treating an unset variable as an empty map.
    ///
    /// # Errors
    /// Returns an error if the variable contains malformed entries or escapes.
    #[cfg(not(verus_keep_ghost))]
    pub fn from_environment() -> io::Result<Self> {
        let value = env::var_os("BUILD_PATH_PREFIX_MAP");
        Self::from_bytes(value.as_deref().map(OsStrExt::as_bytes)).ok_or_else(invalid_map)
    }

    /// Parse colon-separated `target=source` entries with the prefix-map escapes.
    ///
    /// To layer maps, join their encodings with a literal colon. Both inputs
    /// must parse. For each path the second map takes precedence when it
    /// matches, even if the first map has a longer matching prefix.
    ///
    /// # Errors
    /// Returns an error if an entry lacks its separator, has an unescaped
    /// `=`, or uses an invalid or incomplete escape.
    #[cfg(not(verus_keep_ghost))]
    pub fn parse(encoded: &[u8]) -> io::Result<Self> {
        Self::from_bytes(Some(encoded)).ok_or_else(invalid_map)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures (match r { Some(map) => Some(map.0.deep_view()), None => None })
            == parse::decoded(match encoded { Some(bytes) => bytes@, None => Seq::empty() }),
    ))]
    pub(crate) fn from_bytes(encoded: Option<&[u8]>) -> Option<Self> {
        let bytes = match encoded {
            Some(bytes) => bytes,
            None => {
                proof! { assert(b""@ =~= Seq::empty()); }
                b""
            }
        };
        Some(Self(parse::parse(bytes)?))
    }

    /// Check whether the map has any rules.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(empty =>
        ensures empty == (self.rules().len() == 0),
    ))]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Replace the matching path prefix on a component boundary, if any.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures (match r { Some(bytes) => Some(bytes@), None => None })
            == self.remapped(path@),
    ))]
    pub fn remap(&self, path: &[u8]) -> Option<Vec<u8>> {
        remap::remap(&self.0, path)
    }
}

#[cfg(all(feature = "wrapper", not(verus_keep_ghost)))]
struct Directories;

#[cfg(all(feature = "wrapper", not(verus_keep_ghost)))]
impl remap::Directories for Directories {
    fn identity(&mut self, path: &[u8]) -> Option<crate::file_identity::FileIdentity> {
        use crate::file_identity::{StatusSource, status};
        let info = status(StatusSource::Path(None, path, true)).ok()?;
        Some(info.version.identity())
    }
}

#[cfg(all(feature = "wrapper", not(verus_keep_ghost)))]
pub(crate) fn working_directory(paths: &PathPrefixMap, cwd: &[u8]) -> Option<Vec<u8>> {
    remap::working_directory(&paths.0, cwd, &mut Directories)
}

#[cfg(all(test, feature = "wrapper"))]
mod tests {
    use super::*;
    use crate::files::mapped_working_directory;
    use std::os::unix::fs::symlink;

    #[test]
    fn mapped_cwd_requires_the_absolute_alias_to_resolve_to_the_same_directory() -> io::Result<()> {
        let cwd = env::current_dir()?;
        let temp = tempfile::tempdir()?;
        let alias = temp.path().join("cwd");
        symlink(&cwd, &alias)?;
        let as_map = |target: &[u8]| {
            PathPrefixMap(vec![(target.to_vec(), cwd.as_os_str().as_bytes().to_vec())])
        };
        assert_eq!(
            mapped_working_directory(&as_map(alias.as_os_str().as_bytes())),
            Some(alias.clone())
        );
        assert_eq!(
            mapped_working_directory(&as_map(temp.path().as_os_str().as_bytes())),
            None
        );
        assert_eq!(mapped_working_directory(&as_map(b".")), None);
        std::fs::remove_file(&alias)?;
        assert_eq!(
            mapped_working_directory(&as_map(alias.as_os_str().as_bytes())),
            None
        );
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn environment_map_uses_unix_bytes_and_reports_malformed_values() -> io::Result<()> {
    use std::ffi::OsStr;
    use std::process::Command;

    let fixture = "TOOL_WRAPPER_TEST_PREFIX_MAP";
    if let Some(case) = env::var_os(fixture) {
        let result = PathPrefixMap::from_environment();
        match case.as_bytes() {
            b"unset" => assert!(result?.is_empty()),
            b"binary" => assert_eq!(result?.remap(b"/source/tail"), Some(b"\xff/tail".to_vec())),
            b"invalid" => {
                let Err(error) = result else {
                    panic!("accepted malformed environment map");
                };
                assert_eq!(error.kind(), io::ErrorKind::Other);
                assert_eq!(error.to_string(), "invalid BUILD_PATH_PREFIX_MAP");
            }
            _ => panic!("unexpected test case"),
        }
        return Ok(());
    }

    for (case, value) in [
        ("unset", None),
        ("binary", Some(b"\xff=/source".as_slice())),
        ("invalid", Some(b"missing_separator".as_slice())),
    ] {
        let mut child = Command::new(env::current_exe()?);
        child
            .args([
                "--exact",
                "path_prefix_map::environment_map_uses_unix_bytes_and_reports_malformed_values",
            ])
            .env(fixture, case)
            .env_remove("BUILD_PATH_PREFIX_MAP");
        if let Some(bytes) = value {
            child.env("BUILD_PATH_PREFIX_MAP", OsStr::from_bytes(bytes));
        }
        let output = child.output()?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("running 1 test"),
            "{case}: {stdout}"
        );
    }
    Ok(())
}
