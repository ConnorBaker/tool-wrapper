//! Parse and apply byte-preserving `BUILD_PATH_PREFIX_MAP` rules.

mod parse;
mod remap;

use std::env;
use std::io;
use std::os::unix::ffi::OsStrExt;

/// Ordered path prefix replacements. The last matching entry takes precedence.
#[derive(Default)]
pub struct PathPrefixMap(Vec<(Vec<u8>, Vec<u8>)>);

impl PathPrefixMap {
    /// Read `BUILD_PATH_PREFIX_MAP`, treating an unset variable as an empty map.
    ///
    /// # Errors
    /// Returns an error if the variable contains malformed entries or escapes.
    pub fn from_environment() -> io::Result<Self> {
        Self::parse(
            env::var_os("BUILD_PATH_PREFIX_MAP")
                .as_deref()
                .unwrap_or_default()
                .as_bytes(),
        )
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
    pub fn parse(encoded: &[u8]) -> io::Result<Self> {
        parse::parse(encoded)
            .map(Self)
            .ok_or_else(|| io::Error::other("invalid BUILD_PATH_PREFIX_MAP"))
    }

    /// Check whether the map has any rules.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Replace the matching path prefix on a component boundary, if any.
    #[must_use]
    pub fn remap(&self, path: &[u8]) -> Option<Vec<u8>> {
        remap::remap(&self.0, path)
    }
}

#[cfg(feature = "wrapper")]
pub(crate) fn working_directory(paths: &PathPrefixMap, cwd: &[u8]) -> Option<Vec<u8>> {
    struct Directories;

    impl remap::Directories for Directories {
        fn identity(&self, path: &[u8]) -> Option<crate::file_identity::FileIdentity> {
            let info = std::fs::metadata(std::ffi::OsStr::from_bytes(path)).ok()?;
            Some(crate::files::file_identity(&info))
        }
    }

    remap::working_directory(&paths.0, cwd, &Directories)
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
