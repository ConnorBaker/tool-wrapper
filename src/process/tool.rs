//! Tool state shared by the Unix command builder and its proof.

use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};

#[cfg(verus_keep_ghost)]
use super::command_words;
use super::command_words::WRAPPED;
use crate::staged::Owners;
use crate::unix_path::directory_prefix;

#[cfg(verus_keep_ghost)]
use crate::{path_coordinates::name_bytes, std_os_str, std_path};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Replacement arguments and the files they refer to.
#[must_use = "move the prepared arguments into a command to keep their files alive"]
pub struct PreparedArgs<F> {
    pub(crate) args: Vec<Vec<u8>>,
    pub(crate) inputs: F,
}

verus! {
    impl<F> PreparedArgs<F> {
        pub closed spec fn parts(self) -> (Vec<Vec<u8>>, F) { (self.args, self.inputs) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F> PreparedArgs<F> {
    /// Pair argument bytes with the staged descriptors they name.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.parts() == (args,inputs),))]
    pub const fn new(args: Vec<Vec<u8>>, inputs: F) -> Self {
        Self { args, inputs }
    }
}

/// The installed wrapper, vendor executable, and caller arguments.
pub struct Tool {
    pub(super) name: OsString,
    pub(super) vendor: PathBuf,
    pub(super) argv0: OsString,
    pub(super) installed: PathBuf,
    pub(super) launcher_options: Vec<Vec<u8>>,
    /// Current arguments, excluding the program name and any private launcher options.
    pub args: Vec<Vec<u8>>,
}

verus! {
    impl Tool {
        pub closed spec fn name_bytes(&self) -> Seq<u8> { std_os_str::os_owned_bytes(&self.name) }
        pub closed spec fn argv0_bytes(&self) -> Seq<u8> { std_os_str::os_owned_bytes(&self.argv0) }
        pub closed spec fn vendor_bytes(&self) -> Seq<u8> { std_path::path_bytes(&self.vendor) }
        pub closed spec fn installed_bytes(&self) -> Seq<u8> { std_path::path_bytes(&self.installed) }

    }

    pub(super) open spec fn named(
        location: Seq<u8>, explicit: Option<Seq<u8>>, argv0: Option<Vec<u8>>,
        options: Seq<Vec<u8>>, args: Seq<Vec<u8>>, result: Option<Tool>,
    ) -> bool {
        let name = if explicit is Some { explicit } else { name_bytes(location) };
        let directory = command_words::tool_directory(location);
        match name {
            None => result is None,
            Some(name) => result matches Some(tool)
                && tool.name_bytes() == name && tool.args@ == args && tool.launcher_options@ == options
                && tool.argv0_bytes() == match argv0 { Some(word) => word@, None => name }
                && tool.installed_bytes() == command_words::installed(directory, name)
                && tool.vendor_bytes() == command_words::vendor_path(directory, name),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tool {
    /// The tool's logical name, also used for wrapper diagnostics.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures std_os_str::os_bytes(r) == self.name_bytes(),))]
    pub fn name(&self) -> &OsStr {
        self.name.as_os_str()
    }

    /// The shim's public path: the directory it is installed in and the tool's name.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures std_path::spelling(r) == self.installed_bytes(),))]
    pub fn installed_path(&self) -> &Path {
        self.installed.as_path()
    }

    /// The `argv[0]` that commands of this tool pass on: the caller's, byte for byte,
    /// unless `use_installed_name` replaced it.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures std_os_str::os_bytes(r) == self.argv0_bytes(),))]
    pub fn argv0(&self) -> &OsStr {
        self.argv0.as_os_str()
    }

    /// The executable that commands of this tool launch.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures std_path::spelling(r) == self.vendor_bytes(),))]
    pub fn vendor(&self) -> &Path {
        self.vendor.as_path()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tool {
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures named(std_path::spelling(location), match explicit { Some(word) => Some(word@), None => None }, caller, options@, args@, result),
    ))]
    pub(super) fn named(
        location: &Path,
        explicit: Option<&[u8]>,
        caller: Option<Vec<u8>>,
        options: Vec<Vec<u8>>,
        args: Vec<Vec<u8>>,
    ) -> Option<Self> {
        let inferred = location.file_name();
        let directory = if inferred.is_some() {
            location.parent().unwrap_or(location)
        } else {
            location
        };
        let selected = match explicit {
            Some(name) => OsStr::from_bytes(name),
            None => inferred?,
        };
        let directory = directory.as_os_str().as_bytes();
        let name = selected.as_bytes();
        let mut vendor = directory_prefix(directory);
        let mut installed = if name.first() == Some(&b'/') {
            Vec::new()
        } else {
            vendor.clone()
        };
        installed.extend_from_slice(name);
        vendor.push(b'.');
        vendor.extend_from_slice(name);
        vendor.extend_from_slice(&WRAPPED);

        proof! {
            let original = std_path::spelling(location);
            assert(directory@ == command_words::tool_directory(original));
            assert(match explicit { Some(word) => word@ == name@, None => name_bytes(original) == Some(name@) });
            assert(installed@ =~= command_words::installed(directory@,name@));
            assert(vendor@ =~= command_words::vendor_path(directory@,name@));
        }
        Some(Self {
            name: selected.to_owned(),
            argv0: match caller {
                Some(word) => OsString::from_vec(word),
                None => selected.to_owned(),
            },
            installed: PathBuf::from(OsString::from_vec(installed)),
            vendor: PathBuf::from(OsString::from_vec(vendor)),
            launcher_options: options,
            args,
        })
    }
}

verus! {
    pub(super) open spec fn prepared_selection<F>(
        current: Seq<Vec<u8>>, replacements: Option<PreparedArgs<Owners<F>>>,
        args: Seq<Vec<u8>>, files: Owners<F>,
    ) -> bool {
        match replacements {
            Some(value) => args == value.parts().0@ && files == value.parts().1,
            None => args == current && files.0.len() == 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tool {
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires forall|args: &[Vec<u8>], files: Owners<F>|
            prepared_selection(self.args@,replacements,args@,files)
                ==> #[trigger] build.requires((args,files)),
        ensures exists|args: &[Vec<u8>], files: Owners<F>|
            prepared_selection(self.args@,replacements,args@,files)
                && #[trigger] build.ensures((args,files),result),
    ))]
    pub(super) fn prepared_command<F, T>(
        &self,
        replacements: Option<PreparedArgs<Owners<F>>>,
        build: impl FnOnce(&[Vec<u8>], Owners<F>) -> T,
    ) -> T {
        match replacements {
            Some(prepared) => build(&prepared.args, prepared.inputs),
            None => build(&self.args, Owners(Vec::new())),
        }
    }
}
