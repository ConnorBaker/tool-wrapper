//! Tool state shared by the Unix command builder and its proof.

use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;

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
#[must_use = "attach the prepared arguments to the tool to keep their files alive"]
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

/// The installed wrapper, vendor executable, caller arguments, and staged inputs.
pub struct Tool<F> {
    pub(super) name: OsString,
    pub(super) vendor: PathBuf,
    pub(super) argv0: OsString,
    pub(super) installed: PathBuf,
    pub(super) launcher_options: Vec<Vec<u8>>,
    pub(super) inputs: F,
    /// Current arguments, excluding the program name and any private launcher options.
    pub args: Vec<Vec<u8>>,
}

verus! {
    impl<F> Tool<F> {
        pub closed spec fn name_bytes(&self) -> Seq<u8> { std_os_str::os_owned_bytes(&self.name) }
        pub closed spec fn argv0_bytes(&self) -> Seq<u8> { std_os_str::os_owned_bytes(&self.argv0) }
        pub closed spec fn vendor_bytes(&self) -> Seq<u8> { std_path::path_bytes(&self.vendor) }
        pub closed spec fn installed_bytes(&self) -> Seq<u8> { std_path::path_bytes(&self.installed) }

        pub(super) open spec fn keeps_names(&self, prior: &Self) -> bool {
            self.name_bytes() == prior.name_bytes() && self.argv0_bytes() == prior.argv0_bytes()
                && self.vendor_bytes() == prior.vendor_bytes() && self.installed_bytes() == prior.installed_bytes()
        }
    }

    pub(super) open spec fn named<F>(
        location: Seq<u8>, explicit: Option<Seq<u8>>, argv0: Option<Vec<u8>>,
        options: Seq<Vec<u8>>, args: Seq<Vec<u8>>, result: Option<Tool<Owners<F>>>,
    ) -> bool {
        let name = if explicit is Some { explicit } else { name_bytes(location) };
        let directory = command_words::tool_directory(location);
        match name {
            None => result is None,
            Some(name) => result matches Some(tool)
                && tool.name_bytes() == name && tool.args@ == args && tool.launcher_options@ == options
                && tool.argv0_bytes() == match argv0 { Some(word) => word@, None => name }
                && tool.installed_bytes() == command_words::installed(directory, name)
                && tool.vendor_bytes() == command_words::vendor_path(directory, name)
                && tool.inputs.0.len() == 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F> Tool<F> {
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

verus! {
    impl<F> Tool<Owners<Arc<Vec<F>>>> {
        pub closed spec fn prepared_with(self, old:Self, words:Vec<Vec<u8>>, files:Owners<F>) -> bool {
            &&& self == (Tool { args:words, inputs:self.inputs, ..old })
            &&& if files.0@.len()==0 { self.inputs == old.inputs }
            else {
                &&& self.inputs.0@.drop_last() == old.inputs.0@
                &&& self.inputs.0@.len() == old.inputs.0@.len()+1
                &&& self.inputs.0@.last()@ == files.0@
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F> Tool<Owners<F>> {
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
            inputs: Owners(Vec::new()),
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F> Tool<Owners<Arc<Vec<F>>>> {
    /// Use staged arguments when available and retain their files for subsequent launches.
    #[must_use = "the returned tool owns the prepared invocation"]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match prepared {
            None => r == self,
            Some(p) => r.prepared_with(self,p.parts().0,p.parts().1),
        },
    ))]
    pub fn with_prepared_args(mut self, prepared: Option<PreparedArgs<Owners<F>>>) -> Self {
        proof_decl! { let ghost self_before = self; }
        if let Some(PreparedArgs { args, inputs }) = prepared {
            self.args = args;
            if !inputs.0.is_empty() {
                self.inputs.0.push(Arc::new(inputs.0));
                proof! { assert(self.inputs.0@.drop_last() =~= self_before.inputs.0@); }
            }
        }
        self
    }
}
