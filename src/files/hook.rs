//! The closure owned by std::process::Command and its last-owner cleanup.

use super::inheritance::{DescriptorFlags, Hook};

struct Installed<D: DescriptorFlags> {
    hook: Hook<D::File>,
    flags: D,
}

impl<D: DescriptorFlags> Installed<D> {
    fn enable(&mut self) -> Result<(), D::Error> {
        self.hook.enable(&mut self.flags)
    }
}

impl<D: DescriptorFlags> Drop for Installed<D> {
    fn drop(&mut self) {
        let _ = self.hook.restore(&mut self.flags);
    }
}

pub(super) fn callback<D: DescriptorFlags>(
    hook: Hook<D::File>,
    flags: D,
) -> impl FnMut() -> Result<(), D::Error> {
    let mut installed = Installed { hook, flags };
    move || installed.enable()
}
