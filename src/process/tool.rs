//! Tool state shared by the Unix command builder and its proof.

use super::command_words;
use crate::staged::Owners;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Replacement arguments and the files they refer to.
#[must_use = "attach the prepared arguments to the tool to keep their files alive"]
pub struct PreparedArgs<F> {
    pub(crate) args: Vec<Vec<u8>>,
    pub(crate) inputs: F,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F> PreparedArgs<F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.args == args, r.inputs == inputs,))]
    pub(crate) const fn assemble(args: Vec<Vec<u8>>, inputs: F) -> Self {
        Self { args, inputs }
    }
}

/// The installed wrapper, vendor executable, caller arguments, and staged inputs.
pub struct Tool<F, W = Vec<u8>, P = Vec<u8>> {
    pub(super) name: W,
    pub(super) vendor: P,
    pub(super) argv0: W,
    pub(super) installed: P,
    pub(super) launcher_options: Vec<Vec<u8>>,
    pub(super) inputs: F,
    /// Current arguments, excluding the program name and any private launcher options.
    pub args: Vec<Vec<u8>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F, W, P> Tool<Owners<F>, W, P> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match prepared {
            None => r == self,
            Some(p) => r == (Tool { args: p.args, inputs: r.inputs, ..self })
                && r.inputs.0@ == self.inputs.0@ + p.inputs.0@,
        },
    ))]
    pub(crate) fn prepare_args(mut self, prepared: Option<PreparedArgs<Owners<F>>>) -> Self {
        command_words::prepared(
            &mut self.args,
            &mut self.inputs.0,
            prepared.map({
                #[cfg_attr(verus_keep_ghost, verus_spec(r: (Vec<Vec<u8>>, Vec<F>) =>
                    ensures r == (value.args, value.inputs.0),
                ))]
                |value: PreparedArgs<Owners<F>>| (value.args, value.inputs.0)
            }),
        );
        self
    }
}
