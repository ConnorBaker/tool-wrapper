//! Unix Command storage and byte registration at the pinned std boundary.

use std::{ffi::OsStr, io, os::unix::process::CommandExt, process::Command};
use vstd::prelude::*;

use crate::std_os_str::{os_argument_bytes, os_bytes, transparent_argument};

verus! {

#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCommand(Command);

#[verus::trusted]
#[verifier::external_trait_specification]
pub trait ExAsRef<T: std::marker::PointeeSized>: std::marker::PointeeSized {
    type ExternalTraitSpecificationFor: AsRef<T> + std::marker::PointeeSized;
}

#[verus::trusted]
pub uninterp spec fn program(command: &Command) -> Seq<u8>;
#[verus::trusted]
pub uninterp spec fn tail(command: &Command) -> Seq<Seq<u8>>;
#[verus::trusted]
pub uninterp spec fn first(command: &Command) -> Seq<u8>;

#[verus::trusted]
pub uninterp spec fn readable(command: &Command) -> bool;

#[verus::trusted]
pub uninterp spec fn rejected(command: &Command) -> bool;

#[verus::trusted]
pub uninterp spec fn callback_id<F>(callback: F) -> int;
#[verus::trusted]
pub uninterp spec fn callbacks(command: &Command) -> Seq<int>;

// The identity denotes the registered callable and its contract. A spawn
// receipt can retain the identity even if child preparation prevents dispatch.
#[verus::trusted]
#[verifier::prophetic]
pub uninterp spec fn callback_ready(id: int) -> bool;

#[verus::trusted]
#[verifier::prophetic]
pub uninterp spec fn callback_returned(id: int, reply: io::Result<()>) -> bool;

#[verus::trusted]
#[verifier::prophetic]
pub open spec fn stored_callback<F: FnMut() -> io::Result<()>>(callback: F) -> bool {
    &&& callback_ready(callback_id(callback)) == callback.requires(())
    &&& forall|reply: io::Result<()>| #[trigger] callback_returned(callback_id(callback),reply)
        <==> callback.ensures((),reply)
}

#[verus::trusted]
pub open spec fn registered(before: &Command, after: &Command, callback: int) -> bool {
    &&& callbacks(after) == callbacks(before).push(callback)
    &&& process_group(after) == process_group(before)
    &&& program(after) == program(before)
    &&& first(after) == first(before)
    &&& tail(after) == tail(before)
    &&& rejected(after) == rejected(before)
    &&& readable(after) == readable(before)
}

#[verus::trusted]
pub assume_specification<'a, F: FnMut() -> io::Result<()> + Send + Sync + 'static>[
    <Command as CommandExt>::pre_exec::<F>
](command: &'a mut Command, callback: F) -> (r: &'a mut Command)
    ensures registered(old(command),final(command),callback_id(callback)),
        stored_callback(callback), *final(r) == *final(command);

#[verus::trusted]
pub open spec fn stored(word: Seq<u8>) -> Seq<u8> {
    if word.contains(0u8) { b"<string-with-nul>"@ } else { word }
}

#[verus::trusted]
pub assume_specification<S: AsRef<OsStr>>[Command::new::<S>](word: S) -> (command: Command)
    requires transparent_argument(word),
    ensures readable(&command), program(&command) == stored(os_argument_bytes(word)),
        first(&command) == stored(os_argument_bytes(word)), tail(&command) == Seq::<Seq<u8>>::empty(),
        rejected(&command) == os_argument_bytes(word).contains(0u8),
        process_group(&command) is None, callbacks(&command).len() == 0;

#[verus::trusted]
pub assume_specification<'a, S: AsRef<OsStr>>[Command::arg::<S>](command: &'a mut Command, word: S) -> (r: &'a mut Command)
    requires transparent_argument(word),
    ensures readable(final(command)) == readable(old(command)),
        program(final(command)) == program(old(command)),
        tail(final(command)) == tail(old(command)).push(stored(os_argument_bytes(word))),
        rejected(final(command)) == (rejected(old(command)) || os_argument_bytes(word).contains(0u8)),
        first(final(command)) == first(old(command)),
        process_group(final(command)) == process_group(old(command)),
        callbacks(final(command)) == callbacks(old(command)),
        *final(r) == *final(command);

#[verus::trusted]
pub assume_specification<'a>[Command::get_program](command: &'a Command) -> (r: &'a OsStr)
    ensures os_bytes(r) == program(command);

// Unix std stores the requested process group without changing argv.
#[verus::trusted]
pub uninterp spec fn process_group(command: &Command) -> Option<i32>;

#[verus::trusted]
pub open spec fn group_requested(before: &Command, after: &Command, pgid: i32) -> bool {
    &&& process_group(after) == Some(pgid)
    &&& callbacks(after) == callbacks(before)
    &&& program(after) == program(before)
    &&& first(after) == first(before)
    &&& tail(after) == tail(before)
    &&& rejected(after) == rejected(before)
    &&& readable(after) == readable(before)
}

#[verus::trusted]
pub assume_specification<'a>[<Command as CommandExt>::process_group](command: &'a mut Command, pgid: i32)
    -> (r: &'a mut Command)
    ensures group_requested(old(command),final(command),pgid), *final(r) == *final(command);

#[verus::trusted]
pub assume_specification<'a, S: AsRef<OsStr>>[<Command as CommandExt>::arg0::<S>](command: &'a mut Command, word: S) -> (r: &'a mut Command)
    requires transparent_argument(word),
    ensures readable(final(command)) == readable(old(command)),
        program(final(command)) == program(old(command)),
        tail(final(command)) == tail(old(command)),
        first(final(command)) == stored(os_argument_bytes(word)),
        rejected(final(command)) == (rejected(old(command)) || os_argument_bytes(word).contains(0u8)),
        process_group(final(command)) == process_group(old(command)),
        callbacks(final(command)) == callbacks(old(command)),
        *final(r) == *final(command);

#[verus::trusted]
pub uninterp spec fn errno(error: &io::Error) -> Option<i32>;

#[verus::trusted]
pub assume_specification[io::Error::raw_os_error](error: &io::Error) -> (r: Option<i32>)
    ensures r == errno(error);

#[verus::trusted]
pub open spec fn exec_returned(before:&Command,after:&Command,error:&io::Error) -> bool {
    &&& readable(after) == readable(before)
    &&& program(after) == program(before) && first(after) == first(before) && tail(after) == tail(before)
    &&& rejected(before) ==> rejected(after) && errno(error) is None
}

// This specification only describes returns. Replacement and an escaping
// panic have no Rust error value at this call site.
#[verus::trusted]
pub assume_specification[<Command as CommandExt>::exec](command: &mut Command) -> (error: io::Error)
    ensures exec_returned(old(command),final(command),&error);

}
