//! Keep Rust's internal spawn allocation above the standard descriptors.

#[cfg(verus_keep_ghost)]
use super::inheritance::{DescriptorTable, Table, after_exec, retains, transitive_retention};
use super::signals::UnrestoredStop;
#[cfg(verus_keep_ghost)]
use super::{installed_open, native_pipes::ChildReceipt, std_child, std_wait::io_errno};
#[cfg(verus_keep_ghost)]
use crate::{
    native_commit,
    native_pipes::{Command as LaunchCommand, Guarded, LaunchKernel, Spawned},
    native_stdio_guard::{self as low, LaunchError},
    native_wait::Error as SpawnError,
};
use rustix::fs::{Mode, OFlags, open};
use rustix::process::Pid;
use std::os::fd::{AsRawFd, OwnedFd};
use std::{
    io,
    process::{Child, ChildStderr, ChildStdin, ChildStdout, Command},
};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::Error as SpawnError,
    process::{Child as Spawned, Command as LaunchCommand},
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, set::Set};

verus! {
    // The reply already carries the outcome. Record only where it came from.
    pub(super) enum Cut<S> {
        ReservationFailed(u32),
        Spawned(S,S),
    }

    pub(super) open spec fn occupied(table: DescriptorTable, until: u32) -> bool {
        forall|slot: u32| slot < until ==> #[trigger] table.contains_key(slot)
    }

    // Reservations fill missing slots without changing what exec inherits.
    pub(super) open spec fn same_stdio(before: DescriptorTable, after: DescriptorTable) -> bool {
        forall|fd:u32| fd < 3 ==> #[trigger] after_exec(fd,after) == after_exec(fd,before)
    }

    pub(super) open spec fn prepared(before: DescriptorTable, at_spawn: DescriptorTable) -> bool {
        occupied(at_spawn,3) && retains(before,at_spawn) && same_stdio(before,at_spawn)
    }

    pub(super) open spec fn extended(before: DescriptorTable, peers: DescriptorTable, after: DescriptorTable) -> bool {
        &&& forall|slot: u32| #[trigger] peers.contains_key(slot) ==> slot >= 3 && !before.contains_key(slot)
        &&& after == before.union_prefer_right(peers)
    }
}

// The raw probe and the returned owner supply the observations on the
// same descriptor history. A descriptor other than the requested one
// means that another thread changed the table during reservation.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot < 3, occupied(old(io).table(),slot),
    ensures match r {
        Ok(owner) => low::reserved_slot(old(io),final(io),slot,Ok(owner)),
        Err(error) => io_errno(&error) matches Some(n) &&
            forall|e:K::Error| #[trigger] e.os_errno() == Some(n) ==> low::reserved_slot(old(io),final(io),slot,Err(e)),
    },
))]
pub(super) fn reserve_slot<#[cfg(verus_keep_ghost)] K: low::Linux>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    slot: u32,
) -> io::Result<Option<OwnedFd>> {
    proof_decl! {
        let ghost table = io.table();
        let ghost known = if table.contains_key(slot) { Some(table[slot].close_on_exec) } else { None };
    }
    let probe = probe_slot(
        slot,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(known)),
    );
    #[cfg(verus_keep_ghost)]
    io.record_standard_probe(
        slot,
        verus_exec_expr!(Ghost(match &probe {
            Ok(flags) => Ok(*flags),
            Err(error) => Err(io_errno(error).unwrap()),
        })),
    );
    match probe {
        Ok(_) => return Ok(None),
        Err(error) if !super::caller::closed_slot(error.raw_os_error()) => return Err(error),
        Err(_) => {}
    }
    proof_decl! { let ghost checked = *io; }
    let opened = open_placeholder(
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(table.dom())),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(slot)),
    );
    #[cfg(verus_keep_ghost)]
    io.record_standard_open(
        slot,
        verus_exec_expr!(Ghost(match &opened {
            Ok(owner) => Ok(low::placeholder(owner)),
            Err(error) => Err(io_errno(error).unwrap()),
        })),
    );
    proof! { crate::native_commit::retain(old(io),&checked,io); }
    let owner = opened?;
    if owner.as_raw_fd() != slot as i32 {
        retire_placeholder(owner);
        #[cfg(verus_keep_ghost)]
        unreachable!();
        #[cfg(not(verus_keep_ghost))]
        return Err(io::Error::other(CONFLICT));
    }
    Ok(Some(owner))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot <= 3, old(io).reserved(slot), occupied(old(io).kernel.table(),slot), old(command).setup is Some,
    ensures extended(old(io).kernel.table(),Guarded::<K>::returned(r),final(io).kernel.table()),
        Guarded::<K>::scope(old(io),final(io),final(cut)@,r),
        match final(cut)@ {
            Cut::ReservationFailed(at) => slot <= at < 3 && r is Err && *final(command) == *old(command),
            Cut::Spawned(before,after) => prepared(old(io).kernel.table(),before.kernel.table())
                && Guarded::<K>::same_command(old(command),final(command))
                && crate::native_pipes::command_returned(old(command),&before.kernel,&after.kernel,before.entry@,after.issued@,r),
        },
    decreases 3 - slot as int,
))]
pub(super) fn protect<#[cfg(verus_keep_ghost)] K: LaunchKernel<Error = SpawnError>>(
    #[cfg(verus_keep_ghost)] io: &mut Guarded<K>,
    command: &mut LaunchCommand,
    slot: u32,
    #[cfg(verus_keep_ghost)] cut: &mut Ghost<Cut<Guarded<K>>>,
) -> Result<Spawned, SpawnError> {
    if slot == 3 {
        #[cfg(verus_keep_ghost)]
        let reply = io.launch(command);
        #[cfg(not(verus_keep_ghost))]
        let reply = spawn_at_boundary(command);
        proof! { *cut = Ghost(Cut::Spawned(*old(io),*io)); }
        return reply;
    }
    let owner = match reserve_slot(
        #[cfg(verus_keep_ghost)]
        &mut io.kernel,
        slot,
    ) {
        Ok(owner) => owner,
        Err(error) => {
            #[cfg(verus_keep_ghost)]
            let error = SpawnError::from_errno(error.raw_os_error().unwrap());
            #[cfg(verus_keep_ghost)]
            proof! {
                *cut = Ghost(Cut::ReservationFailed(slot));
                Guarded::<K>::no_peers(old(io).kernel.table(),error);
            }
            return Err(error);
        }
    };
    let next = slot + 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|fd: u32| fd < next implies #[trigger] io.kernel.table().contains_key(fd) by {
            if fd < slot { assert(old(io).kernel.table().contains_key(fd)); }
        }
    }
    proof_decl! { let ghost held = *io; }
    let reply = protect(
        #[cfg(verus_keep_ghost)]
        io,
        command,
        next,
        #[cfg(verus_keep_ghost)]
        cut,
    );
    proof_decl! { let ghost used = *io; }
    if let Some(owner) = owner {
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = low::placeholder(&owner).0;
            let file = held.kernel.table()[slot];
            let peers = Guarded::<K>::returned(reply);
            assert(!peers.contains_key(slot));
            assert(io.kernel.table().contains_pair(slot,file));
            assert(io.kernel.table().remove(slot) =~= old(io).kernel.table().union_prefer_right(peers));
            assert forall|fd: u32| #[trigger] peers.contains_key(fd) implies
                fd >= 3 && !old(io).kernel.table().contains_key(fd) by {
                assert(fd != slot);
            }
        }
        #[cfg(verus_keep_ghost)]
        let fd = owner.as_raw_fd();
        retire_placeholder(owner);
        #[cfg(verus_keep_ghost)]
        low::close_owned(&mut io.kernel, fd);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        native_commit::retain(&old(io).kernel,&held.kernel,&used.kernel);
        native_commit::retain(&old(io).kernel,&used.kernel,&io.kernel);
        if let Cut::Spawned(at,returned) = cut@ {
            native_commit::retain(&old(io).kernel,&held.kernel,&at.kernel);
            native_commit::retain(&returned.kernel,&used.kernel,&io.kernel);
            let before = old(io).kernel.table();
            let reserved = held.kernel.table();
            transitive_retention(before,reserved,at.kernel.table());
            assert forall|fd:u32| fd < 3 implies #[trigger] after_exec(fd,at.kernel.table()) == after_exec(fd,before) by {
                assert(after_exec(fd,at.kernel.table()) == after_exec(fd,reserved));
            }
        }
    }
    reply
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn spawn(command: &mut Command) -> io::Result<Child> {
    protect(command, 0)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(child) ==> std_child::pid(&child) > 0 && std_child::spawned_from(&child,old(command)),
        std_child::observed_spawn(old(command),final(command),r),
        crate::std_command::callbacks(final(command)) == crate::std_command::callbacks(old(command)),
        crate::std_command::process_group(final(command)) == crate::std_command::process_group(old(command)),
))]
fn spawn_at_boundary(command: &mut Command) -> io::Result<Child> {
    command.spawn()
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(field =>
    ensures std_child::input_slot(*field) == std_child::pipes(old(child)).0,
        std_child::pipes(final(child)) == (
            std_child::input_slot(*final(field)),
            std_child::pipes(old(child)).1, std_child::pipes(old(child)).2),
        std_child::pid(final(child)) == std_child::pid(old(child)),
        std_child::fork_point(final(child)) == std_child::fork_point(old(child)),
        std_child::launch_configuration(final(child)) == std_child::launch_configuration(old(child)),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
fn input_field(child: &mut Child) -> &mut Option<ChildStdin> {
    &mut child.stdin
}

pub(super) struct Supervised<M, E> {
    pub(super) handle: Child,
    #[cfg(verus_keep_ghost)]
    pub(super) receipt: Ghost<ChildReceipt>,
    pub(super) watched: M,
    pub(super) unrestored_stop: Option<UnrestoredStop<E>>,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires receipt@.owns(&child),
    ensures r.receipt@ == receipt@.without_input(), r.receipt@.owns(&r.handle),
        std_child::launch_configuration(&r.handle) == std_child::launch_configuration(&child),
        r.watched == *watched, r.unrestored_stop is None,
))]
pub(super) fn admit<M: Copy, E>(
    mut child: Child,
    watched: &M,
    #[cfg(verus_keep_ghost)] receipt: Ghost<ChildReceipt>,
) -> Supervised<M, E> {
    proof_decl! { let ghost before = child; }
    drop(input_field(&mut child).take());
    proof! { receipt@.closed_input_of(&before,&child); }
    Supervised {
        handle: child,
        #[cfg(verus_keep_ghost)]
        receipt: verus_exec_expr!(Ghost(receipt@.without_input())),
        watched: *watched,
        unrestored_stop: None,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(fields =>
    ensures (*fields.0 is Some) == (std_child::pipes(child).1 is Some),
        (*fields.1 is Some) == (std_child::pipes(child).2 is Some),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
fn output_fields(child: &Child) -> (&Option<ChildStdout>, &Option<ChildStderr>) {
    (&child.stdout, &child.stderr)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (std_child::pipes(child).1 is Some || std_child::pipes(child).2 is Some),
))]
pub(super) fn has_output(child: &Child) -> bool {
    let (out, err) = output_fields(child);
    out.is_some() || err.is_some()
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures std_child::number(r) == std_child::pid(child),
))]
pub(super) fn child_pid(child: &Child) -> Pid {
    Pid::from_child(child)
}

// Raw standard slots may be vacant and cannot be passed as borrowed owners.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot < 3,
    ensures match r {
        Ok(status) => known@ matches Some(cloexec) && status == if cloexec { 1u32 } else { 0u32 },
        Err(error) => io_errno(&error) matches Some(code)
            && 0 < code <= 4095 && (code == 9 ==> known@ is None),
    },
))]
pub(super) fn probe_slot(
    slot: u32,
    #[cfg(verus_keep_ghost)] known: Ghost<Option<bool>>,
) -> io::Result<u32> {
    let status = super::caller::descriptor_flags(slot as i32);
    if status >= 0 {
        Ok(status as u32)
    } else {
        Err(io::Error::last_os_error())
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires vacant@ < 3, !live@.contains(vacant@),
        forall|slot:u32| slot < vacant@ ==> live@.contains(slot),
    ensures match r {
        Ok(owner) => installed_open::slot(&owner) == vacant@,
        Err(error) => io_errno(&error) matches Some(code) && 0 < code <= 4095,
    },
))]
pub(super) fn open_placeholder(
    #[cfg(verus_keep_ghost)] live: Ghost<Set<u32>>,
    #[cfg(verus_keep_ghost)] vacant: Ghost<u32>,
) -> io::Result<OwnedFd> {
    Ok(open(c"/", OFlags::PATH | OFlags::CLOEXEC, Mode::empty())?)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn retire_placeholder(owner: OwnedFd) {
    drop(owner);
}

#[cfg(not(verus_keep_ghost))]
const CONFLICT: &str = "standard descriptor table changed during launch";
