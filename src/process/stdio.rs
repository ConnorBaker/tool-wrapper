//! Keep Rust's internal spawn allocation above the standard descriptors.

#[cfg(verus_keep_ghost)]
use super::inheritance::{Descriptor, DescriptorTable};
#[cfg(not(verus_keep_ghost))]
use rustix::fs::{Mode, OFlags, open};
#[cfg(not(verus_keep_ghost))]
use std::{
    io,
    os::fd::{AsRawFd, OwnedFd},
    process::{Child, Command},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) enum Phase<C, E> {
        Preparing,
        Failed(u32, E),
        Started(DescriptorTable, Result<C, E>),
    }

    pub(super) open spec fn occupied(table: DescriptorTable, until: u32) -> bool {
        forall|slot: u32| slot < until ==> #[trigger] table.contains_key(slot)
    }

    pub(super) open spec fn prepared(before: DescriptorTable, at_spawn: DescriptorTable) -> bool {
        &&& occupied(at_spawn, 3)
        &&& forall|slot: u32| slot < 3 ==> {
            if #[trigger] before.contains_key(slot) {
                at_spawn[slot] == before[slot]
            } else {
                at_spawn[slot].close_on_exec
            }
        }
    }

    pub(super) open spec fn reported<C,E>(
        before: DescriptorTable, slot: u32, phase: Phase<C,E>, r: Result<C,E>,
    ) -> bool {
        match phase {
            Phase::Preparing => false,
            Phase::Failed(at,error) => slot <= at < 3 && r == Err(error),
            Phase::Started(table, reply) => prepared(before,table) && r == reply,
        }
    }
}

proof_trait! {
    trait Slots {
        spec {
            spec fn table(&self) -> DescriptorTable;
            spec fn phase(&self) -> Phase<Self::Child,Self::Error>;
            spec fn descriptor(owner: Self::Owner) -> (u32, Descriptor);
        }
        type Owner;
        type Child;
        type Error;
        fn reserve(&mut self, slot: u32) -> (r: Result<Option<Self::Owner>, Self::Error>) {
            requires slot < 3, occupied(old(self).table(),slot), old(self).phase() is Preparing,
            ensures match r {
                Err(error) => final(self).table() == old(self).table() && final(self).phase() == Phase::Failed(slot,error),
                Ok(None) => old(self).table().contains_key(slot) && final(self).table() == old(self).table()
                    && final(self).phase() is Preparing,
                Ok(Some(owner)) => {
                    let (actual,file) = Self::descriptor(owner);
                    &&& actual == slot && file.close_on_exec
                    &&& !old(self).table().contains_key(slot)
                    &&& final(self).table() == old(self).table().insert(slot,file)
                    &&& final(self).phase() is Preparing
                },
            },
        }
        fn release(&mut self, owner: Self::Owner) -> (r: ()) {
            requires old(self).table().contains_pair(Self::descriptor(owner).0, Self::descriptor(owner).1),
            ensures final(self).table() == old(self).table().remove(Self::descriptor(owner).0),
                final(self).phase() == old(self).phase(),
        }
        fn launch(&mut self) -> (r: Result<Self::Child,Self::Error>) {
            requires occupied(old(self).table(),3), old(self).phase() is Preparing,
            ensures final(self).table() == old(self).table(), final(self).phase() == Phase::Started(old(self).table(),r),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot <= 3, occupied(old(io).table(),slot), old(io).phase() is Preparing,
    ensures final(io).table() == old(io).table(), reported(old(io).table(),slot,final(io).phase(),r),
    decreases 3 - slot as int,
))]
pub(super) fn protect<S: Slots>(io: &mut S, slot: u32) -> Result<S::Child, S::Error> {
    if slot == 3 {
        return io.launch();
    }
    let owner = io.reserve(slot)?;
    let next = slot + 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(occupied(io.table(),next)) by {
            assert forall|fd: u32| fd < next implies #[trigger] io.table().contains_key(fd) by {
                if fd < slot { assert(old(io).table().contains_key(fd)); }
            }
        }
    }
    let reply = protect(io, next);
    if let Some(owner) = owner {
        #[cfg(verus_keep_ghost)]
        proof! {
            let (held, file) = S::descriptor(owner);
            assert(io.table().contains_pair(held,file));
            assert(io.table().remove(held) =~= old(io).table());
        }
        io.release(owner);
    }
    reply
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn spawn(command: &mut Command) -> io::Result<Child> {
    protect(&mut Native(command), 0)
}

#[cfg(not(verus_keep_ghost))]
const CONFLICT: &str = "standard descriptor table changed during launch";

#[cfg(not(verus_keep_ghost))]
struct Native<'a>(&'a mut Command);

#[cfg(not(verus_keep_ghost))]
impl Slots for Native<'_> {
    type Error = io::Error;
    type Owner = OwnedFd;
    type Child = Child;

    fn reserve(&mut self, slot: u32) -> io::Result<Option<OwnedFd>> {
        // SAFETY: F_GETFD queries the slot without changing it.
        if unsafe { libc::fcntl(slot as i32, libc::F_GETFD) } >= 0 {
            return Ok(None);
        }
        let error = io::Error::last_os_error();
        if error.raw_os_error() != Some(libc::EBADF) {
            return Err(error);
        }
        let owner = open(c"/", OFlags::PATH | OFlags::CLOEXEC, Mode::empty())?;
        if owner.as_raw_fd() != slot as i32 {
            drop(owner);
            return Err(io::Error::other(CONFLICT));
        }
        Ok(Some(owner))
    }

    fn release(&mut self, owner: OwnedFd) {
        drop(owner);
    }

    fn launch(&mut self) -> io::Result<Child> {
        self.0.spawn()
    }
}
