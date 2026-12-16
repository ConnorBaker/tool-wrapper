//! Keep Rust's internal spawn allocation above the standard descriptors.

#[cfg(verus_keep_ghost)]
use super::inheritance::{Descriptor, DescriptorTable, retains, transitive_retention};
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
        &&& occupied(at_spawn, 3) && retains(before,at_spawn)
        &&& forall|slot: u32| slot < 3 ==> {
            if #[trigger] before.contains_key(slot) {
                at_spawn[slot] == before[slot]
            } else {
                at_spawn[slot].close_on_exec
            }
        }
    }

    pub(super) open spec fn extended(before: DescriptorTable, peers: DescriptorTable, after: DescriptorTable) -> bool {
        &&& forall|slot: u32| #[trigger] peers.contains_key(slot) ==> slot >= 3 && !before.contains_key(slot)
        &&& after == before.union_prefer_right(peers)
    }

    pub(super) proof fn no_peers(table: DescriptorTable)
        ensures extended(table,Map::empty(),table),
    {
        assert(table.union_prefer_right(Map::empty()) =~= table);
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
    trait Reservation: Sized {
        spec {
            spec fn ready(&self, slot: u32) -> bool;
            spec fn missing(origin: &Self, current: &Self, slot: u32) -> bool;
            spec fn finished(origin: &Self, current: &Self, slot: u32,
                result: Result<Option<Self::Owner>, Self::Error>) -> bool;
            spec fn slot(owner: Self::Owner) -> i32;
            spec fn vacant(error: &Self::Error) -> bool;
        }
        type Owner;
        type Error;

        fn probe(&mut self, slot: u32) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(slot),
            ensures match r {
                Ok(()) => Self::finished(old(self),final(self),slot,Ok(None)),
                Err(error) if Self::vacant(&error) => Self::missing(old(self),final(self),slot),
                Err(error) => Self::finished(old(self),final(self),slot,Err(error)),
            },
        }
        fn open_root(&mut self, #[cfg(verus_keep_ghost)] slot: u32, #[cfg(verus_keep_ghost)] origin: Ghost<Self>) -> (r: Result<Self::Owner, Self::Error>) {
            requires Self::missing(&origin@,old(self),slot),
            ensures match r {
                Ok(owner) => Self::slot(owner) == slot
                    && Self::finished(&origin@,final(self),slot,Ok(Some(owner))),
                Err(error) => Self::finished(&origin@,final(self),slot,Err(error)),
            },
        }
        fn number(owner: &Self::Owner) -> (r: i32) {
            ensures r == Self::slot(*owner),
        }
        fn is_missing(error: &Self::Error) -> (r: bool) {
            ensures r == Self::vacant(error),
        }
        fn conflict(&mut self, owner: Self::Owner) -> (r: Self::Error) {
            requires false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(slot), slot < 3,
    ensures R::finished(old(io),final(io),slot,r),
))]
pub(super) fn reserve_slot<R: Reservation>(
    io: &mut R,
    slot: u32,
) -> Result<Option<R::Owner>, R::Error> {
    proof_decl! { let ghost origin = *io; }
    match io.probe(slot) {
        Ok(()) => return Ok(None),
        Err(error) if !R::is_missing(&error) => return Err(error),
        Err(_) => {}
    }
    let owner = io.open_root(
        #[cfg(verus_keep_ghost)]
        slot,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(origin)),
    )?;
    if R::number(&owner) != slot as i32 {
        return Err(io.conflict(owner));
    }
    Ok(Some(owner))
}

proof_trait! {
    trait Slots {
        spec {
            spec fn table(&self) -> DescriptorTable;
            spec fn reserved(&self, count:u32) -> bool;
            spec fn phase(&self) -> Phase<Self::Child,Self::Error>;
            spec fn descriptor(owner: Self::Owner) -> (u32, Descriptor);
            spec fn peers(child: Self::Child) -> DescriptorTable;
            spec fn admitted(command: &Self::Command) -> bool;
            spec fn same_command(before: &Self::Command, after: &Self::Command) -> bool;
            spec fn history(&self) -> Self::History;
            spec fn preserves(before: &Self, after: &Self) -> bool;
            proof fn compose(before: &Self, during: &Self, after: &Self)
                requires Self::preserves(before,during), Self::preserves(during,after),
                ensures Self::preserves(before,after);
            spec fn launched(command: Self::Command, table: DescriptorTable, start: Self::History, end: Self::History,
                reply: Result<Self::Child,Self::Error>) -> bool;
        }
        type Owner;
        type Child;
        type Command;
        type Error;
        type History;
        fn reserve(&mut self, slot: u32) -> (r: Result<Option<Self::Owner>, Self::Error>) {
            requires slot < 3, old(self).reserved(slot), occupied(old(self).table(),slot), old(self).phase() is Preparing,
            ensures Self::preserves(old(self),final(self)), r is Ok ==> final(self).reserved((slot+1) as u32),
                final(self).history() == old(self).history(), match r {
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
                Self::preserves(old(self),final(self)),
                final(self).phase() == old(self).phase(),
                final(self).history() == old(self).history(),
        }
        fn launch(&mut self, command: &mut Self::Command) -> (r: Result<Self::Child,Self::Error>) {
            requires old(self).reserved(3), occupied(old(self).table(),3), old(self).phase() is Preparing, Self::admitted(old(command)),
            ensures extended(old(self).table(),
                    match r { Ok(child) => Self::peers(child), Err(_) => Map::empty() }, final(self).table()),
                Self::preserves(old(self),final(self)),
                final(self).phase() == Phase::Started(old(self).table(),r),
                Self::launched(*old(command),old(self).table(),old(self).history(),final(self).history(),r),
                Self::same_command(old(command), final(command)),
        }
    }
}

verus! {
    pub(super) open spec fn returned<S: Slots + ?Sized>(r: Result<S::Child,S::Error>) -> DescriptorTable {
        match r { Ok(child) => S::peers(child), Err(_) => Map::empty() }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot <= 3, old(io).reserved(slot), occupied(old(io).table(),slot), old(io).phase() is Preparing, S::admitted(old(command)),
    ensures extended(old(io).table(),returned::<S>(r),final(io).table()),
        S::preserves(old(io),final(io)),
        *final(command) == *old(command) || S::same_command(old(command),final(command)),
        reported(old(io).table(),slot,final(io).phase(),r),
        if let Phase::Started(at,_) = final(io).phase() {
            S::same_command(old(command),final(command)) && S::launched(*old(command),at,old(io).history(),final(io).history(),r)
        } else { final(io).history() == old(io).history() },
    decreases 3 - slot as int,
))]
pub(super) fn protect<S: Slots>(
    io: &mut S,
    command: &mut S::Command,
    slot: u32,
) -> Result<S::Child, S::Error> {
    if slot == 3 {
        return io.launch(command);
    }
    let owner = match io.reserve(slot) {
        Ok(owner) => owner,
        Err(error) => {
            #[cfg(verus_keep_ghost)]
            proof! { no_peers(old(io).table()); }
            return Err(error);
        }
    };
    let next = slot + 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(occupied(io.table(),next)) by {
            assert forall|fd: u32| fd < next implies #[trigger] io.table().contains_key(fd) by {
                if fd < slot { assert(old(io).table().contains_key(fd)); }
            }
        }
    }
    proof_decl! { let ghost reserved_at = *io; let ghost reservation = (io.table(),owner); }
    let reply = protect(io, command, next);
    proof_decl! { let ghost launched_at = *io; }
    proof! { S::compose(old(io),&reserved_at,io); }
    if let Some(owner) = owner {
        #[cfg(verus_keep_ghost)]
        proof! {
            let (held, file) = S::descriptor(owner);
            let peers = returned::<S>(reply);
            assert(!peers.contains_key(held));
            assert(io.table().contains_pair(held,file));
            assert(io.table().remove(held) =~= old(io).table().union_prefer_right(peers));
            assert forall|fd: u32| #[trigger] peers.contains_key(fd) implies
                fd >= 3 && !old(io).table().contains_key(fd) by {
                assert(fd != held);
            }
        }
        io.release(owner);
        proof! { S::compose(old(io),&launched_at,io); }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Phase::Started(at, _) = io.phase() {
            let before = old(io).table();
            let reserved = reservation.0;
            assert(prepared(reserved,at));
            assert(retains(before,reserved));
            transitive_retention(before,reserved,at);
            assert forall|fd:u32| fd < 3 implies
                if #[trigger] before.contains_key(fd) {
                    at[fd] == before[fd]
                } else { at[fd].close_on_exec } by {
                if reservation.1 is Some {
                    if fd == slot {
                        assert(reserved[fd].close_on_exec);
                        assert(at[fd] == reserved[fd]);
                    } else {
                        assert(reserved.contains_key(fd) == before.contains_key(fd));
                        assert(reserved.contains_key(fd) ==> at[fd] == reserved[fd]);
                    }
                }
            }
        }
    }
    reply
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn spawn(command: &mut Command) -> io::Result<Child> {
    protect(&mut Native, command, 0)
}

#[cfg(not(verus_keep_ghost))]
const CONFLICT: &str = "standard descriptor table changed during launch";

#[cfg(not(verus_keep_ghost))]
struct Native;

#[cfg(not(verus_keep_ghost))]
impl Slots for Native {
    type Error = io::Error;
    type Owner = OwnedFd;
    type Child = Child;
    type Command = Command;
    type History = ();

    fn reserve(&mut self, slot: u32) -> io::Result<Option<OwnedFd>> {
        reserve_slot(self, slot)
    }

    fn release(&mut self, owner: OwnedFd) {
        drop(owner);
    }

    fn launch(&mut self, command: &mut Command) -> io::Result<Child> {
        command.spawn()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Reservation for Native {
    type Owner = OwnedFd;
    type Error = io::Error;

    fn probe(&mut self, slot: u32) -> io::Result<()> {
        if super::invocation::descriptor_flags(slot as i32) >= 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    fn open_root(&mut self) -> io::Result<OwnedFd> {
        Ok(open(c"/", OFlags::PATH | OFlags::CLOEXEC, Mode::empty())?)
    }

    fn number(owner: &OwnedFd) -> i32 {
        owner.as_raw_fd()
    }

    fn is_missing(error: &io::Error) -> bool {
        error.raw_os_error() == Some(libc::EBADF)
    }

    fn conflict(&mut self, owner: OwnedFd) -> io::Error {
        drop(owner);
        io::Error::other(CONFLICT)
    }
}
