//! Linux open-file descriptions at the scratch release boundary.

use crate::cleanup::{Cleanup, LeasePhase, Observation, Reopen};
use crate::file_identity::FileIdentity;
use crate::inheritance::{Descriptor, DescriptorTable};
use acquisition::removal::tree as traversal;
pub(crate) use traversal::{Branch, named_admitted, named_outside, named_tree, run_named};
use vstd::prelude::*;

pub(crate) mod named_cleanup {
    use crate::cleanup::{Tree, pruned};
    use vstd::prelude::*;

    verus! {
        pub(crate) trait NamedRemoval: Sized {
            // Filesystem lookup of these bytes keeps the admitted root binding.
            spec fn stable_binding(&self, path:Seq<u8>) -> bool;
            spec fn tree(&self) -> Option<Tree>;
            spec fn outside(&self) -> Tree;
            spec fn sampled(&self) -> Option<Seq<u8>>;

            fn remove_dir_all(&mut self, path:&[u8]) -> (r:Result<(),i32>)
                requires !path@.contains(0), old(self).stable_binding(path@), old(self).tree() is Some,
                ensures final(self).sampled() == Some(path@), final(self).outside() == old(self).outside(),
                    pruned(old(self).tree().unwrap(),final(self).tree(),r);
        }

        pub(crate) open spec fn ready<R:NamedRemoval>(scope:&R,path:Seq<u8>) -> bool {
            !path.contains(0) && scope.stable_binding(path) && scope.tree() is Some
        }

        pub(crate) open spec fn removed<R:NamedRemoval>(
            before:&R, after:&R, path:Seq<u8>, reply:Result<(),i32>,
        ) -> bool {
            retired(before,after,path) && pruned(before.tree().unwrap(),after.tree(),reply)
        }

        pub(crate) open spec fn retired<R:NamedRemoval>(before:&R,after:&R,path:Seq<u8>) -> bool {
            &&& after.sampled() == Some(path)
            &&& after.outside() == before.outside()
            &&& after.tree() matches Some(tree) ==> tree.subset_of(before.tree().unwrap())
        }
    }
}

verus! {
    struct OFlags;
    impl OFlags {
        const RDONLY:u32 = include!(concat!(env!("RUST_SCRATCH"),"/O_RDONLY.rs"));
        const DIRECTORY:u32 = include!(concat!(env!("RUST_SCRATCH"),"/O_DIRECTORY.rs"));
        const NOFOLLOW:u32 = include!(concat!(env!("RUST_SCRATCH"),"/O_NOFOLLOW.rs"));
        const CLOEXEC:u32 = include!(concat!(env!("RUST_SCRATCH"),"/O_CLOEXEC.rs"));
        const LARGEFILE:u32 = include!(concat!(env!("RUST_SCRATCH"),"/O_LARGEFILE.rs"));
    }
    const LOCK_EX:u32 = include!(concat!(env!("RUST_SCRATCH"),"/LOCK_EX.rs"));
    const LOCK_NB:u32 = include!(concat!(env!("RUST_SCRATCH"),"/LOCK_NB.rs"));
    const EINTR:i32 = include!(concat!(env!("RUST_SCRATCH"),"/EINTR.rs"));
    const EWOULDBLOCK:i32 = include!(concat!(env!("RUST_SCRATCH"),"/EWOULDBLOCK.rs"));

    struct Owner { slot:u32, description:i64, inode:FileIdentity }
    #[derive(Clone,Copy)]
    enum At<'a> { Cwd, Held(&'a Owner) }
    spec fn valid(table:DescriptorTable, at:At) -> bool {
        match at { At::Cwd=>true, At::Held(owner)=>live(table,*owner) }
    }
    spec fn base(at:At)->Option<u32> {match at {At::Cwd=>None,At::Held(owner)=>Some(owner.slot)}}
    struct Open {base:Option<u32>, path:Seq<u8>, flags:u32, mode:u32, answer:Result<(u32,int,FileIdentity),i32>}
    spec fn attempted<F:File>(at:At,path:Seq<u8>,flags:u32,mode:u32,r:Result<F,i32>) -> Open {
        Open {base:base(at),path,flags,mode,answer:match r {Ok(f)=>Ok((f.slot(),f.description(),f.identity())),Err(e)=>Err(e)}}
    }
    spec fn fresh<F:File>(table:DescriptorTable, f:F)->bool {
        &&& !table.contains_key(f.slot())
        &&& forall|slot:u32| #[trigger] table.contains_key(slot) ==> table[slot].description!=f.description()
    }
    spec fn live(table:DescriptorTable, owner:Owner) -> bool {
        table.contains_key(owner.slot) && table[owner.slot].description == owner.description
    }
    spec fn lock_reply(raw:Result<(),i32>) -> Result<bool,i32> {
        match raw { Ok(()) => Ok(true), Err(e) if e == EWOULDBLOCK => Ok(false), Err(e) => Err(e) }
    }
    trait File:traversal::RemovalOwner {
        spec fn slot(&self) -> u32;
        // The conflicting lock holder, if any, at this particular flock call.
        spec fn blocker(&self) -> Option<int>;
        fn binding_at(&mut self,path:&[u8])->(r:Result<Option<FileIdentity>,i32>)
            requires old(self).observation() == Observation::Open(Ok(old(self).identity())), old(self).locked(),
            ensures final(self).identity()==old(self).identity(), final(self).description()==old(self).description(), final(self).locked(),
                final(self).requested_path()==path@,
                final(self).observation() matches Observation::Path(answer,tree) && answer==r &&
                    (r==Ok(Some(final(self).identity())) ==> tree is Some && !path@.contains(0u8));
        spec fn errno(&self) -> i32;
        fn last_os_error(&self) -> (e:i32) ensures e == self.errno();
        fn flock(&mut self, flags:u32) -> (raw:i32)
            requires old(self).observation() is Ready, !old(self).locked(),
            ensures raw == -1 || raw == 0, final(self).identity()==old(self).identity(), final(self).description()==old(self).description(),
                flags == LOCK_EX ==> final(self).locked() == (raw == 0),
                flags == (LOCK_EX | LOCK_NB) ==> {
                    let r = if raw == -1 {Err(final(self).errno())} else {Ok(())};
                    &&& final(self).observation() == Observation::Lock(lock_reply(r))
                    &&& final(self).locked() == (r is Ok)
                    &&& (old(self).blocker() matches Some(other) && other != old(self).description()) ==> r is Err
                    &&& r == Err(EWOULDBLOCK) ==> (old(self).blocker() matches Some(other) && other != old(self).description())
                };
    }
    trait Linux {
        type File:File;
        spec fn table(&self) -> DescriptorTable;
        spec fn closes(&self) -> Seq<u32>;
        spec fn interrupts(&self) -> nat;
        spec fn last_open(&self) -> Open;
        fn openat(&mut self, at:At, path:&[u8], flags:u32, mode:u32) -> (r:Result<Self::File,i32>)
            requires valid(old(self).table(),at),
            ensures final(self).last_open() == attempted(at,path@,flags,mode,r),
                final(self).closes() == old(self).closes(),
                match r {
                    Err(e) => final(self).table() == old(self).table() &&
                        (e == EINTR ==> final(self).interrupts() < old(self).interrupts()),
                    Ok(f) => {
                        &&& fresh(old(self).table(),f)
                        &&& final(self).table() == old(self).table().insert(f.slot(),Descriptor {
                            description:f.description(),close_on_exec: flags & OFlags::CLOEXEC != 0,
                        })
                        &&& ((at matches At::Held(_)) && path@ == b"."@ && flags == (OFlags::RDONLY | OFlags::DIRECTORY |
                             OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::LARGEFILE) && mode == 0) ==> f.identity() == at->Held_0.inode
                        &&& f.observation() is Ready && !f.locked()
                    }
                };
        fn close(&mut self, slot:u32) -> (raw:i32)
            requires old(self).table().contains_key(slot),
            ensures final(self).table() == old(self).table().remove(slot),
                final(self).closes() == old(self).closes().push(slot);
    }
}

#[verus_spec(r =>
    requires valid(old(io).table(),at),
    ensures final(io).last_open()==attempted(at,path@,flags | OFlags::LARGEFILE,mode,r),
        final(io).closes() == old(io).closes(), match r {
        Err(e) => e != EINTR && final(io).table() == old(io).table(),
        Ok(f) => {
            &&& valid(final(io).table(),at) && fresh(old(io).table(),f)
            &&& final(io).table() == old(io).table().insert(f.slot(),Descriptor {description:f.description(),close_on_exec:flags & OFlags::CLOEXEC != 0})
            &&& !old(io).table().contains_key(f.slot())
            &&& (at is Held) && path@ == b"."@ && flags == (OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC) && mode == 0 ==> f.identity() == at->Held_0.inode
            &&& f.observation() is Ready && !f.locked()
        }
    },
)]
fn retry_open<K: Linux>(
    io: &mut K,
    at: At,
    path: &[u8],
    flags: u32,
    mode: u32,
) -> Result<K::File, i32> {
    #[verus_spec(
        invariant io.table() == old(io).table(), io.closes() == old(io).closes(), valid(io.table(),at),
        decreases io.interrupts(),
    )]
    loop {
        proof! {
            let large = OFlags::LARGEFILE;
            let cloexec = OFlags::CLOEXEC;
            assert(OFlags::LARGEFILE & OFlags::CLOEXEC == 0) by(compute);
            assert(((flags | large) & cloexec) == (flags & cloexec)) by(bit_vector) requires large & cloexec == 0;
        }
        include!(concat!(env!("RUST_SCRATCH"), "/retry.rs"));
    }
}

#[verus_spec(r =>
    requires valid(old(io).table(),at),
    ensures final(io).last_open()==attempted(at,path@,OFlags::RDONLY|OFlags::DIRECTORY|OFlags::NOFOLLOW|OFlags::CLOEXEC|OFlags::LARGEFILE,0,r),
        final(io).closes()==old(io).closes(), valid(final(io).table(),at), match r {
        Err(e) => e != EINTR && final(io).table()==old(io).table(),
        Ok(f) => fresh(old(io).table(),f) &&
            final(io).table()==old(io).table().insert(f.slot(),Descriptor {description:f.description(),close_on_exec:true}) &&
            ((at is Held) && path@==b"."@ ==> f.identity()==at->Held_0.inode) && f.observation() is Ready && !f.locked(),
    },
)]
fn open_directory<K: Linux>(io: &mut K, at: At, path: &[u8]) -> Result<K::File, i32> {
    proof! {
        assert(((OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC) & OFlags::CLOEXEC) != 0) by(compute);
    }
    include!(concat!(env!("RUST_SCRATCH"), "/open.rs"))
}

enum TryLockError {
    WouldBlock,
    Error(i32),
}

#[verus_spec(r =>
    requires old(file).observation() is Ready, !old(file).locked(),
    ensures final(file).description()==old(file).description(), final(file).identity()==old(file).identity(),
        match r {
            Ok(()) => final(file).locked() && final(file).observation() == Observation::Lock(Ok(true))
                && !(old(file).blocker() matches Some(other) && other != old(file).description()),
            Err(TryLockError::WouldBlock) => !final(file).locked() && final(file).observation() == Observation::Lock(Ok(false))
                && (old(file).blocker() matches Some(other) && other != old(file).description()),
            Err(TryLockError::Error(e)) => !final(file).locked() && e != EWOULDBLOCK && final(file).observation() == Observation::Lock(Err(e)),
        },
)]
fn std_try_lock<F: File>(file: &mut F) -> Result<(), TryLockError> {
    include!(concat!(env!("RUST_SCRATCH"), "/flock.rs"))
}

verus! {
    struct LockedDirectory<'a,F> { file:F, path:&'a [u8] }
    impl<F:File> Cleanup for LockedDirectory<'_,F> {
        type Error=i32;
        closed spec fn identity(&self)->FileIdentity {self.file.identity()}
        closed spec fn description(&self)->int {self.file.description()}
        closed spec fn locked(&self)->bool {self.file.locked()}
        closed spec fn bound(&self)->bool {self.file.requested_path()==self.path@ && !self.path@.contains(0u8)}
        closed spec fn observation(&self)->Observation<i32>{self.file.observation()}
        fn try_lock(&mut self)->(r:Result<bool,i32>) {self.probe()}
        fn opened_identity(&mut self)->(r:Result<FileIdentity,i32>) {self.file.opened_identity()}
        fn path_identity(&mut self)->(r:Result<Option<FileIdentity>,i32>) {self.named_binding()}
        fn remove(&mut self)->(r:Result<(),i32>) {self.named_removal()}
    }

    impl<F:File> LockedDirectory<'_,F> {
        fn named_binding(&mut self)->(r:Result<Option<FileIdentity>,i32>)
            requires old(self).locked(),old(self).observation()==Observation::Open(Ok(old(self).identity())),
            ensures final(self).file.requested_path()==old(self).path@,final(self).path==old(self).path,
                final(self).locked(),final(self).identity()==old(self).identity(),final(self).description()==old(self).description(),
                final(self).observation() matches Observation::Path(answer,tree) && answer==r &&
                    (r==Ok(Some(old(self).identity())) ==> tree is Some && final(self).bound()),
        {include!(concat!(env!("RUST_SCRATCH"),"/release_binding.rs"))}
        fn named_removal(&mut self)->(r:Result<(),i32>)
            requires old(self).locked(),old(self).bound(),
                old(self).observation() matches Observation::Path(Ok(Some(id)),Some(_)) && id==old(self).identity(),
            ensures final(self).file.requested_path()==old(self).path@,final(self).path==old(self).path,
                final(self).locked(),final(self).identity()==old(self).identity(),final(self).description()==old(self).description(),
                final(self).observation() matches Observation::Remove(target,reply,before,after) && target==old(self).identity() &&
                    reply==r && before==old(self).observation()->Path_1->Some_0 && crate::cleanup::pruned(before,after,r),
        {include!(concat!(env!("RUST_SCRATCH"),"/release_remove.rs"))}
        fn probe(&mut self)->(r:Result<bool,i32>)
            requires old(self).observation() is Ready, !old(self).locked(),
            ensures final(self).identity()==old(self).identity(), final(self).description()==old(self).description(),
                final(self).observation()==Observation::Lock(r), final(self).locked()==(r==Ok(true)),
                (old(self).file.blocker() matches Some(other) && other!=old(self).description()) ==> r != Ok(true),
                r == Ok(false) ==> (old(self).file.blocker() matches Some(other) && other!=old(self).description()),
        {
            include!(concat!(env!("RUST_SCRATCH"),"/probe.rs"))
        }
    }
    struct ScratchLease<'a,K> { kernel:K, path:&'a [u8], stage:Ghost<LeasePhase<i32>> }
    impl<'a,K:Linux> ScratchLease<'a,K> {
        fn independent(&mut self,lease:&Owner)->(r:Result<LockedDirectory<'a,K::File>,i32>)
            requires live(old(self).kernel.table(),*lease),
            ensures live(final(self).kernel.table(),*lease), final(self).kernel.closes()==old(self).kernel.closes(),
                match r {
                    Ok(d) => d.path==old(self).path && d.file.identity()==lease.inode &&
                        d.file.description()!=lease.description && d.file.observation() is Ready && !d.file.locked() &&
                        !old(self).kernel.table().contains_key(d.file.slot()) &&
                        final(self).kernel.table()==old(self).kernel.table().insert(d.file.slot(),Descriptor {description:d.file.description(),close_on_exec:true}),
                    Err(e) => e!=EINTR && final(self).kernel.table()==old(self).kernel.table(),
                },
        {
            include!(concat!(env!("RUST_SCRATCH"),"/independent.rs"))
        }
        fn relinquish(&mut self,lease:Owner)
            requires live(old(self).kernel.table(),lease),
            ensures final(self).kernel.table()==old(self).kernel.table().remove(lease.slot),
                final(self).kernel.closes()==old(self).kernel.closes().push(lease.slot),
        {
            include!(concat!(env!("RUST_SCRATCH"),"/relinquish.rs"))
        }
    }
    impl<'a,K:Linux> Reopen for ScratchLease<'a,K> {
        type Lease=Owner;
        type Directory=LockedDirectory<'a,K::File>;
        closed spec fn identity(lease:Owner)->FileIdentity {lease.inode}
        closed spec fn description(lease:Owner)->int {lease.description as int}
        closed spec fn owns(&self,lease:Owner)->bool {live(self.kernel.table(),lease)}
        closed spec fn phase(&self)->LeasePhase<i32> {self.stage@}
        fn independent(&mut self,lease:&Owner)->(r:Result<Self::Directory,i32>) {
            let result=ScratchLease::independent(self,lease);
            proof {self.stage=Ghost(LeasePhase::Reopened(lease.inode,match result {Ok(_)=>Ok(()),Err(e)=>Err(e)}));}
            result
        }
        fn relinquish(&mut self,lease:Owner) {
            ScratchLease::relinquish(self,lease);
            proof {self.stage=Ghost(LeasePhase::Released(lease.inode,old(self).stage@->Reopened_1));}
        }
    }
}

#[verus_spec(
    requires live(old(io).table(),owner),
    ensures final(io).table()==old(io).table().remove(owner.slot),
        final(io).closes()==old(io).closes().push(owner.slot),
)]
fn close_owned<K: Linux>(io: &mut K, owner: Owner) {
    close_slot(io, owner.slot);
}

#[verus_spec(
    requires old(io).table().contains_key(slot),
    ensures final(io).table()==old(io).table().remove(slot),
        final(io).closes()==old(io).closes().push(slot),
)]
fn close_slot<K: Linux>(io: &mut K, slot: u32) {
    include!(concat!(env!("RUST_SCRATCH"), "/close.rs"));
}

#[path = "scratch_acquire.rs"]
mod acquisition;

#[path = "scratch_public.rs"]
mod public;
