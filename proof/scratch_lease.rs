//! Linux open-file descriptions at the scratch release boundary.

use crate::cleanup::{LeasePhase, Observation, Release};
use crate::file_identity::FileIdentity;
use crate::inheritance::{Descriptor, DescriptorTable};
use crate::native_commit::{self, Abi, Call, OpenRequest, Reply};
use crate::native_direct_output::close_call;
use crate::native_directory::{self, Physical};
use crate::native_dirstream::release::{drop_raw_owner, observed_close};
use crate::native_fcntl::Target;
use crate::native_fd_status;
use crate::native_metadata::{Stat, file_identity};
use crate::native_path_status::{self as status, Kernel as PathKernel};
use crate::{native_pipes::Lease, staged::OpenFile};
use acquisition::removal::tree as traversal;
pub(crate) use traversal::{
    Branch, CoordinateScope, admit_named_root, named_admitted, named_outside, named_tree,
    run_named, same_named_scope, traversal_scope,
};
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

    pub(crate) struct Owner { file:Lease }

    impl Owner {
        #[verifier::type_invariant]
        spec fn valid(self) -> bool { self.file.slot()<=i32::MAX }

        spec fn slot(&self)->u32 { self.file.slot() }
        spec fn description(&self)->int { self.file.description() }

        fn raw(&self) -> (slot:i32) ensures slot>=0, slot==self.slot() {
            proof { use_type_invariant(self); }
            self.file.raw_slot() as i32
        }
    }
    struct Open {base:Option<u32>, path:Seq<u8>, flags:u32, mode:u32, answer:Result<(u32,int),i32>}
    spec fn attempted(path:Seq<u8>,flags:u32,mode:u32,r:Result<Owner,i32>) -> Open {
        Open {base:None,path,flags,mode,answer:match r {Ok(f)=>Ok((f.slot(),f.description())),Err(e)=>Err(e)}}
    }
    spec fn fresh(table:DescriptorTable, f:Owner)->bool {
        &&& !table.contains_key(f.slot())
        &&& forall|slot:u32| #[trigger] table.contains_key(slot) ==> table[slot].description!=f.description()
    }
    spec fn live(table:DescriptorTable, owner:Owner) -> bool {
        table.contains_key(owner.slot()) && table[owner.slot()].description == owner.description()
    }
    spec fn descriptor_view<K:Physical+?Sized>(io:&K) -> DescriptorTable {native_directory::descriptors(io.slots())}
    trait Linux: Physical {
        spec fn closes(&self) -> Seq<u32>;
        spec fn interrupts(&self) -> nat;
        spec fn last_open(&self) -> Open;
        fn openat(&mut self, path:&[u8], flags:u32, mode:u32) -> (r:Result<Owner,i32>)
            ensures final(self).last_open() == attempted(path@,flags,mode,r),
                final(self).closes() == old(self).closes(), final(self).frame() == old(self).frame(),
                final(self).allocations() == old(self).allocations(),
                final(self).returning_context() == old(self).returning_context(),
                match r {
                    Err(e) => final(self).slots() == old(self).slots() &&
                        (e == EINTR ==> final(self).interrupts() < old(self).interrupts()),
                    Ok(f) => {
                        &&& fresh(descriptor_view(old(self)),f) && f.slot()<=i32::MAX
                        &&& descriptor_view(final(self)) == descriptor_view(old(self)).insert(f.slot(),Descriptor {
                            description:f.description(),close_on_exec: flags & OFlags::CLOEXEC != 0,
                        })
                        &&& final(self).slots()==old(self).slots().insert(f.slot(),final(self).slots()[f.slot()])
                    }
                };
        fn close(&mut self, slot:u32) -> (raw:i32)
            requires descriptor_view(old(self)).contains_key(slot),
            ensures descriptor_view(final(self)) == descriptor_view(old(self)).remove(slot),
                final(self).slots() == old(self).slots().remove(slot), final(self).frame() == old(self).frame(),
                final(self).allocations() == old(self).allocations(),
                final(self).returning_context() == old(self).returning_context(),
                final(self).closes() == old(self).closes().push(slot);
    }
}

#[verus_spec(r =>
    ensures final(io).last_open()==attempted(path@,flags | OFlags::LARGEFILE,mode,r),
        final(io).frame()==old(io).frame(), final(io).allocations()==old(io).allocations(),
        final(io).returning_context()==old(io).returning_context(), final(io).closes() == old(io).closes(), match r {
        Err(e) => e != EINTR && final(io).slots() == old(io).slots(),
        Ok(f) => {
            &&& fresh(descriptor_view(old(io)),f) && f.slot()<=i32::MAX
            &&& descriptor_view(final(io)) == descriptor_view(old(io)).insert(f.slot(),Descriptor {description:f.description(),close_on_exec:flags & OFlags::CLOEXEC != 0})
            &&& !descriptor_view(old(io)).contains_key(f.slot())
            &&& final(io).slots()==old(io).slots().insert(f.slot(),final(io).slots()[f.slot()])
        }
    },
)]
fn retry_open<K: Linux>(io: &mut K, path: &[u8], flags: u32, mode: u32) -> Result<Owner, i32> {
    #[verus_spec(
        invariant io.slots() == old(io).slots(), io.closes() == old(io).closes(),
            io.frame()==old(io).frame(), io.allocations()==old(io).allocations(),
            io.returning_context()==old(io).returning_context(),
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
    ensures final(io).last_open()==attempted(path@,OFlags::RDONLY|OFlags::DIRECTORY|OFlags::NOFOLLOW|OFlags::CLOEXEC|OFlags::LARGEFILE,0,r),
        final(io).closes()==old(io).closes(),
        final(io).frame()==old(io).frame(), final(io).allocations()==old(io).allocations(),
        final(io).returning_context()==old(io).returning_context(), match r {
        Err(e) => e != EINTR && final(io).slots()==old(io).slots(),
        Ok(f) => fresh(descriptor_view(old(io)),f) && f.slot()<=i32::MAX &&
            descriptor_view(final(io))==descriptor_view(old(io)).insert(f.slot(),Descriptor {description:f.description(),close_on_exec:true}) &&
            final(io).slots()==old(io).slots().insert(f.slot(),final(io).slots()[f.slot()]),
    },
)]
fn open_directory<K: Linux>(io: &mut K, path: &[u8]) -> Result<Owner, i32> {
    proof! {
        assert(((OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC) & OFlags::CLOEXEC) != 0) by(compute);
    }
    include!(concat!(env!("RUST_SCRATCH"), "/open.rs"))
}

#[verus_spec(
    requires descriptor_view(old(io)).contains_key(slot),
    ensures descriptor_view(final(io))==descriptor_view(old(io)).remove(slot),
        final(io).slots()==old(io).slots().remove(slot), final(io).frame()==old(io).frame(),
        final(io).allocations()==old(io).allocations(), final(io).returning_context()==old(io).returning_context(),
        final(io).closes()==old(io).closes().push(slot),
)]
fn close_slot<K: Linux>(io: &mut K, slot: u32) {
    include!(concat!(env!("RUST_SCRATCH"), "/close.rs"));
}

verus! {
    spec fn sampled<K:PathKernel>(before:&K,after:&K,target:Target,path:Seq<u8>,answer:Result<Stat,i32>)->bool {
        let prefix=status::History::status_history(before);
        let history=status::History::status_history(after);
        prefix.is_prefix_of(history) && status::observed(target,before.linked(),path,history.skip(prefix.len() as int),answer)
    }

    spec fn reopen_call(abi:Abi,slot:u32)->Call {
        let (number,flags)=match abi {Abi::Arm=>(56,0o2540000),Abi::X86=>(257,0o2700000)};
        Call::Open(number,Some(slot as i32),b"."@,flags,0)
    }

    spec fn owner_reply(r:Result<Owner,i32>)->Reply {
        match r {Ok(file)=>Reply::Opened(file.slot() as i32),Err(errno)=>Reply::Error(errno)}
    }

    spec fn descriptor_frame<K:Physical>(before:&K,after:&K)->bool {
        &&& after.frame()==before.frame() && after.allocations()==before.allocations()
        &&& after.returning_context()==before.returning_context()
    }

    spec fn kernel_slots<K:Physical>(io:&K)->bool {
        forall|slot:u32| #[trigger] io.slots().contains_key(slot) ==> slot<=i32::MAX
    }

    trait ReleaseKernel: Branch + PathKernel + acquisition::Blocking {
        // Observe the namespace only at cleanup, after returning opaque
        // destructors. Reframing the path performs no descriptor operation.
        fn cleanup_view(&mut self,path:&[u8],owner:&Owner)
            requires !path@.contains(0u8), live(descriptor_view(old(self)),*owner),
            ensures native_commit::unchanged_history(old(self),final(self)), native_ready(final(self),path@);

        // Live Linux lookup of "." inherits the directory object from the
        // borrowed base and allocates a fresh descriptor on success.
        fn reopen_at(&mut self,target:Target,request:OpenRequest<'_>,owner:&Owner)->(raw:i64)
            requires old(self).returning_context(), live(descriptor_view(old(self)),*owner),
                owner.slot()<=i32::MAX, request.call()==reopen_call(target.abi(),owner.slot()),
            ensures -4095<=raw<=i32::MAX, descriptor_frame(old(self),final(self)),
                native_commit::retry_attempt(old(self),final(self),request.call(),native_commit::fd_word(raw)),
                native_commit::opening(old(self),final(self),request.call(),native_commit::fd_word(raw)),
                raw>=0 ==> final(self).slots()[raw as u32].directory==old(self).slots()[owner.slot()].directory
                && Self::inode(final(self).slots()[raw as u32].descriptor.description)==Self::inode(owner.description());

        // Scope assumption on Linux's matching no-follow status observation.
        // The namespace key selected by the checked path is the live directory
        // object for this descriptor, under the documented stable finite layout.
        proof fn matched_root(&self,before:&Self,target:Target,path:Seq<u8>,file:Owner,result:Stat)
            requires native_ready(before,path), live(descriptor_view(before),file), file.slot()<=i32::MAX,
                status::unchanged(before,self), sampled(before,self,target,path,Ok(result)),
                (result.dev,result.ino)==Self::inode(file.description()),
            ensures named_admitted(self,path),
                self.frame().entries.contains_key(self.frame().scope.root.1),
                self.slots()[file.slot()].directory == Some(self.frame().entries[self.frame().scope.root.1]);
    }

    fn try_reopen<K:ReleaseKernel>(io:&mut K,target:Target,owner:&Owner,path:&[u8],flags:u32,mode:u32)
        ->(r:Result<i32,i32>)
        requires path@==b"."@,mode==0, flags==directory_flags(target.abi()),
            live(descriptor_view(old(io)),*owner), owner.slot()<=i32::MAX, old(io).returning_context(),
        ensures descriptor_frame(old(io),final(io)),
            native_commit::retry_attempt(old(io),final(io),reopen_call(target.abi(),owner.slot()),native_commit::fd_reply(r)),
            native_commit::opening(old(io),final(io),reopen_call(target.abi(),owner.slot()),native_commit::fd_reply(r)),
            r matches Ok(fd) ==> final(io).slots()[fd as u32].directory==old(io).slots()[owner.slot()].directory
                && K::inode(final(io).slots()[fd as u32].descriptor.description)==K::inode(owner.description()),
    {
        let dirfd = owner.raw();
        let abi=target.architecture();
        let (opcode,large)=match abi {
            Abi::Arm => (native_commit::arm::__NR_OPENAT,native_commit::arm::O_LARGEFILE),
            Abi::X86 => (native_commit::x86::__NR_OPENAT,native_commit::x86::O_LARGEFILE),
        };
        proof {
            if abi is Arm {
                assert((0o2140000u32 | 0o400000u32)==0o2540000u32) by(compute);
            } else {
                assert((0o2600000u32 | 0o100000u32)==0o2700000u32) by(compute);
            }
        }
        include!(concat!(env!("RUST_SCRATCH"),"/release_openat.rs"))
    }

    spec fn directory_flags(abi:Abi)->u32 {
        if abi is Arm { 0o2140000 } else { 0o2600000 }
    }

    #[verifier::loop_isolation(false)]
    fn reopen_retry<K:ReleaseKernel>(io:&mut K,target:Target,owner:&Owner,path:&[u8],flags:u32,mode:u32)
        ->(r:Result<i32,i32>)
        requires path@==b"."@,mode==0,flags==directory_flags(target.abi()),
            live(descriptor_view(old(io)),*owner), owner.slot()<=i32::MAX, old(io).returning_context(),
        ensures descriptor_frame(old(io),final(io)),
            native_commit::finished(reopen_call(target.abi(),owner.slot()),old(io).history(),final(io).history(),native_commit::fd_reply(r)),
            native_commit::opening(old(io),final(io),reopen_call(target.abi(),owner.slot()),native_commit::fd_reply(r)),
            native_commit::retains(old(io),final(io)),
            r matches Ok(fd) ==> final(io).slots()[fd as u32].directory==old(io).slots()[owner.slot()].directory
                && K::inode(final(io).slots()[fd as u32].descriptor.description)==K::inode(owner.description()),
    {
        let ghost initial=*io;
        let ghost start=io.history();
        let ghost call=reopen_call(target.abi(),owner.slot());
        loop
            invariant descriptor_frame(&initial,io), io.slots()==initial.slots(),
                native_commit::unchanged_slots(&initial,io), native_commit::interrupted(call,start,io.history()),
            decreases io.interruptions_left(call),
        {
            let ghost before=*io;
            let next=try_reopen(io,target,owner,path,flags,mode);
            proof {
                native_commit::extend(call,start,before.history(),native_commit::fd_reply(next));
                native_commit::extend_opening(&initial,&before,io,call,native_commit::fd_reply(next));
                before.slots_at_current_cut();
                io.slots_at_current_cut();
                initial.slots_at_current_cut();
                if next==Err(EINTR) {
                    assert(io.slots()==initial.slots());
                } else {
                    assert(native_commit::retains(&initial,io));
                }
            }
            include!(concat!(env!("RUST_SCRATCH"),"/release_retry.rs"));
        }
    }

    fn reopen_directory<K:ReleaseKernel>(io:&mut K,target:Target,owner:&Owner,path:&[u8])
        ->(r:Result<Owner,i32>)
        requires path@==b"."@,live(descriptor_view(old(io)),*owner),owner.slot()<=i32::MAX,
            old(io).returning_context(),kernel_slots(old(io)),
        ensures descriptor_frame(old(io),final(io)),kernel_slots(final(io)),
            native_commit::finished(reopen_call(target.abi(),owner.slot()),old(io).history(),final(io).history(),owner_reply(r)),
            native_commit::opening(old(io),final(io),reopen_call(target.abi(),owner.slot()),owner_reply(r)),
            native_commit::retains(old(io),final(io)),
            match r {
                Err(_)=>final(io).slots()==old(io).slots(),
                Ok(file)=>{
                    &&& K::inode(file.description())==K::inode(owner.description()) && file.slot()<=i32::MAX
                    &&& fresh(descriptor_view(old(io)),file)
                    &&& descriptor_view(final(io))==descriptor_view(old(io)).insert(file.slot(),Descriptor{
                        description:file.description(),close_on_exec:true})
                    &&& final(io).slots()[file.slot()].directory==old(io).slots()[owner.slot()].directory
                },
            },
    {
        let (rdonly,directory,nofollow,cloexec)=match target.architecture() {
            Abi::Arm => (native_commit::arm::O_RDONLY,native_commit::arm::O_DIRECTORY,
                native_commit::arm::O_NOFOLLOW,native_commit::arm::O_CLOEXEC),
            Abi::X86 => (native_commit::x86::O_RDONLY,native_commit::x86::O_DIRECTORY,
                native_commit::x86::O_NOFOLLOW,native_commit::x86::O_CLOEXEC),
        };
        proof {
            assert((native_commit::arm::O_RDONLY | native_commit::arm::O_DIRECTORY |
                native_commit::arm::O_NOFOLLOW | native_commit::arm::O_CLOEXEC)==0o2140000u32) by(compute);
            assert((native_commit::x86::O_RDONLY | native_commit::x86::O_DIRECTORY |
                native_commit::x86::O_NOFOLLOW | native_commit::x86::O_CLOEXEC)==0o2600000u32) by(compute);
        }
        let before=Ghost(*io);
        let raw=include!(concat!(env!("RUST_SCRATCH"),"/release_open.rs"));
        proof {
            before@.slots_at_current_cut();
            io.slots_at_current_cut();
        }
        let fd=raw?;
        let word=native_commit::from_owned_fd(fd);
        let slot=word.descriptor as u32;
        let file=Lease::opened_directory(slot,Ghost(io.slots()[slot].descriptor.description));
        proof {
            let current=descriptor_view(io);
            let old=descriptor_view(&before@);
            let descriptor=io.slots()[slot].descriptor;
            assert(current =~= old.insert(slot,descriptor));
            assert(0o2540000u32 & 0o2000000u32 !=0 && 0o2700000u32 & 0o2000000u32 !=0) by(compute);
            assert(descriptor.close_on_exec);
            assert forall|s:u32| #[trigger] io.slots().contains_key(s) implies s<=i32::MAX by {
                if s!=slot { assert(before@.slots().contains_key(s)); }
            }
        }
        Ok(Owner{file})
    }

    fn close_owned<K:ReleaseKernel>(io:&mut K,target:Target,owner:Owner)->(raw:i64)
        requires live(descriptor_view(old(io)),owner), owner.slot()<=i32::MAX,
            old(io).returning_context(),kernel_slots(old(io)),
        ensures descriptor_frame(old(io),final(io)),kernel_slots(final(io)),
            native_commit::retains(old(io),final(io)),
            final(io).slots()==old(io).slots().remove(owner.slot()),
            descriptor_view(final(io))==descriptor_view(old(io)).remove(owner.slot()),
            -4095<=raw<=0, observed_close(old(io),final(io),close_call(target.abi(),owner.slot() as i32),raw),
            native_commit::carrying_close(old(io),final(io),owner.slot() as i32,native_commit::unit_word(raw)),
    {
        let fd=owner.raw();
        let raw=drop_raw_owner(io,target,fd);
        proof {
            assert(descriptor_view(io) =~= descriptor_view(old(io)).remove(owner.slot()));
            assert(io.history().take(old(io).history().len() as int) =~= old(io).history());
            assert(forall|s:u32| #[trigger] io.slots().contains_key(s) ==> s<=i32::MAX);
        }
        raw
    }

    spec fn native_ready<K:Branch>(kernel:&K,path:Seq<u8>) -> bool {
        &&& !path.contains(0u8) && kernel.returning_context() && kernel_slots(kernel)
        &&& kernel.frame().stable && kernel.frame().scope.root.0==path
    }

    enum TryLockError { WouldBlock, Error(i32) }

    fn std_try_lock<K:ReleaseKernel>(io:&mut K,target:Target,file:&Owner)->(r:Result<(),TryLockError>)
        requires file.slot()<=i32::MAX, live(descriptor_view(old(io)),*file),
        ensures status::preserved(old(io),final(io)),
            final(io).flock_request().0==acquisition::flock_number(target),
            final(io).flock_request().1==file.slot(), final(io).flock_request().2==LOCK_EX|LOCK_NB,
            r==match final(io).flock_request().3 {
                0=>Ok(()), n if n==-(EWOULDBLOCK as i64)=>Err(TryLockError::WouldBlock),
                n=>Err(TryLockError::Error((-(n as int)) as i32)),
            },
            r==Err(TryLockError::WouldBlock) ==> (final(io).blocker() matches Some(other) && other!=file.description()),
            r is Ok ==> !(final(io).blocker() matches Some(other) && other!=file.description()),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/flock.rs"))
    }

    fn descriptor_status<K:ReleaseKernel>(kernel:&mut K,target:Target,file:&Owner)->(r:Result<Stat,i32>)
        requires live(descriptor_view(old(kernel)),*file), file.slot()<=i32::MAX,
        ensures status::preserved(old(kernel),final(kernel)),
            exists|receipt:native_fd_status::Receipt|
                #[trigger] native_fd_status::recorded(old(kernel),final(kernel),receipt) &&
                native_fd_status::observed(target,old(kernel).linked(),file.slot() as i32,receipt,r),
            r matches Ok(info) ==> (info.dev,info.ino)==K::inode(file.description()),
    {
        let (answer,_receipt)=native_fd_status::fstat(kernel,target,file.raw());
        answer
    }

    fn descriptor_identity<K:ReleaseKernel>(kernel:&mut K,target:Target,file:&Owner)->(r:Result<FileIdentity,i32>)
        requires live(descriptor_view(old(kernel)),*file), file.slot()<=i32::MAX,
        ensures status::preserved(old(kernel),final(kernel)),
            r matches Ok(id) ==> id==K::inode(file.description()),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/release_fstat.rs"))
    }

    fn release_binding<K:ReleaseKernel>(
        kernel:&mut K, target:Target, path:&[u8], witness:&mut Ghost<Result<Stat,i32>>,
    )->(r:Result<Option<FileIdentity>,i32>)
        requires !path@.contains(0u8),
        ensures status::unchanged(old(kernel),final(kernel)),
            sampled(old(kernel),final(kernel),target,path@,final(witness)@),
            r==match final(witness)@ {
                Ok(info)=>Ok(Some((info.dev,info.ino))),Err(e) if e==ENOENT=>Ok(None),Err(e)=>Err(e),
            },
    {
        let info=status::lstat(kernel,target,path);
        proof {*witness=Ghost(info);}
        include!(concat!(env!("RUST_SCRATCH"),"/release_binding_projection.rs"))
    }

    const ENOENT:i32=include!(concat!(env!("RUST_SCRATCH"),"/ENOENT.rs"));

    struct ScratchLease<'a,K> {
        kernel:K,
        path:&'a [u8],
        target:Target,
        stage:Ghost<LeasePhase<Owner,i32>>,
    }

    impl<K:ReleaseKernel> Release for ScratchLease<'_,K> {
        type Error=i32;
        type Handle=Owner;
        type Native=K;
        closed spec fn native(&self)->K {self.kernel}

        closed spec fn identity(file:Owner)->FileIdentity {K::inode(file.description())}
        closed spec fn slot(file:Owner)->u32 {file.slot()}
        closed spec fn description(file:Owner)->int {file.description() as int}
        closed spec fn slots(&self)->DescriptorTable {descriptor_view(&self.kernel)}
        closed spec fn coordinate(&self)->Seq<u8> {self.path@}
        closed spec fn ready(&self)->bool {
            native_ready(&self.kernel,self.path@) &&
                match self.stage@ {
                    LeasePhase::Reopened(_,Ok(file)) | LeasePhase::Cleaning(_,file,_) => file.slot()<=i32::MAX,
                    _=>true,
                } &&
                match self.stage@ {
                    LeasePhase::Cleaning(_,file,Observation::Path(Ok(Some(id)),Some(tree))) if id==K::inode(file.description()) =>
                        named_admitted(&self.kernel,self.path@) && named_tree(&self.kernel)==Some(tree),
                    _=>true,
                }
        }
        closed spec fn phase(&self)->LeasePhase<Owner,i32> {self.stage@}
        closed spec fn locked(&self,file:Owner)->bool {
            self.stage@ matches LeasePhase::Cleaning(_,f,observation) && f==file &&
                !(observation is Ready || observation is Lock && observation!=Observation::Lock(Ok(true)))
        }

        fn independent(&mut self,lease:&Owner)->(r:Result<Owner,i32>) {
            proof { assert(old(self).owns(*lease)); }
            let r=include!(concat!(env!("RUST_SCRATCH"),"/independent.rs"));
            proof {self.stage=Ghost(LeasePhase::Reopened(*lease,r));}
            r
        }
        fn relinquish(&mut self,lease:Owner) {
            proof { assert(old(self).owns(lease)); }
            include!(concat!(env!("RUST_SCRATCH"),"/relinquish.rs"));
            proof {
                self.stage=Ghost(match old(self).stage@->Reopened_1 {
                    Ok(file)=>LeasePhase::Cleaning(lease,file,Observation::Ready),
                    Err(e)=>LeasePhase::Finished(lease,Err(e)),
                });
                if let Ok(file)=old(self).stage@->Reopened_1 { assert(self.cleaning(file)); }
            }
        }
        fn try_lock(&mut self,file:&Owner)->(r:Result<bool,i32>) {
            proof { assert(old(self).cleaning(*file)); }
            let r=include!(concat!(env!("RUST_SCRATCH"),"/probe.rs"));
            proof {self.stage=Ghost(LeasePhase::Cleaning(old(self).stage@->Cleaning_0,*file,Observation::Lock(r)));}
            r
        }
        fn opened_identity(&mut self,file:&Owner)->(r:Result<FileIdentity,i32>) {
            proof { assert(old(self).cleaning(*file)); }
            let r=descriptor_identity(&mut self.kernel,self.target,file);
            proof {self.stage=Ghost(LeasePhase::Cleaning(old(self).stage@->Cleaning_0,*file,Observation::Open(r)));}
            r
        }
        fn path_identity(&mut self,file:&Owner)->(r:Result<Option<FileIdentity>,i32>) {
            proof { assert(old(self).cleaning(*file)); }
            let checkpoint=Ghost(self.kernel);
            let mut witness=Ghost(Err(0));
            let r=include!(concat!(env!("RUST_SCRATCH"),"/release_binding.rs"));
            proof {
                if r==Ok(Some(K::inode(file.description()))) {
                    let info=witness@->Ok_0;
                    self.kernel.matched_root(&checkpoint@,self.target,self.path@,*file,info);
                    traversal::same_named_scope(&self.kernel,&self.kernel,self.path@);
                }
                self.stage=Ghost(LeasePhase::Cleaning(old(self).stage@->Cleaning_0,*file,
                    Observation::Path(r,named_tree(&self.kernel))));
            }
            r
        }
        fn remove(self,file:&Owner)->(r:(Self,Result<(),i32>)) {
            proof { assert(self.cleaning(*file)); }
            let ScratchLease{mut kernel,path,target,stage}=self;
            let ghost before=named_tree(&kernel).unwrap();
            let observed=crate::native_named_entry::probe(&mut kernel,target,path);
            proof {traversal::same_named_scope(&self.kernel,&kernel,path@);}
            let (kernel,reply)=include!(concat!(env!("RUST_SCRATCH"),"/release_remove.rs"));
            let ghost after=named_tree(&kernel);
            let stage=Ghost(LeasePhase::Cleaning(stage@->Cleaning_0,*file,Observation::Remove(K::inode(file.description()),reply,before,after)));
            (ScratchLease{kernel,path,target,stage},reply)
        }
        fn retire(&mut self,file:Owner) {
            proof { assert(old(self).cleaning(file)); }
            include!(concat!(env!("RUST_SCRATCH"),"/retire.rs"));
            proof {self.stage=Ghost(LeasePhase::Finished(old(self).stage@->Cleaning_0,Ok((file,old(self).stage@->Cleaning_2))));}
        }
    }
}

#[path = "scratch_acquire.rs"]
mod acquisition;

#[path = "scratch_public.rs"]
pub(super) mod public;

#[cfg(pinned_response)]
#[path = "native_completion.rs"]
pub(crate) mod completion;
