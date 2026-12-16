//! Linux open-file descriptions at the scratch release boundary.

use crate::cleanup::{LeasePhase, Observation, Release};
use crate::file_identity::FileIdentity;
use crate::inheritance::{Descriptor, DescriptorTable};
use crate::native_commit::{self, Abi, Call, Reply};
use crate::native_direct_output::close_call;
use crate::native_directory::{self, Physical};
use crate::native_dirstream::release::{FileClose, observed_close};
use crate::native_fcntl::Target;
use crate::native_fd_status;
use crate::native_metadata::{Stat, file_identity};
use crate::native_path_status::{self as status, Kernel as PathKernel};
use crate::{native_pipes::Lease, staged::OpenFile};
#[path = "scratch_tree.rs"]
mod traversal;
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
    const LOCK_EX:u32 = 2;
    const LOCK_NB:u32 = 4;
    const EINTR:i32 = 4;
    const EWOULDBLOCK:i32 = 11;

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
    spec fn fresh(table:DescriptorTable, f:Owner)->bool {
        &&& !table.contains_key(f.slot())
        &&& forall|slot:u32| #[trigger] table.contains_key(slot) ==> table[slot].description!=f.description()
    }
    spec fn live(table:DescriptorTable, owner:Owner) -> bool {
        table.contains_key(owner.slot()) && table[owner.slot()].description == owner.description()
    }
    spec fn descriptor_view<K:Physical+?Sized>(io:&K) -> DescriptorTable {native_directory::descriptors(io.slots())}
    spec fn sampled<K:PathKernel>(before:&K,after:&K,target:Target,path:Seq<u8>,answer:Result<Stat,i32>)->bool {
        let prefix=status::History::status_history(before);
        let history=status::History::status_history(after);
        prefix.is_prefix_of(history) && status::observed(target,path,history.skip(prefix.len() as int),answer)
    }

    // Both users of open_directory call openat, including on x86-64.
    // A candidate starts at CWD. Reopening "." borrows the original slot.
    spec fn directory_call(abi:Abi,base:Option<&Owner>,path:Seq<u8>)->Call {
        let (number,flags)=match abi {Abi::Arm=>(56,0o2540000),Abi::X86=>(257,0o2700000)};
        let dirfd=match base {None=>-100i32,Some(file)=>file.slot() as i32};
        Call::Open(number,Some(dirfd),path,flags,0)
    }

    spec fn valid_base<K:Physical>(io:&K,base:Option<&Owner>,path:Seq<u8>)->bool {
        match base {
            None=>!path.contains(0u8),
            Some(file)=>path==b"."@ && live(descriptor_view(io),*file),
        }
    }

    spec fn directory_binding<K:Physical>(before:&K,after:&K,base:Option<&Owner>,fd:i32)->bool {
        let slot=after.slots()[fd as u32];
        &&& slot.directory is Some
        &&& base matches Some(file) ==> slot.directory==before.slots()[file.slot()].directory &&
            K::inode(slot.descriptor.description)==K::inode(file.description())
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

    trait Linux: FileClose + Sized {
        // Rustix openat with the production adapter's mode and flags. The
        // retry wrapper issues the same request until the first non-EINTR reply.
        fn open_directory(&mut self,target:Target,path:&[u8],base:Option<&Owner>)->(r:Result<i32,i32>)
            requires valid_base(old(self),base,path@),
            ensures descriptor_frame(old(self),final(self)),
                native_commit::finished(directory_call(target.abi(),base,path@),old(self).history(),final(self).history(),native_commit::fd_reply(r)),
                native_commit::opening(old(self),final(self),directory_call(target.abi(),base,path@),native_commit::fd_reply(r)),
                native_commit::retains(old(self),final(self)),
                r matches Err(error) ==> error!=EINTR,
                r matches Ok(fd) ==> directory_binding(old(self),final(self),base,fd);
    }

    trait ReleaseKernel: Linux + Branch + PathKernel + acquisition::Blocking {
        // Observe the namespace only at cleanup, after returning opaque
        // destructors. Reframing the path performs no descriptor operation.
        fn cleanup_view(&mut self,path:&[u8],owner:&Owner)
            requires !path@.contains(0u8), live(descriptor_view(old(self)),*owner),
            ensures native_commit::unchanged_history(old(self),final(self)), native_ready(final(self),path@);

        // The check admits the named traversal under the stable layout.
        // Equal device/inode pairs do not identify a mount context.
        proof fn matched_root(&self,before:&Self,target:Target,path:Seq<u8>,file:Owner,result:Stat)
            requires native_ready(before,path), live(descriptor_view(before),file), file.slot()<=i32::MAX,
                crate::native_named_entry::received(before,self,target,path,Ok(result)),
                (result.dev,result.ino)==Self::inode(file.description()),
            ensures crate::native_named_entry::current_binding(self,path,result), traversal_scope(self);
    }

    spec fn directory_opened<K:Linux>(before:&K,after:&K,target:Target,base:Option<&Owner>,path:Seq<u8>,r:Result<Owner,i32>)->bool {
        let call=directory_call(target.abi(),base,path);
        &&& native_commit::finished(call,before.history(),after.history(),owner_reply(r))
        &&& native_commit::opening(before,after,call,owner_reply(r))
        &&& match r {
            Err(e)=>e!=EINTR && after.slots()==before.slots(),
            Ok(file)=>{
                &&& file.slot()<=i32::MAX && directory_binding(before,after,base,file.slot() as i32)
                &&& native_commit::borrowed(after.slots(),file.slot() as i32,file.description())
                &&& fresh(descriptor_view(before),file)
                &&& descriptor_view(after)==descriptor_view(before).insert(file.slot(),Descriptor{
                    description:file.description(),close_on_exec:true})
            },
        }
    }

    fn open_directory<K:Linux>(io:&mut K,target:Target,base:Option<&Owner>,path:&[u8])
        ->(r:Result<Owner,i32>)
        requires valid_base(old(io),base,path@),
        ensures descriptor_frame(old(io),final(io)),kernel_slots(old(io)) ==> kernel_slots(final(io)),
            native_commit::retains(old(io),final(io)),
            directory_opened(old(io),final(io),target,base,path@,r),
    {
        let before=Ghost(*io);
        let raw=io.open_directory(target,path,base);
        proof {
            before@.slots_at_current_cut();
            io.slots_at_current_cut();
        }
        let fd=raw?;
        let slot=fd as u32;
        let file=Lease::opened_directory(slot,Ghost(io.slots()[slot].descriptor.description));
        proof {
            let current=descriptor_view(io);
            let old=descriptor_view(&before@);
            let descriptor=io.slots()[slot].descriptor;
            assert(current =~= old.insert(slot,descriptor));
            assert(0o2540000u32 & 0o2000000u32 !=0 && 0o2700000u32 & 0o2000000u32 !=0) by(compute);
            assert(descriptor.close_on_exec);
            if kernel_slots(&before@) {
                assert forall|s:u32| #[trigger] io.slots().contains_key(s) implies s<=i32::MAX by {
                    if s!=slot { assert(before@.slots().contains_key(s)); }
                }
            }
        }
        Ok(Owner{file})
    }

    fn close_owned<K:FileClose>(io:&mut K,target:Target,owner:Owner)->(raw:i64)
        requires live(descriptor_view(old(io)),owner), old(io).returning_context(),
        ensures descriptor_frame(old(io),final(io)), kernel_slots(old(io)) ==> kernel_slots(final(io)),
            native_commit::retains(old(io),final(io)),
            final(io).slots()==old(io).slots().remove(owner.slot()),
            descriptor_view(final(io))==descriptor_view(old(io)).remove(owner.slot()),
            -4095<=raw<=0, observed_close(old(io),final(io),close_call(target.abi(),owner.slot() as i32),raw),
            native_commit::carrying_close(old(io),final(io),owner.slot() as i32,native_commit::unit_word(raw)),
    {
        let fd=owner.raw();
        let raw=io.drop_file(target,fd);
        proof {
            assert(descriptor_view(io) =~= descriptor_view(old(io)).remove(owner.slot()));
            assert(io.history().take(old(io).history().len() as int) =~= old(io).history());
            assert(kernel_slots(old(io)) ==> kernel_slots(io));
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
        match acquisition::libc_flock(io,target,file.raw(),LOCK_EX|LOCK_NB) {
            Ok(_) => Ok(()),
            Err(EWOULDBLOCK) => Err(TryLockError::WouldBlock),
            Err(error) => Err(TryLockError::Error(error)),
        }
    }

    // Both admission and release use the live file description at these
    // cuts. The raw operations are the two exact deltas of the same actor.
    spec fn descriptor_sample<K:native_fd_status::Kernel>(
        before:&K,after:&K,target:Target,file:Owner,r:Result<Stat,i32>,
    )->bool {
        &&& live(descriptor_view(before),file) && status::unchanged(before,after)
        &&& r matches Ok(info) ==> (info.dev,info.ino)==K::inode(file.description())
        &&& exists|receipt:native_fd_status::Receipt|
            #[trigger] native_fd_status::recorded(before,after,receipt) &&
            native_fd_status::observed(target,file.slot() as i32,receipt,r)
    }

    fn descriptor_status<K:native_fd_status::Kernel>(kernel:&mut K,target:Target,file:&Owner)->(r:Result<Stat,i32>)
        requires live(descriptor_view(old(kernel)),*file),
        ensures descriptor_sample(old(kernel),final(kernel),target,*file,r),
    {
        let (answer,_receipt)=native_fd_status::fstat(kernel,target,file.raw());
        answer
    }

    type Sample<K>=crate::cleanup::Sample<K,Target>;
    type Phase<K>=LeasePhase<Owner,i32,Sample<K>>;

    spec fn inspected<K:native_fd_status::Kernel>(before:&K,after:&K,target:Target,file:Owner,r:Result<FileIdentity,i32>)->bool {
        exists|raw:Result<Stat,i32>| #[trigger] descriptor_sample(before,after,target,file,raw) &&
            r==match raw { Ok(info)=>Ok((info.dev,info.ino)),Err(e)=>Err(e) }
    }

    fn descriptor_identity<K:ReleaseKernel>(kernel:&mut K,target:Target,file:&Owner)->(r:Result<FileIdentity,i32>)
        requires live(descriptor_view(old(kernel)),*file), file.slot()<=i32::MAX,
        ensures status::preserved(old(kernel),final(kernel)),
            inspected(old(kernel),final(kernel),target,*file,r),
            r matches Ok(id) ==> id==K::inode(file.description()),
    {
        let stat = descriptor_status(kernel,target,file)?;
        Ok(file_identity(&stat))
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
        identity_result(info)
    }

    fn identity_result(info:Result<Stat,i32>) -> (r:Result<Option<FileIdentity>,i32>)
        ensures r==match info {
            Ok(stat)=>Ok(Some((stat.dev,stat.ino))), Err(ENOENT)=>Ok(None), Err(error)=>Err(error),
        },
    {
        match info {
            Ok(stat) => Ok(Some(file_identity(&stat))),
            Err(ENOENT) => Ok(None),
            Err(error) => Err(error),
        }
    }

    const ENOENT:i32=2;

    struct ScratchLease<'a,K> {
        kernel:K,
        path:&'a [u8],
        target:Target,
        stage:Ghost<Phase<K>>,
    }

    impl<K:ReleaseKernel> Release for ScratchLease<'_,K> {
        type Error=i32;
        type Handle=Owner;
        type Native=K;
        type Target=Target;
        closed spec fn target(&self)->Target {self.target}
        closed spec fn inspected(s:Sample<K>,file:Owner,r:Result<FileIdentity,i32>)->bool {
            inspected(&s.before,&s.after,s.target,file,r)
        }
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
                    LeasePhase::Cleaning(_,file,Observation::Path(Ok(Some(id)),Some(tree),_)) if id==K::inode(file.description()) =>
                        named_admitted(&self.kernel,self.path@) && named_tree(&self.kernel)==Some(tree),
                    _=>true,
                }
        }
        closed spec fn phase(&self)->Phase<K> {self.stage@}
        closed spec fn locked(&self,file:Owner)->bool {
            self.stage@ matches LeasePhase::Cleaning(_,f,observation) && f==file &&
                !(observation is Ready || observation is Lock && observation!=Observation::Lock(Ok(true)))
        }

        fn independent(&mut self,lease:&Owner)->(r:Result<Owner,i32>) {
            proof { assert(old(self).owns(*lease)); }
            let r=open_directory(&mut self.kernel,self.target,Some(lease),b".");
            proof {self.stage=Ghost(LeasePhase::Reopened(*lease,r));}
            r
        }
        fn relinquish(&mut self,lease:Owner) {
            proof { assert(old(self).owns(lease)); }
            close_owned(&mut self.kernel,self.target,lease);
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
            let r=match std_try_lock(&mut self.kernel,self.target,file) {
                Ok(()) => Ok(true),
                Err(TryLockError::WouldBlock) => Ok(false),
                Err(TryLockError::Error(error)) => Err(error),
            };
            proof {self.stage=Ghost(LeasePhase::Cleaning(old(self).stage@->Cleaning_0,*file,Observation::Lock(r)));}
            r
        }
        fn opened_identity(&mut self,file:&Owner)->(r:Result<FileIdentity,i32>) {
            proof { assert(old(self).cleaning(*file)); }
            let r=descriptor_identity(&mut self.kernel,self.target,file);
            proof {
                let sample=Sample{before:old(self).kernel,after:self.kernel,target:self.target};
                self.stage=Ghost(LeasePhase::Cleaning(old(self).stage@->Cleaning_0,*file,Observation::Open(r,sample)));
            }
            r
        }
        fn path_identity(&mut self,file:&Owner)->(r:Result<Option<FileIdentity>,i32>) {
            proof { assert(old(self).cleaning(*file)); }
            let checkpoint=Ghost(self.kernel);
            let mut witness=Ghost(Err(0));
            let r=release_binding(&mut self.kernel,self.target,self.path,&mut witness);
            proof {
                if r==Ok(Some(K::inode(file.description()))) {
                    let info=witness@->Ok_0;
                    self.kernel.matched_root(&checkpoint@,self.target,self.path@,*file,info);
                    let root=crate::native_dirstream::DirectoryScope::root(self.kernel.frame().scope,self.path@);
                    admit_named_root(&self.kernel,self.path@,root.unwrap().1);
                    traversal::same_named_scope(&self.kernel,&self.kernel,self.path@);
                }
                self.stage=Ghost(LeasePhase::Cleaning(old(self).stage@->Cleaning_0,*file,
                    Observation::Path(r,named_tree(&self.kernel),old(self).stage@->Cleaning_2->Open_1)));
            }
            r
        }
        fn remove(self,file:&Owner)->(r:(Self,Result<(),i32>)) {
            proof { assert(self.cleaning(*file)); }
            let ScratchLease{mut kernel,path,target,stage}=self;
            let ghost before=named_tree(&kernel).unwrap();
            let observed=crate::native_named_entry::probe(&mut kernel,target,path);
            proof {traversal::same_named_scope(&self.kernel,&kernel,path@);}
            let (kernel,reply)=run_named(kernel,target,path,observed);
            let ghost after=named_tree(&kernel);
            let stage=Ghost(LeasePhase::Cleaning(stage@->Cleaning_0,*file,Observation::Remove(K::inode(file.description()),reply,before,after,stage@->Cleaning_2->Path_2)));
            (ScratchLease{kernel,path,target,stage},reply)
        }
        fn retire(&mut self,file:Owner) {
            proof { assert(old(self).cleaning(file)); }
            close_owned(&mut self.kernel,self.target,file);
            proof {self.stage=Ghost(LeasePhase::Finished(old(self).stage@->Cleaning_0,Ok((file,old(self).stage@->Cleaning_2))));}
        }
    }
}

#[path = "scratch_acquire.rs"]
mod acquisition;

#[path = "native_completion.rs"]
pub(crate) mod completion;
#[path = "scratch_public.rs"]
pub(super) mod public;
