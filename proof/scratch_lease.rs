//! Linux open-file descriptions at the scratch release boundary.

#[verus_verify]
#[path = "../src/scratch/cleanup.rs"]
pub(crate) mod cleanup;
#[verus_verify]
#[path = "../src/scratch/owner.rs"]
pub(crate) mod owner;
use crate::file_identity::metadata::{identity, metadata_fields};
use crate::inheritance::{Descriptor, DescriptorTable};
use crate::native_commit::{self, Abi, Call, Reply};
use crate::native_direct_output::close_call;
use crate::native_directory::{self, Physical};
use crate::native_dirstream::release::{FileClose, observed_close};
use crate::native_fcntl::Target;
use crate::native_metadata::Stat;
use crate::native_mkdir::{Error as Code, report};
use crate::native_path_status::{self as status, Kernel as PathKernel};
use crate::scratch_cursor::{binding, binding_observed, directory_status, status_for};
use crate::staged::OpenFile;
use crate::std_wait::io_errno;
use std::io::Error;
use std::os::fd::AsRawFd;
#[path = "scratch_tree.rs"]
pub(crate) mod traversal;
pub(crate) use traversal::{Branch, CoordinateScope, named_admitted, named_directory};
use vstd::prelude::*;

verus! {
    pub(crate) const LOCK_EX:u32 = 2;
    pub(crate) const LOCK_NB:u32 = 4;
    pub(crate) const EINTR:i32 = 4;
    pub(crate) const EWOULDBLOCK:i32 = 11;

    pub(crate) type Owner = std::fs::File;

    spec fn fresh(table:DescriptorTable, f:Owner)->bool {
        &&& !table.contains_key(f.slot())
        &&& forall|slot:u32| #[trigger] table.contains_key(slot) ==> table[slot].description!=f.description()
    }
    pub(crate) open spec fn live(table:DescriptorTable, owner:Owner) -> bool {
        table.contains_key(owner.slot()) && table[owner.slot()].description==owner.description()
    }
    pub(crate) open spec fn descriptor_view<K:Physical+?Sized>(io:&K) -> DescriptorTable {
        native_directory::descriptors(native_commit::current_slots(io))
    }
    pub(crate) open spec fn io_reply<T>(r:Result<T,Error>)->Result<T,i32> {
        match r { Ok(x)=>Ok(x), Err(e)=>Err(io_errno(&e).unwrap()) }
    }

    // Both users of open_directory call openat, including on x86-64.
    // A candidate starts at CWD. Reopening "." borrows the original slot.
    pub(crate) closed spec fn directory_call(abi:Abi,base:Option<&Owner>,path:Seq<u8>)->Call {
        let (number,flags)=match abi {Abi::Arm=>(56,0o2540000),Abi::X86=>(257,0o2700000)};
        let dirfd=match base {None=>-100i32,Some(file)=>file.slot() as i32};
        Call::Open(number,Some(dirfd),path,flags,0)
    }

    pub(crate) closed spec fn valid_base<K:Physical>(io:&K,base:Option<&Owner>,path:Seq<u8>)->bool {
        match base {
            None=>!path.contains(0u8),
            Some(file)=>path==b"."@ && live(descriptor_view(io),*file),
        }
    }

    pub(crate) closed spec fn directory_binding<K:Physical>(before:&K,after:&K,base:Option<&Owner>,fd:i32)->bool {
        let slot=native_commit::current_slots(after)[fd as u32];
        &&& slot.directory is Some
        &&& base matches Some(file) ==> slot.directory==native_commit::current_slots(before)[file.slot()].directory &&
            crate::file_identity::inode(slot.descriptor.description)==crate::file_identity::inode(file.description())
    }

    pub(crate) closed spec fn descriptor_frame<K:Physical>(before:&K,after:&K)->bool {
        &&& after.frame()==before.frame() && after.allocations()==before.allocations()
        &&& after.returning_context()==before.returning_context()
    }

    spec fn kernel_slots<K:Physical>(io:&K)->bool {
        forall|slot:u32| #[trigger] native_commit::current_slots(io).contains_key(slot) ==> slot<=i32::MAX
    }

    pub(crate) trait Linux: FileClose + Sized {
        // Rustix openat with the production adapter's mode and flags. The
        // retry wrapper issues the same request until the first non-EINTR reply.
        fn open_directory(&mut self,target:Target,path:&[u8],base:Option<&Owner>)->(r:Result<Owner,i32>)
            requires valid_base(old(self),base,path@),
            ensures descriptor_frame(old(self),final(self)),
                native_commit::finished(directory_call(target.abi(),base,path@),old(self).history(),final(self).history(),crate::installed_open::open_reply(r)),
                native_commit::opening(old(self),final(self),directory_call(target.abi(),base,path@),crate::installed_open::open_reply(r)),
                native_commit::retains(old(self),final(self)),
                r matches Err(error) ==> error!=EINTR,
                r matches Ok(file) ==> directory_binding(old(self),final(self),base,file.slot() as i32)
                    && file.description()==native_commit::current_slots(final(self))[file.slot()].descriptor.description
                    && file.close_on_exec();
    }

    pub(crate) trait ReleaseKernel: Linux + Branch + PathKernel + acquisition::Blocking {
        // Observe the namespace only at cleanup, after returning opaque
        // destructors. Reframing the path performs no descriptor operation.
        fn cleanup_view(&mut self,path:&[u8],owner:&Owner)
            requires !path@.contains(0u8), live(descriptor_view(old(self)),*owner),
            ensures native_commit::unchanged_history(old(self),final(self)), native_ready(final(self),path@);

        // Stable local bindings resolve the matched path to the live reopened
        // directory object, including its mount context.
        proof fn matched_root(&self,before:&Self,path:Seq<u8>,file:Owner,result:Stat)
            requires native_ready(before,path), live(descriptor_view(before),file), file.slot()<=i32::MAX,
                crate::native_named_entry::received(before,self,path,Ok(result)),
                (result.dev,result.ino)==crate::file_identity::inode(file.description()),
            ensures named_directory(self,path,file.slot());
    }

    spec fn directory_opened<K:Linux>(before:&K,after:&K,target:Target,base:Option<&Owner>,path:Seq<u8>,r:Result<Owner,i32>)->bool {
        let call=directory_call(target.abi(),base,path);
        &&& native_commit::finished(call,before.history(),after.history(),crate::installed_open::open_reply(r))
        &&& native_commit::opening(before,after,call,crate::installed_open::open_reply(r))
        &&& match r {
            Err(e)=>e!=EINTR && native_commit::current_slots(after)==native_commit::current_slots(before),
            Ok(file)=>{
                &&& file.slot()<=i32::MAX && directory_binding(before,after,base,file.slot() as i32)
                &&& native_commit::borrowed(native_commit::current_slots(after),file.slot() as i32,file.description())
                &&& fresh(descriptor_view(before),file)
                &&& descriptor_view(after)==descriptor_view(before).insert(file.slot(),Descriptor{
                    description:file.description(),close_on_exec:true})
            },
        }
    }

    fn open_directory<K:Linux>(io:&mut K,target:Target,base:Option<&Owner>,path:&[u8])
        ->(r:Result<Owner,Error>)
        requires valid_base(old(io),base,path@),
        ensures descriptor_frame(old(io),final(io)),kernel_slots(old(io)) ==> kernel_slots(final(io)),
            native_commit::retains(old(io),final(io)),
            r matches Err(e) ==> io_errno(&e) is Some,
            directory_opened(old(io),final(io),target,base,path@,io_reply(r)),
    {
        let before=Ghost(*io);
        let raw=io.open_directory(target,path,base);
        let file=match raw {Ok(h)=>h,Err(e)=>return Err(Error::from_raw_os_error(e))};
        let slot=file.as_raw_fd() as u32;
        proof {
            let current=descriptor_view(io);
            let old=descriptor_view(&before@);
            let descriptor=native_commit::current_slots(io)[slot].descriptor;
            assert(current =~= old.insert(slot,descriptor));
            assert(0o2540000u32 & 0o2000000u32 !=0 && 0o2700000u32 & 0o2000000u32 !=0) by(compute);
            assert(descriptor.close_on_exec);
            if kernel_slots(&before@) {
                assert forall|s:u32| #[trigger] native_commit::current_slots(io).contains_key(s) implies s<=i32::MAX by {
                    if s!=slot { assert(native_commit::current_slots(&before@).contains_key(s)); }
                }
            }
        }
        Ok(file)
    }

    spec fn returned_close<K:Linux>(before:&K,after:&K,target:Target,h:Owner)->bool {
        &&& descriptor_frame(before,after)
        &&& exists|raw:i64| -4095<=raw<=0 && #[trigger] observed_close(before,after,close_call(target.abi(),h.slot() as i32),raw)
    }

    fn close_owned<K:FileClose>(io:&mut K,target:Target,owner:Owner)->(raw:i64)
        requires live(descriptor_view(old(io)),owner), old(io).returning_context(),
        ensures descriptor_frame(old(io),final(io)), kernel_slots(old(io)) ==> kernel_slots(final(io)),
            native_commit::retains(old(io),final(io)),
            native_commit::current_slots(final(io))==native_commit::current_slots(old(io)).remove(owner.slot()),
            descriptor_view(final(io))==descriptor_view(old(io)).remove(owner.slot()),
            -4095<=raw<=0, observed_close(old(io),final(io),close_call(target.abi(),owner.slot() as i32),raw),
            native_commit::carrying_close(old(io),final(io),owner.slot() as i32,native_commit::unit_word(raw)),
    {
        let fd=owner.as_raw_fd();
        let raw=io.drop_file(target,fd);
        proof {
            assert(descriptor_view(io) =~= descriptor_view(old(io)).remove(owner.slot()));
            assert(io.history().take(old(io).history().len() as int) =~= old(io).history());
            assert(kernel_slots(old(io)) ==> kernel_slots(io));
        }
        raw
    }

    pub(crate) closed spec fn native_ready<K:Branch>(kernel:&K,path:Seq<u8>) -> bool {
        &&& !path.contains(0u8) && kernel.returning_context() && kernel_slots(kernel)
        &&& kernel.frame().stable && kernel.frame().scope.root.0==path
    }

    enum TryLockError { WouldBlock, Error(Error) }

    fn try_lock<K:ReleaseKernel>(file:&Owner,io:&mut K,target:Target)->(r:Result<(),TryLockError>)
        requires file.slot()<=i32::MAX, live(descriptor_view(old(io)),*file),
        ensures status::preserved(old(io),final(io)),
            final(io).flock_request().0==acquisition::flock_number(target),
            final(io).flock_request().1==file.slot(), final(io).flock_request().2==LOCK_EX|LOCK_NB,
            match final(io).flock_request().3 {
                0=>r==Ok(()), n if n==-(EWOULDBLOCK as i64)=>r==Err(TryLockError::WouldBlock),
                n=>r matches Err(TryLockError::Error(e)) && io_errno(&e)==Some((-(n as int)) as i32),
            },
            r==Err(TryLockError::WouldBlock) ==> (final(io).blocker() matches Some(other) && other!=file.description()),
            r is Ok ==> !(final(io).blocker() matches Some(other) && other!=file.description()),
    {
        match acquisition::libc_flock(io,target,file.as_raw_fd(),LOCK_EX|LOCK_NB) {
            Ok(_) => Ok(()),
            Err(EWOULDBLOCK) => Err(TryLockError::WouldBlock),
            Err(error) => Err(TryLockError::Error(Error::from_raw_os_error(error))),
        }
    }

    use crate::acquire::ENOENT;

}

#[path = "scratch_acquire.rs"]
pub(crate) mod acquisition;

#[path = "native_completion.rs"]
pub(crate) mod completion;
#[path = "scratch_public.rs"]
pub(super) mod public;
