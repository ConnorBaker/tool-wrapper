//! Native scratch requests and their ordinary Linux replies.

use super::*;
use crate::native_commit::{self, Observations};
use crate::std_wait::io_errno;
use crate::{
    native_commit::Abi,
    native_fcntl::{self, Target},
    native_mkdir, prepare,
};
use crate::{scratch_cursor as cursor, std_path::path_bytes};
use native_mkdir::create as mkdir;
use std::{fs::ReadDir, io::Error};

#[verus_verify]
#[path = "../src/scratch/acquire.rs"]
pub(crate) mod acquire;

verus! {
    use acquire::EEXIST;

    // The same actor supplies the pathname creation, then any open. The
    // intermediate cut includes the observed namespace effect of mkdir.
    spec fn attempted<K:Linux+native_mkdir::History>(
        before:&K,after:&K,target:Target,path:Seq<u8>,r:Result<Option<Owner>,Error>,
    )->bool {
        let r=report(r);
        if path.contains(0u8) {before==after && r==Err(Code::InvalidPath)} else {
            exists|made:K| #[trigger] native_mkdir::returned(before,&made,native_mkdir::arguments(target.abi(),0o700),
                path,made.mkdirs().last().raw) && match native_mkdir::result(made.mkdirs().last().raw) {
                Err(e) if e!=Code::Os(EEXIST) => r==Err(e) && *after==made,
                _ => descriptor_frame(&made,after) && match r {
                    Ok(Some(h))=>directory_opened(&made,after,target,None,path,Ok(h)),
                    Ok(None)=>directory_opened(&made,after,target,None,path,Err(ENOENT)),
                    Err(Code::Os(e))=>e!=ENOENT && directory_opened(&made,after,target,None,path,Err(e)),
                    _=>false,
                },
            }
        }
    }

    trait CandidateStatus:Linux + PathKernel + Blocking {}

    // Only consecutive retries of this anchored path need be finite.
    // A successful mkdir or EEXIST alone never requires a decrease.
    trait Rebindings:CandidateStatus+native_mkdir::Kernel<MkdirScope=CoordinateScope> {
        spec fn left(&self,target:Target,path:Seq<u8>)->nat;

        proof fn missed(&self,before:&Self,target:Target,path:Seq<u8>)
            requires attempted(before,self,target,path,Ok(None)),
            ensures self.left(target,path)<before.left(target,path);

        proof fn retired(&self,before:&Self,opened:&Self,locked:&Self,sampled:&Self,
            target:Target,path:Seq<u8>,h:Owner,binding:Option<std::fs::Metadata>)
            requires attempted(before,opened,target,path,Ok(Some(h))),
                native_commit::retains(opened,locked), live(descriptor_view(locked),h),
                binding_observed(locked,sampled,path,Ok(binding)),
                !(binding matches Some(m) && identity(&m)==crate::file_identity::inode(h.description())), returned_close(sampled,self,target,h),
            ensures self.left(target,path)<before.left(target,path);
    }

}

verus! {
    // The listed names are projected from the actor's namespace at the live
    // descriptor's directory object, independent of the reusable slot number.
    spec fn directory_listing<K: Linux + Branch>(
        actor: &K, owner: Owner, listing: prepare::Listing,
    ) -> bool {
        let entries = actor.frame().entries;
        &&& native_commit::current_slots(actor).contains_key(owner.slot())
        &&& native_commit::current_slots(actor)[owner.slot()].descriptor.description == owner.description()
        &&& native_commit::current_slots(actor)[owner.slot()].directory matches Some(parent)
        &&& listing.context.parent == parent && listing.context.coordinates == actor.frame().scope
        &&& listing.frame == entries
    }

    // Open and inspect the marker on the same procfs directory. The actor
    // supplies the environment for the actual ReadDir and its eventual close.
    type Opened = (ReadDir,std::path::PathBuf,Result<Option<std::fs::Metadata>,Error>,Ghost<prepare::Listing>);
    trait ReadDirectory: Linux + Branch {
        fn read_directory(&mut self, target:Target, dir:&Owner, owner:u32, marker:&[u8])
            -> (r:Result<Opened,Error>)
            requires live(descriptor_view(old(self)),*dir), old(self).returning_context(), prepare::component(marker@),
            ensures match r {
                Ok((stream,path,sample,list)) => {
                    &&& *final(self)==*old(self)
                    &&& prepare::opened(&stream,path_bytes(&path),list@,sample,owner,marker@)
                    &&& crate::staged::names_slot(path_bytes(&path),dir.slot())
                    &&& list@.context.directory == crate::file_identity::inode(dir.description())
                    &&& directory_listing(old(self),*dir,list@)
                    &&& exists|reply| #[trigger] cursor::nofollow(crate::unix_path::prefix(path_bytes(&path))+marker@,reply)
                        && cursor::lookup_result(reply)==sample
                },
                Err(_) => native_commit::retains(old(self),final(self)) &&
                    native_commit::current_slots(final(self))==native_commit::current_slots(old(self)) && final(self).allocations()==old(self).allocations() &&
                    final(self).returning_context(),
            };

        fn close_read_directory(&mut self, stream:ReadDir, directory:Ghost<Owner>, list:Ghost<prepare::Listing>,
            result:Ghost<Result<(),Reason<Error>>>)
            requires live(descriptor_view(old(self)),directory@), crate::staged::names_slot(cursor::origin(&stream),directory@.slot()),
                list@.root==cursor::origin(&stream), old(self).returning_context(),
                directory_listing(old(self),directory@,prepare::Listing {frame:old(self).frame().entries,..list@}),
                prepare::prepared(list@,old(self).frame().entries,result@),
            ensures native_commit::retains(old(self),final(self)),
                native_commit::current_slots(final(self))==native_commit::current_slots(old(self)), final(self).allocations()==old(self).allocations(),
                final(self).returning_context(), directory_listing(final(self),directory@,list@);
    }

    use super::public::{self,Reason};
    use crate::native_unlink::Namespace;
    use crate::public_files::sampled as one_sample;
    use crate::path_coordinates as coordinates;
    use super::owner::{ScratchDirectory,ScratchAcquireError,bytes};
    use std::path::PathBuf;

    trait Credentials {
        spec fn effective(&self)->u32;
        fn geteuid(&self)->(uid:u32) ensures uid==self.effective();
    }
    fn effective_uid<U:Credentials>(uid:&U)->(r:u32) ensures r==uid.effective(), { uid.geteuid() }


    const ARM_FLOCK:u32=32;
    const X86_FLOCK:u32=73;
    pub(super) closed spec fn flock_number(target:Target)->u32 {
        match target.abi() {Abi::Arm=>ARM_FLOCK,Abi::X86=>X86_FLOCK}
    }

    pub(crate) open spec fn same_status<K:status::History>(before:&K,after:&K)->bool {
        &&& status::preserved(before,after)
        &&& before.status_history()==after.status_history()
    }

    pub(crate) trait Blocking:status::History {
        spec fn flock_request(&self)->(u32,i32,u32,i64);
        // A conflicting holder at the returned lock observation.
        spec fn blocker(&self)->Option<int>;
        fn flock(&mut self,opcode:u32,slot:i32,flags:u32)->(r:i64)
            requires slot>=0,
            ensures -4095<=r<=0, final(self).flock_request()==(opcode,slot,flags,r),
                same_status(old(self),final(self)),
                native_commit::current_slots(old(self)).contains_key(slot as u32) ==> {
                    let competing=final(self).blocker() matches Some(other) &&
                        other!=native_commit::current_slots(old(self))[slot as u32].descriptor.description;
                    &&& ((flags==LOCK_EX || flags==LOCK_EX|LOCK_NB) && r==0 ==> !competing)
                    &&& (flags==LOCK_EX|LOCK_NB && r==-(EWOULDBLOCK as i64) ==> competing)
                };
    }

    pub(super) fn libc_flock<L:Blocking>(kernel:&mut L,target:Target,slot:i32,flags:u32)->(r:Result<i32,i32>)
        requires slot>=0,
        ensures final(kernel).flock_request().0==flock_number(target) && final(kernel).flock_request().1==slot &&
            final(kernel).flock_request().2==flags, same_status(old(kernel),final(kernel)),
            -4095<=final(kernel).flock_request().3<=0,
            native_commit::current_slots(old(kernel)).contains_key(slot as u32) ==> {
                let competing=final(kernel).blocker() matches Some(other) &&
                    other!=native_commit::current_slots(old(kernel))[slot as u32].descriptor.description;
                &&& ((flags==LOCK_EX || flags==LOCK_EX|LOCK_NB) && r is Ok ==> !competing)
                &&& (flags==LOCK_EX|LOCK_NB && r==Err(EWOULDBLOCK) ==> competing)
            },
            r==if final(kernel).flock_request().3<0 {
                Err((-(final(kernel).flock_request().3 as int)) as i32)
            } else {Ok(0)},
    {
        let opcode=match target {
            Target::Gnu(Abi::Arm)|Target::Musl(Abi::Arm)=>ARM_FLOCK,
            Target::Gnu(Abi::X86)|Target::Musl(Abi::X86)=>X86_FLOCK,
        };
        let raw=kernel.flock(opcode,slot,flags);
        let (word,errno)=native_fcntl::finish(target,raw);
        if word == -1 { Err(errno.unwrap()) } else { Ok(word) }
    }

    spec fn locked_slot<K:CandidateStatus>(
        before:&K,after:&K,target:Target,dir:Owner,r:Result<(),Error>,
    )->bool {
        let request=after.flock_request();
        &&& live(descriptor_view(before),dir) && same_status(before,after)
        &&& request.0==flock_number(target) && request.1==dir.slot() && request.2==LOCK_EX
        &&& -4095<=request.3<=0
        &&& r is Ok ==> !(after.blocker() matches Some(other) && other!=dir.description())
        &&& report(r)==if request.3<0 {Err(Code::Os((-(request.3 as int)) as i32))} else {Ok(())}
    }

    fn lock_slot<K:CandidateStatus>(kernel:&mut K,target:Target,dir:&Owner)->(r:Result<(),Error>)
        requires live(descriptor_view(old(kernel)),*dir),
        ensures locked_slot(old(kernel),final(kernel),target,*dir,r),
    {
        match libc_flock(kernel,target,dir.as_raw_fd(),LOCK_EX) {
            Ok(_) => Ok(()),
            Err(error) => Err(Error::from_raw_os_error(error)),
        }
    }

    spec fn prepared<K:ReadDirectory>(before:&K,after:&K,h:Owner,owner:u32,marker:Seq<u8>,
        listing:Option<prepare::Listing>,r:Result<(),Reason<Error>>)->bool {
        &&& native_commit::retains(before,after)
        &&& native_commit::current_slots(after)==native_commit::current_slots(before) && after.returning_context()
        &&& match listing {
            None=>r matches Err(Reason::Io(_)),
            Some(list)=> {
                &&& directory_listing(after,h,list)
                &&& list.context==prepare::DirectoryContext {
                    directory:crate::file_identity::inode(h.description()),
                    parent:native_commit::current_slots(before)[h.slot()].directory.unwrap(),
                    coordinates:before.frame().scope, owner, marker_name:marker,
                }
                &&& prepare::prepared(list,before.frame().entries,r)
            },
        }
    }

    fn prepare_locked<K:ReadDirectory>(io:&mut K,target:Target,receipt:&mut Ghost<Option<prepare::Listing>>,
        dir:&Owner,owner:u32,marker:&[u8])->(r:Result<(),Reason<Error>>)
        requires old(io).returning_context() && live(descriptor_view(old(io)),*dir),
            prepare::component(marker@),
        ensures prepared(old(io),final(io),*dir,owner,marker@,final(receipt)@,r),
    {
        match io.read_directory(target,dir,owner,marker) {
            Err(error)=>{
                proof { *receipt=Ghost(None); }
                Err(Reason::Io(error))
            }
            Ok((mut entries,path,sample,mut list))=>{
                let result=prepare::prepare(&mut list,&mut entries,path.as_path(),sample,marker,owner);
                proof { *receipt=Ghost(Some(list@)); }
                io.close_read_directory(entries,Ghost(*dir),list,Ghost(result));
                result
            }
        }
    }
}
