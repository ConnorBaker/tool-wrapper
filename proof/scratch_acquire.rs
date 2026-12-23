//! Native scratch requests and their ordinary Linux replies.

use super::*;
use crate::native_commit::{self, Observations};
use crate::{
    native_commit::Abi,
    native_fcntl::{self, Target},
    native_mkdir, native_path_status, prepare,
};
use native_mkdir::{Error, create as mkdir};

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
        if path.contains(0u8) {before==after && r==Err(Error::InvalidPath)} else {
            exists|made:K| #[trigger] native_mkdir::returned(before,&made,native_mkdir::arguments(target.abi(),0o700),
                path,made.mkdirs().last().raw) && match native_mkdir::result(made.mkdirs().last().raw) {
                Err(e) if e!=Error::Os(EEXIST) => r==Err(e) && *after==made,
                _ => descriptor_frame(&made,after) && match r {
                    Ok(Some(h))=>directory_opened(&made,after,target,None,path,Ok(h)),
                    Ok(None)=>directory_opened(&made,after,target,None,path,Err(ENOENT)),
                    Err(Error::Os(e))=>e!=ENOENT && directory_opened(&made,after,target,None,path,Err(e)),
                    _=>false,
                },
            }
        }
    }

    impl Error {
        fn raw_os_error(&self)->(r:Option<i32>)
            ensures r == match *self { Error::Os(e)=>Some(e), Error::InvalidPath=>None },
        { match *self { Error::Os(e)=>Some(e), Error::InvalidPath=>None } }
    }

    fn os(e:i32)->(r:Error) ensures r==Error::Os(e), {Error::Os(e)}

    trait CandidateStatus:Linux + PathKernel + Blocking {}

    spec fn binding_observed<K:native_path_status::Kernel>(
        before:&K,after:&K,target:Target,path:Seq<u8>,r:Result<Option<FileIdentity>,Error>,
    )->bool {
        &&& native_path_status::unchanged(before,after)
        &&& exists|reply:Result<Stat,i32>| sampled(before,after,target,path,reply)
            && r==match reply {
                Ok(s)=>Ok(Some((s.dev,s.ino))),Err(e) if e==ENOENT=>Ok(None),Err(e)=>Err(Error::Os(e)),
            }
    }

    // Only consecutive retries of this anchored path need be finite.
    // A successful mkdir or EEXIST alone never requires a decrease.
    trait Rebindings:CandidateStatus+native_mkdir::Kernel<MkdirScope=CoordinateScope> {
        spec fn left(&self,target:Target,path:Seq<u8>)->nat;

        proof fn missed(&self,before:&Self,target:Target,path:Seq<u8>)
            requires attempted(before,self,target,path,Ok(None)),
            ensures self.left(target,path)<before.left(target,path);

        proof fn retired(&self,before:&Self,opened:&Self,locked:&Self,sampled:&Self,
            target:Target,path:Seq<u8>,h:Owner,binding:Option<FileIdentity>)
            requires attempted(before,opened,target,path,Ok(Some(h))),
                native_commit::retains(opened,locked), live(descriptor_view(locked),h),
                binding_observed(locked,sampled,target,path,Ok(binding)),
                binding!=Some(crate::file_identity::inode(h.description())), returned_close(sampled,self,target,h),
            ensures self.left(target,path)<before.left(target,path);
    }

    fn binding<K:native_path_status::Kernel>(
        io:&mut K,target:Target,path:&[u8],
    )->(r:Result<Option<FileIdentity>,Error>)
        requires !path@.contains(0u8),
        ensures binding_observed(old(io),final(io),target,path@,r),
    {
        let mut witness = Ghost(Err(0));
        match release_binding(io,target,&mut witness,path) {
            Ok(id) => Ok(id),
            Err(e) => Err(Error::Os(e)),
        }
    }
}

verus! {
    // The listed names are projected from the actor's namespace at the live
    // descriptor's directory object, independent of the reusable slot number.
    spec fn directory_listing<K: Linux + Branch>(
        actor: &K, owner: Owner, listing: prepare::Listing<Error>,
    ) -> bool {
        let entries = actor.frame().entries;
        &&& actor.slots().contains_key(owner.slot())
        &&& actor.slots()[owner.slot()].descriptor.description == owner.description()
        &&& actor.slots()[owner.slot()].directory matches Some(parent)
        &&& listing.context.parent == parent && listing.context.coordinates == actor.frame().scope
        &&& listing.frame == entries
    }

    trait ReadDirectory: Linux + Branch {
        type Listing: prepare::Entries<Error = Error, Cursor = Self>;

        fn read_directory(self, target:Target, dir:&Owner, owner:u32, marker:&[u8])
            -> (r:Result<Self::Listing,(Self,Error)>)
            requires
                live(descriptor_view(&self), *dir),
                self.returning_context(),
                prepare::component(marker@),
            ensures match r {
                Ok(list) => list.connected() && list.failed() is None &&
                    list@.context.directory == crate::file_identity::inode(dir.description()) &&
                    list@.context.owner == owner && list@.context.marker_name == marker@ &&
                    list@.selected is None && list@.marker is None && list@.removals.len() == 0 &&
                    list.cursor() == self && directory_listing(&self, *dir, list@),
                Err((after,_)) =>
                    native_commit::retains(&self, &after) &&
                    after.slots() == self.slots() && after.allocations() == self.allocations() &&
                    after.returning_context() == self.returning_context(),
            };

        fn close_read_directory(list:Self::Listing, directory:Ghost<Owner>) -> (after:Self)
            requires list.connected(), live(descriptor_view(&list.cursor()), directory@),
            ensures native_commit::retains(&list.cursor(), &after),
                after.slots() == list.cursor().slots(), after.allocations() == list.cursor().allocations(),
                after.returning_context(), directory_listing(&after, directory@, list@);
    }

    use super::public::{self,Reason};
    use crate::native_unlink::Namespace;
    use prepare::Entries;
    use crate::public_files::{Cwd,CwdKernel,cwd_effect};
    use public::ScratchDirectory;
    use crate::path_coordinates::{self as coordinates,absolute_entry as absolute};
    type ScratchAcquireError=public::ScratchAcquireError<Error>;
    type PathBuf=Vec<u8>;

    trait Credentials {
        spec fn effective(&self)->u32;
        fn geteuid(&self)->(uid:u32) ensures uid==self.effective();
    }
    fn effective_uid<U:Credentials>(uid:&U)->(r:u32) ensures r==uid.effective(), { uid.geteuid() }
    fn bytes(path:&PathBuf)->(r:&[u8]) ensures r@==path@, {path.as_slice()}

    const ARM_FLOCK:u32=32;
    const X86_FLOCK:u32=73;
    pub(super) closed spec fn flock_number(target:Target)->u32 {
        match target.abi() {Abi::Arm=>ARM_FLOCK,Abi::X86=>X86_FLOCK}
    }

    pub(crate) open spec fn same_status<K:status::History>(before:&K,after:&K)->bool {
        &&& status::unchanged(before,after)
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
                old(self).slots().contains_key(slot as u32) ==> {
                    let competing=final(self).blocker() matches Some(other) &&
                        other!=old(self).slots()[slot as u32].descriptor.description;
                    &&& ((flags==LOCK_EX || flags==LOCK_EX|LOCK_NB) && r==0 ==> !competing)
                    &&& (flags==LOCK_EX|LOCK_NB && r==-(EWOULDBLOCK as i64) ==> competing)
                };
    }

    pub(super) fn libc_flock<L:Blocking>(kernel:&mut L,target:Target,slot:i32,flags:u32)->(r:Result<i32,i32>)
        requires slot>=0,
        ensures final(kernel).flock_request().0==flock_number(target) && final(kernel).flock_request().1==slot &&
            final(kernel).flock_request().2==flags, same_status(old(kernel),final(kernel)),
            -4095<=final(kernel).flock_request().3<=0,
            old(kernel).slots().contains_key(slot as u32) ==> {
                let competing=final(kernel).blocker() matches Some(other) &&
                    other!=old(kernel).slots()[slot as u32].descriptor.description;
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
        &&& r==if request.3<0 {Err(Error::Os((-(request.3 as int)) as i32))} else {Ok(())}
    }

    fn lock_slot<K:CandidateStatus>(kernel:&mut K,target:Target,dir:&Owner)->(r:Result<(),Error>)
        requires live(descriptor_view(old(kernel)),*dir),
        ensures locked_slot(old(kernel),final(kernel),target,*dir,r),
    {
        match libc_flock(kernel,target,dir.as_raw_fd(),LOCK_EX) {
            Ok(_) => Ok(()),
            Err(error) => Err(Error::Os(error)),
        }
    }

    spec fn status_for<K:CandidateStatus>(
        before:&K,after:&K,h:Owner,result:Result<acquire::Directory,Error>,
    )->bool {
        exists|raw:Result<Stat,i32>| #[trigger] descriptor_sample(before,after,h,raw) &&
            result==match raw {
                Ok(info)=>Ok(acquire::directory_fields(info.dev,info.ino,info.uid,info.mode)),
                Err(e)=>Err(Error::Os(e)),
            }
    }

    fn directory_status<K:CandidateStatus>(io:&mut K,dir:&Owner)->(r:Result<acquire::Directory,Error>)
        requires live(descriptor_view(old(io)),*dir),
        ensures status_for(old(io),final(io),*dir,r), status::unchanged(old(io),final(io)),
            r matches Ok(d) ==> d.identity==crate::file_identity::inode(dir.description()),
    {
        match descriptor_status(io,dir) {
            Ok(info)=>Ok(acquire::directory(info.dev,info.ino,info.uid,info.mode)),
            Err(e)=>Err(Error::Os(e)),
        }
    }

    spec fn prepared<K:ReadDirectory>(before:&K,after:&K,h:Owner,owner:u32,marker:Seq<u8>,
        listing:Option<prepare::Listing<Error>>,r:Result<(),Reason<Error>>)->bool {
        &&& native_commit::retains(before,after)
        &&& after.slots()==before.slots() && after.returning_context()
        &&& match listing {
            None=>r matches Err(Reason::Io(_)),
            Some(list)=> {
                &&& directory_listing(after,h,list)
                &&& list.context==prepare::DirectoryContext {
                    directory:crate::file_identity::inode(h.description()),
                    parent:before.slots()[h.slot()].directory.unwrap(),
                    coordinates:before.frame().scope, owner, marker_name:marker,
                }
                &&& prepare::prepared(list.context,before.frame().entries,list.frame,list.marker,list.removals,r)
            },
        }
    }

    fn prepare_locked<K:ReadDirectory>(io:&mut Option<K>,target:Target,receipt:&mut Ghost<Option<prepare::Listing<Error>>>,
        dir:&Owner,owner:u32,marker:&[u8])->(r:Result<(),Reason<Error>>)
        requires *old(io) matches Some(actor) && actor.returning_context() && live(descriptor_view(&actor),*dir),
            prepare::component(marker@),
        ensures *final(io) matches Some(after) && prepared(&old(io).unwrap(),&after,*dir,owner,marker@,final(receipt)@,r),
    {
        let actor=io.take().unwrap();
        match actor.read_directory(target,dir,owner,marker) {
            Err((after,error))=>{
                *io=Some(after);
                proof { *receipt=Ghost(None); }
                Err(Reason::Io(error))
            }
            Ok(mut list)=>{
                let result=prepare::prepare(&mut list,marker,owner);
                proof { *receipt=Ghost(Some(list@)); }
                *io=Some(K::close_read_directory(list,Ghost(*dir)));
                result
            }
        }
    }
}
