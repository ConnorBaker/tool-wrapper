//! Native scratch requests and their ordinary Linux replies.

use super::*;
use crate::native_commit::{self, Observations};
use crate::native_direct_output::close_call;
use crate::{
    acquire,
    native_commit::Abi,
    native_fcntl::{self, Target},
    native_mkdir, native_path_status, prepare,
};
use native_mkdir::{Error, create as mkdir};

verus! {
    const ENOENT:i32 = 2;
    pub(in crate::scratch_lease) const EEXIST:i32 = 17;
    use super::public::ScratchPath;

    // Lifting a native error keeps the very same cause for the outer owner.
    fn report<T>(reply:Result<T,i32>,failed:&mut Ghost<Option<Error>>)->(r:Result<T,Error>)
        requires old(failed)@ is None,
        ensures final(failed)@==r.err(), match reply {
            Ok(value)=>r==Ok(value),Err(e)=>r==Err(Error::Os(e)),
        },
    {
        match reply {
            Ok(value)=>Ok(value),
            Err(e)=>{
                proof { *failed=Ghost(Some(Error::Os(e))); }
                Err(Error::Os(e))
            }
        }
    }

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

    impl<K:Linux> ScratchPath<Option<K>> {
        fn open(&mut self,target:Target)->(r:Result<Option<Owner>,Error>)
            where K:native_mkdir::Kernel,
            requires old(self).1 is Some,
            ensures final(self).1 is Some, final(self).0==old(self).0,
                native_commit::retains(&old(self).1.unwrap(),&final(self).1.unwrap()),
                attempted(&old(self).1.unwrap(),&final(self).1.unwrap(),target,old(self).0@,r),
        {
            let maker=self.1.as_mut().unwrap();
            match mkdir(maker,target,&self.0,0o700) {
                Ok(()) | Err(Error::Os(EEXIST)) => {},
                Err(error) => return Err(error),
            }
            match open_directory(maker,target,None,&self.0) {
                Ok(dir) => Ok(Some(dir)),
                Err(ENOENT) => Ok(None),
                Err(error) => Err(Error::Os(error)),
            }
        }

        fn discard(&mut self,target:Target,dir:Owner)
            requires old(self).1 matches Some(io) && io.returning_context() && live(descriptor_view(&io),dir),
            ensures final(self).1 is Some, final(self).0==old(self).0,
                descriptor_frame(&old(self).1.unwrap(),&final(self).1.unwrap()),
                native_commit::retains(&old(self).1.unwrap(),&final(self).1.unwrap()),
                descriptor_view(&final(self).1.unwrap())==descriptor_view(&old(self).1.unwrap()).remove(dir.slot()),
                exists|raw:i64| -4095<=raw<=0 && #[trigger] observed_close(&old(self).1.unwrap(),&final(self).1.unwrap(),close_call(target.abi(),dir.slot() as i32),raw),
        {
            close_owned(self.1.as_mut().unwrap(),target,dir);
        }
    }

    spec fn owns_candidate<K:Linux>(io:&K,dir:Owner)->bool {
        descriptor_view(io).contains_key(dir.slot()) &&
            descriptor_view(io)[dir.slot()].description==dir.description()
    }
    trait CandidateStatus:Linux + native_fd_status::Kernel + Blocking {}

    spec fn sampled_directory(answer:Result<Stat,i32>)->Result<acquire::Directory,i32> {
        match answer {
            Ok(info)=>Ok(acquire::Directory{identity:(info.dev,info.ino),uid:info.uid,mode:info.mode}),
            Err(errno)=>Err(errno),
        }
    }

    fn directory_metadata(info:Result<Stat,i32>)->(r:Result<acquire::Directory,i32>)
        ensures r==sampled_directory(info),
    {
        let stat = info?;
        Ok(acquire::Directory{identity: file_identity(&stat), uid: stat.uid, mode: stat.mode})
    }

    spec fn binding_observed<K:native_path_status::Kernel>(
        before:&K,after:&K,target:Target,path:Seq<u8>,r:Result<Option<FileIdentity>,i32>,
    )->bool {
        &&& native_path_status::unchanged(before,after)
        &&& exists|reply:Result<Stat,i32>| sampled(before,after,target,path,reply)
            && r==match reply {
                Ok(s)=>Ok(Some((s.dev,s.ino))),Err(e) if e==ENOENT=>Ok(None),Err(e)=>Err(e),
            }
    }

    spec fn displaced<K:CandidateStatus+native_mkdir::History>(before:&K,sampled:&K,target:Target,path:Seq<u8>,h:Owner)->bool {
        exists|locked:K,binding:Option<FileIdentity>|
            attempted(before,&locked,target,path,Ok(Some(h))) &&
            #[trigger] binding_observed(&locked,sampled,target,path,Ok(binding)) &&
            binding!=Some(K::inode(h.description()))
    }

    // Only consecutive retries of this anchored path need be finite.
    // A successful mkdir or EEXIST alone never requires a decrease.
    trait Rebindings:CandidateStatus+native_mkdir::Kernel<MkdirScope=CoordinateScope> {
        spec fn left(&self,target:Target,path:Seq<u8>)->nat;

        proof fn missed(&self,before:&Self,target:Target,path:Seq<u8>)
            requires attempted(before,self,target,path,Ok(None)),
            ensures self.left(target,path)<before.left(target,path);

        proof fn retired(&self,before:&Self,sampled:&Self,target:Target,path:Seq<u8>,h:Owner)
            requires displaced(before,sampled,target,path,h), descriptor_frame(sampled,self),
                exists|raw:i64| -4095<=raw<=0 && #[trigger] observed_close(sampled,self,close_call(target.abi(),h.slot() as i32),raw),
            ensures self.left(target,path)<before.left(target,path);
    }

    fn binding<K:native_path_status::Kernel>(
        io:&mut K,target:Target,path:&[u8],
    )->(r:Result<Option<FileIdentity>,i32>)
        requires !path@.contains(0u8),
        ensures binding_observed(old(io),final(io),target,path@,r),
    {
        let info=native_path_status::lstat(io,target,path);
        proof {
            reveal(sampled);
            assert(sampled(old(io),io,target,path@,info));
        }
        identity_result(info)
    }
}

verus! {
    // The cursor holds the actor while ReadDir owns the transient slot. Its
    // Entries operations are the Rust ReadDir/DirEntry and metadata contracts
    // in the production scratch adapter.
    type ListingKey<K> = (Target, K);

    trait ReadDirectory: Linux + Branch {
        type Listing: prepare::Entries<Error = Error, Cursor = ListingKey<Self>>;

        fn read_directory(self, target:Target, dir:&Owner, path:&[u8], owner:u32, marker:&[u8])
            -> (r:(Option<Self>, Result<Self::Listing,Error>))
            requires
                live(descriptor_view(&self), *dir), crate::staged::names_slot(path@, dir.slot()),
                self.returning_context(),
                prepare::component(marker@),
            ensures match r.1 {
                Ok(list) => r.0 is None && list.connected() && list.failed() is None &&
                    list@.context.directory == Self::inode(dir.description()) &&
                    list@.context.owner == owner && list@.context.marker_name == marker@ &&
                    list@.selected is None && list@.removals.len() == 0 &&
                    list.cursor() == (target, self),
                Err(_) => r.0 matches Some(after) &&
                    native_commit::retains(&self, &after) &&
                    after.slots() == self.slots() && after.allocations() == self.allocations() &&
                    after.returning_context() == self.returning_context(),
            };

        fn close_read_directory(list:Self::Listing) -> (after:Self)
            requires list.connected(),
            ensures native_commit::retains(&list.cursor().1, &after),
                after.slots() == list.cursor().1.slots(), after.allocations() == list.cursor().1.allocations(),
                after.returning_context();
    }

    use super::public::{self,Credentials,Reason,ScratchAcquireError,ScratchDirectory};
    use acquire::Acquire;
    use prepare::Entries;
    use crate::path_coordinates::WorkingDirectory;
    use crate::public_files::{Cwd,CwdKernel};

    const ARM_FLOCK:u32=32;
    const X86_FLOCK:u32=73;
    pub(super) closed spec fn flock_number(target:Target)->u32 {
        match target.abi() {Abi::Arm=>ARM_FLOCK,Abi::X86=>X86_FLOCK}
    }

    pub(super) open spec fn same_status<K:status::History>(before:&K,after:&K)->bool {
        &&& status::unchanged(before,after)
        &&& before.status_history()==after.status_history()
    }

    pub(super) trait Blocking:status::History {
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

    fn lock_slot<K:CandidateStatus>(kernel:&mut K,target:Target,dir:&Owner)->(r:Result<(),i32>)
        requires owns_candidate(old(kernel),*dir),
        ensures same_status(old(kernel),final(kernel)),
            final(kernel).flock_request().0==flock_number(target) && final(kernel).flock_request().1==dir.slot() &&
            final(kernel).flock_request().2==LOCK_EX, -4095<=final(kernel).flock_request().3<=0,
            r is Ok ==> !(final(kernel).blocker() matches Some(other) && other!=dir.description()),
            r==if final(kernel).flock_request().3<0 {Err((-(final(kernel).flock_request().3 as int)) as i32)} else {Ok(())},
    {
        match libc_flock(kernel,target,dir.raw(),LOCK_EX) {
            Ok(_) => Ok(()),
            Err(error) => Err(error),
        }
    }


    spec fn status_for<K:CandidateStatus>(
        before:&K,after:&K,target:Target,h:Owner,result:Result<acquire::Directory,Error>,
    )->bool {
        exists|raw:Result<Stat,i32>| #[trigger] descriptor_sample(before,after,target,h,raw) &&
            result==match sampled_directory(raw) {Ok(d)=>Ok(d),Err(e)=>Err(Error::Os(e))}
    }

    struct Candidate<K> {
        owner:Option<Owner>, held:bool,
        binding:Option<FileIdentity>,
        checks:Seq<acquire::Check<Owner,Error,K>>,
    }

    spec fn latest<K:Linux>(checks:Seq<acquire::Check<Owner,Error,K>>,dir:Owner)->acquire::Directory
        decreases checks.len(),
    {
        if checks.len()==0 {acquire::Directory{identity:K::inode(dir.description()),uid:0,mode:0}} else {
            match checks.last() {
                acquire::Check::Status(h,Ok(status),_,_) if h==dir => status,
                _ => latest::<K>(checks.drop_last(),dir),
            }
        }
    }

    // One Linux actor moves into the active ReadDir. The cursor retains
    // the candidate table without the transient stream until its destructor.
    struct NativeScratch<K:Linux,C> {
        path:ScratchPath<Option<K>>, cwd:Cwd<C>, target:Target,
        cursor:Ghost<Option<ListingKey<K>>>,
        anchor:Ghost<Option<(Seq<u8>,Result<(),Reason<i32>>)>>,
        candidate:Ghost<Candidate<K>>, failed:Ghost<Option<Error>>,
    }

    impl<K:Rebindings+ReadDirectory,C:CwdKernel> acquire::Acquire
        for NativeScratch<K,C> {
        type Error=Error;
        type Handle=Owner;
        type Listing=K::Listing;
        type Actor=K;

        closed spec fn failed(&self)->Option<Error> {self.failed@}
        closed spec fn physical(&self)->K {
            match self.path.1 {Some(io)=>io,None=>self.cursor@.unwrap().1}
        }

        closed spec fn anchored(&self)->bool {
            self.anchor@ matches Some((_,Ok(())))
        }
        closed spec fn consistent(&self)->bool {
            &&& self.candidate@.owner matches Some(f) ==> self.anchored() && !self.path.0@.contains(0u8) &&
                live(self.descriptors(),f)
            &&& match self.path.1 {
                Some(io)=>self.cursor@ is None && io.returning_context(),
                None=>self.cursor@ matches Some((target,_)) && target==self.target,
            }
            &&& C::libc()==self.target
            &&& self.cwd.first_capture()
            &&& match self.anchor@ {
                Some((input,r))=>public::anchored(input,self.cwd.observations(),self.path.0,r),
                None=>self.cwd.observations().len()==0,
            }
        }
        closed spec fn fresh(&self)->bool { self.anchor@ is None && self.cwd.unused() && self.cwd.observations().len()==0 }
        closed spec fn descriptors(&self)->DescriptorTable {
            descriptor_view(&self.physical())
        }
        closed spec fn slot(h:Owner)->u32 { h.slot() }
        closed spec fn description(h:Owner)->int { h.description() }
        closed spec fn spelling(&self)->Seq<u8> { self.path.0@ }
        closed spec fn original(&self)->Seq<u8> {
            match self.anchor@ {Some((s,_))=>s,None=>self.path.0@}
        }
        closed spec fn observed(&self,dir:Owner)->acquire::Directory {
            acquire::Directory{identity:K::inode(dir.description()),..latest::<K>(self.candidate@.checks,dir)}
        }
        closed spec fn admission(&self)->Seq<acquire::Check<Owner,Error,K>> {self.candidate@.checks}
        closed spec fn recorded(check:acquire::Check<Owner,Error,K>)->bool {
            match check {
                acquire::Check::Status(h,result,before,after)=>status_for(&before,&after,C::libc(),h,result),
                acquire::Check::Lock(h,result,before,after)=>{
                    let request=after.flock_request();
                    &&& owns_candidate(&before,h) && same_status(&before,&after)
                    &&& request.0==flock_number(C::libc()) && request.1==h.slot() && request.2==LOCK_EX
                    &&& -4095<=request.3<=0
                    &&& result is Ok ==> !(after.blocker() matches Some(other) && other!=h.description())
                    &&& result==if request.3<0 {Err(Error::Os((-(request.3 as int)) as i32))} else {Ok(())}
                },
            }
        }
        closed spec fn locked(&self)->Option<Owner> {
            if self.candidate@.held {self.candidate@.owner} else {None}
        }
        closed spec fn candidate(&self)->Option<Owner> {self.candidate@.owner}
        closed spec fn listing_cursor(&self)->Option<ListingKey<K>> {self.cursor@}
        closed spec fn binding(&self)->Option<FileIdentity> {self.candidate@.binding}
        closed spec fn rebindings(&self)->nat {self.physical().left(self.target,self.spelling())}
        closed spec fn opening(&self,start:Self,r:Result<Option<Owner>,Error>)->bool {
            &&& start.target==self.target && start.spelling()==self.spelling()
            &&& attempted(&start.physical(),&self.physical(),self.target,self.spelling(),r)
        }
        closed spec fn superseded(&self,start:Self,h:Owner)->bool {
            &&& start.target==self.target && start.spelling()==self.spelling()
            &&& displaced(&start.physical(),&self.physical(),self.target,self.spelling(),h)
        }

        fn anchor(&mut self)->Result<(),Reason<Error>> {
            let ghost input=self.path.0@;
            let result=ScratchPath::anchor(&mut self.path,&mut self.cwd);
            proof {
                Cwd::<C>::first_effect(old(self).cwd,self.cwd);
                self.anchor=Ghost(Some((input,result)));
            }
            match result {
                Ok(())=>Ok(()),
                Err(Reason::Io(error))=>{
                    proof {self.failed=Ghost(Some(Error::Os(error)));}
                    Err(Reason::Io(Error::Os(error)))
                },
                Err(_)=>Err(Reason::InvalidDirectoryPath),
            }
        }

        fn open(&mut self)->Result<Option<Owner>,Error> {
            let result=ScratchPath::open(&mut self.path,self.target);
            proof {
                if result==Ok(None) {
                    self.physical().missed(&old(self).physical(),self.target,self.spelling());
                }
                self.failed=Ghost(result.err());
                self.candidate=Ghost(Candidate{owner:match &result {Ok(h)=>*h,Err(_)=>None},
                    held:false,binding:None,..self.candidate@});
            }
            result
        }

        fn discard(&mut self,dir:Owner) {
            ScratchPath::discard(&mut self.path,self.target,dir);
            proof {
                assert forall|start:Self| #[trigger] old(self).superseded(start,dir) implies self.rebindings()<start.rebindings() by {
                    self.physical().retired(&start.physical(),&old(self).physical(),self.target,self.spelling(),dir);
                }
                self.candidate=Ghost(Candidate{owner:None,held:false,..self.candidate@});
            }
        }

        fn metadata(&mut self,dir:&Owner)->Result<acquire::Directory,Error> {
            let sample=directory_metadata(descriptor_status(self.path.1.as_mut().unwrap(),self.target,dir));
            let result=report(sample,&mut self.failed);
            proof {
                let event=acquire::Check::Status(*dir,result,old(self).physical(),self.physical());
                self.candidate=Ghost(Candidate{checks:self.admission().push(event),..self.candidate@});
            }
            result
        }

        fn lock(&mut self,dir:&Owner)->Result<(),Error> {
            let raw=lock_slot(self.path.1.as_mut().unwrap(),self.target,dir);
            let result=report(raw,&mut self.failed);
            proof {
                let event=acquire::Check::Lock(*dir,result,old(self).physical(),self.physical());
                self.candidate=Ghost(Candidate{held:result is Ok,checks:self.admission().push(event),..self.candidate@});
            }
            result
        }

        fn path_identity(&mut self)->Result<Option<FileIdentity>,Error> {
            let result=binding(self.path.1.as_mut().unwrap(),self.target,&self.path.0);
            proof {
                assert(binding_observed(&old(self).path.1.unwrap(),&self.path.1.unwrap(),self.target,self.path.0@,result));
                if let Ok(binding)=result {self.candidate=Ghost(Candidate{binding,..self.candidate@});}
            }
            let answer=report(result,&mut self.failed);
            assert(self.failed@ matches Some(Error::Os(e)) ==>
                binding_observed(&old(self).path.1.unwrap(),&self.path.1.unwrap(),self.target,self.path.0@,Err(e)));
            answer
        }

        fn entries(&mut self,dir:&Owner,owner:u32,marker:&[u8])->Result<K::Listing,Error> {
            let path = crate::staged::slot_path(dir.file.raw_slot());
            let actor = self.path.1.take().unwrap();
            let (idle, result) = actor.read_directory(self.target, dir, &path, owner, marker);
            self.path.1 = idle;
            proof {
                if let Ok(list) = &result {
                    self.cursor = Ghost(Some(list.cursor()));
                }
                self.failed = Ghost(result.err());
            }
            result
        }

        fn finish_entries(&mut self,list:K::Listing) {
            proof { self.failed = Ghost(list.failed()); }
            self.path.1 = Some(K::close_read_directory(list));
            proof { self.cursor = Ghost(None); }
        }

    }

    impl<K:Rebindings+ReadDirectory,C:CwdKernel> super::public::Location
        for NativeScratch<K,C> {
        fn export(&self)->(r:Vec<u8>) { self.path.0.clone() }
    }

    impl<K:Rebindings+ReadDirectory,C:CwdKernel>
        NativeScratch<K,C> {
        fn acquire_with_marker<U:Credentials>(&mut self,uid:&U,
            receipt:&mut Ghost<Option<acquire::Preparation<Error>>>,observed:&mut Ghost<Option<public::Record<Owner,Error>>>,marker:&[u8])
            ->(r:Result<ScratchDirectory<Owner>,ScratchAcquireError<Error>>)
            requires old(receipt)@ is None, old(self).consistent(), old(self).failed() is None, old(self).fresh(), old(self).candidate() is None, old(self).listing_cursor() is None,
            ensures
                final(observed)@ matches Some(raw) && public::acquisition(*old(self),*final(self),uid.effective(),marker@,raw,final(receipt)@,r),
                r matches Ok(dir) ==> public::holds_owner(&final(self).path.1.unwrap(),Some(dir)) && public::release_spelling(Some(dir)),
        {
            let result=ScratchDirectory::acquire_with_marker(self,uid,receipt,observed,marker);
            proof { if let Ok(dir)=&result { public::handoff(&self.path.1.unwrap(),*dir); } }
            result
        }

        fn acquire<U:Credentials>(&mut self,uid:&U,
            receipt:&mut Ghost<Option<acquire::Preparation<Error>>>,observed:&mut Ghost<Option<public::Record<Owner,Error>>>)
            ->(r:Result<ScratchDirectory<Owner>,ScratchAcquireError<Error>>)
            requires old(receipt)@ is None, old(self).consistent(), old(self).failed() is None, old(self).fresh(), old(self).candidate() is None, old(self).listing_cursor() is None,
            ensures
                final(observed)@ matches Some(raw) && public::acquisition(*old(self),*final(self),uid.effective(),b".tool-wrapper"@,raw,final(receipt)@,r),
                r matches Ok(dir) ==> public::holds_owner(&final(self).path.1.unwrap(),Some(dir)) && public::release_spelling(Some(dir)),
        {
            let result=ScratchDirectory::acquire(self,uid,receipt,observed);
            proof { if let Ok(dir)=&result { public::handoff(&self.path.1.unwrap(),*dir); } }
            result
        }
    }
}
