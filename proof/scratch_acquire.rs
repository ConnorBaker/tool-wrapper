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
    use acquire::{CandidateDirectory,EEXIST};
    use super::public::ScratchPath;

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

    impl<K:Linux+native_mkdir::Kernel> CandidateDirectory for ScratchPath<Option<K>> {
        type Context=Target;
        type Handle=Owner;
        type Error=Error;

        closed spec fn ready(&self)->bool { self.1 is Some }
        closed spec fn code(error:&Error)->Option<i32> {
            match *error { Error::Os(e)=>Some(e), Error::InvalidPath=>None }
        }
        closed spec fn admitted(start:&Self,current:&Self,target:Target)->bool {
            &&& start.1 is Some && current.1 is Some && current.0==start.0
            &&& !start.0@.contains(0u8)
            &&& {
                let made=current.1.unwrap();
                let raw=made.mkdirs().last().raw;
                native_mkdir::returned(&start.1.unwrap(),&made,
                    native_mkdir::arguments(target.abi(),0o700),start.0@,raw)
                    && (native_mkdir::result(raw)==Ok(()) || native_mkdir::result(raw)==Err(Error::Os(EEXIST)))
            }
        }
        closed spec fn attempted(start:&Self,end:&Self,target:Target,r:Result<Option<Owner>,Error>)->bool {
            &&& start.1 is Some && end.1 is Some && end.0==start.0
            &&& native_commit::retains(&start.1.unwrap(),&end.1.unwrap())
            &&& attempted(&start.1.unwrap(),&end.1.unwrap(),target,start.0@,r)
        }

        fn errno(error:&Error)->Option<i32> {
            match *error { Error::Os(e)=>Some(e), Error::InvalidPath=>None }
        }
        fn create(&mut self,target:Target)->Result<(),Error> {
            mkdir(self.1.as_mut().unwrap(),target,&self.0,0o700)
        }
        fn open(&mut self,target:Target,origin:Ghost<Self>)->Result<Owner,Error> {
            match open_directory(self.1.as_mut().unwrap(),target,None,&self.0) {
                Ok(dir)=>Ok(dir),
                Err(error)=>Err(Error::Os(error)),
            }
        }
    }

    trait CandidateStatus:Linux + native_fd_status::Kernel + Blocking {}

    spec fn binding_observed<K:native_path_status::Kernel>(
        before:&K,after:&K,target:Target,path:Seq<u8>,r:Result<Option<FileIdentity>,Error>,
    )->bool {
        &&& native_path_status::unchanged(before,after)
        &&& exists|reply:Result<Stat,i32>| sampled(before,after,target,path,reply)
            && r==match reply {
                Ok(s)=>Ok(Some((s.dev,s.ino))),Err(e) if e==ENOENT=>Ok(None),Err(e)=>Err(Error::Os(e)),
            }
    }

    spec fn returned_close<K:Linux>(before:&K,after:&K,target:Target,h:Owner)->bool {
        &&& descriptor_frame(before,after)
        &&& exists|raw:i64| -4095<=raw<=0 && #[trigger] observed_close(before,after,close_call(target.abi(),h.slot() as i32),raw)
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
        let info=native_path_status::lstat(io,target,path);
        proof {
            reveal(sampled);
            assert(sampled(old(io),io,target,path@,info));
        }
        match identity_result(info) { Ok(binding)=>Ok(binding), Err(e)=>Err(Error::Os(e)) }
    }
}

verus! {
    // The cursor holds the actor while ReadDir owns the transient slot. Its
    // Entries operations are the Rust ReadDir/DirEntry and metadata contracts
    // in the production scratch adapter.
    type ListingKey<K> = (Target, K);

    // The listed names are projected from the actor's namespace at the live
    // descriptor's directory object, independent of the reusable slot number.
    spec fn directory_listing<K: Linux + Branch>(
        actor: &K, owner: Owner, listing: prepare::Listing<Error>,
    ) -> bool {
        let entries = actor.frame().entries;
        &&& actor.slots().contains_key(owner.slot())
        &&& actor.slots()[owner.slot()].descriptor.description == owner.description()
        &&& actor.slots()[owner.slot()].directory matches Some(parent)
        &&& (listing.marker is Missing) == !entries.contains_key((parent, listing.context.marker_name))
        &&& listing.contents.dom() == entries.dom()
            .filter(|key:crate::native_unlink::Name| key.0 == parent && key.1 != listing.context.marker_name)
            .map(|key:crate::native_unlink::Name| key.1)
        &&& forall|name:Seq<u8>| #[trigger] listing.contents.contains_key(name) ==> {
            let key = (parent,name);
            let scope = actor.frame().scope;
            let node = listing.contents[name];
            &&& node.directory == scope.directories.contains(entries[key])
            &&& node.directory ==> scope.names.contains_key(key) &&
                traversal::subtree(traversal::namespace_at(scope,entries),scope.names[key]) == Some(node.descendants)
        }
    }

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
                    list@.context.directory == crate::file_identity::inode(dir.description()) &&
                    list@.context.owner == owner && list@.context.marker_name == marker@ &&
                    list@.selected is None && list@.removals.len() == 0 &&
                    list.cursor() == (target, self) && directory_listing(&self, *dir, list@),
                Err(_) => r.0 matches Some(after) &&
                    native_commit::retains(&self, &after) &&
                    after.slots() == self.slots() && after.allocations() == self.allocations() &&
                    after.returning_context() == self.returning_context(),
            };

        fn close_read_directory(list:Self::Listing, directory:Ghost<Owner>) -> (after:Self)
            requires list.connected(), live(descriptor_view(&list.cursor().1), directory@),
            ensures native_commit::retains(&list.cursor().1, &after),
                after.slots() == list.cursor().1.slots(), after.allocations() == list.cursor().1.allocations(),
                after.returning_context(), directory_listing(&after, directory@, list@);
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
        match libc_flock(kernel,target,dir.raw(),LOCK_EX) {
            Ok(_) => Ok(()),
            Err(error) => Err(Error::Os(error)),
        }
    }

    spec fn status_for<K:CandidateStatus>(
        before:&K,after:&K,target:Target,h:Owner,result:Result<acquire::Directory,Error>,
    )->bool {
        exists|raw:Result<Stat,i32>| #[trigger] descriptor_sample(before,after,target,h,raw) &&
            result==match raw {
                Ok(info)=>Ok(acquire::Directory{identity:(info.dev,info.ino),uid:info.uid,mode:info.mode}),
                Err(e)=>Err(Error::Os(e)),
            }
    }

    enum Candidate {
        Vacant,
        Open(Owner),
        Locked(Owner),
    }

    // One Linux actor moves into the active ReadDir. The cursor retains
    // the candidate table without the transient stream until its destructor.
    struct NativeScratch<K:Linux,C> {
        path:ScratchPath<Option<K>>, cwd:Cwd<C>, target:Target,
        cursor:Ghost<Option<ListingKey<K>>>,
        anchor:Ghost<Option<(Seq<u8>,Result<(),Reason<i32>>)>>,
        candidate:Ghost<Candidate>,
    }

    impl<K:Rebindings+ReadDirectory,C:CwdKernel> acquire::Acquire
        for NativeScratch<K,C> {
        type Error=Error;
        type Handle=Owner;
        type Listing=K::Listing;
        type Actor=K;

        closed spec fn physical(&self)->K {
            match self.path.1 {Some(io)=>io,None=>self.cursor@.unwrap().1}
        }

        closed spec fn consistent(&self)->bool {
            &&& self.candidate() matches Some(f) ==> self.place().anchored && !self.path.0@.contains(0u8) &&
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
        closed spec fn place(&self)->acquire::Place {
            let anchored = self.anchor@ matches Some((_,Ok(())));
            let original = match self.anchor@ {Some((s,_))=>s,None=>self.path.0@};
            acquire::Place {spelling:self.path.0@,anchored,original}
        }
        closed spec fn identity(h:Owner)->FileIdentity { crate::file_identity::inode(h.description()) }
        closed spec fn opened(path:Seq<u8>,h:Owner,before:&K,after:&K)->bool {
            attempted(before,after,C::libc(),path,Ok(Some(h)))
        }
        closed spec fn sampled(h:Owner,result:Result<acquire::Directory,Error>,before:&K,after:&K)->bool {
            status_for(before,after,C::libc(),h,result)
        }
        closed spec fn flocked(h:Owner,result:Result<(),Error>,before:&K,after:&K)->bool {
            locked_slot(before,after,C::libc(),h,result)
        }
        closed spec fn looked_up(path:Seq<u8>,h:Owner,result:Result<Option<FileIdentity>,Error>,before:&K,after:&K)->bool {
            live(descriptor_view(before),h) && binding_observed(before,after,C::libc(),path,result)
        }
        closed spec fn retired(h:Owner,before:&K,after:&K)->bool {
            &&& live(descriptor_view(before),h) && returned_close(before,after,C::libc(),h)
            &&& descriptor_view(after)==descriptor_view(before).remove(h.slot())
        }
        closed spec fn locked(&self)->Option<Owner> {
            match self.candidate@ {Candidate::Locked(h)=>Some(h),_=>None}
        }
        closed spec fn candidate(&self)->Option<Owner> {
            match self.candidate@ {Candidate::Open(h)|Candidate::Locked(h)=>Some(h),Candidate::Vacant=>None}
        }
        closed spec fn listing_cursor(&self)->Option<ListingKey<K>> {self.cursor@}
        closed spec fn listed(actor:&K,dir:Owner,listing:prepare::Listing<Error>)->bool {
            directory_listing(actor,dir,listing)
        }
        closed spec fn rebindings(actor:&K,path:Seq<u8>)->nat {actor.left(C::libc(),path)}

        fn anchor(&mut self)->Result<(),Reason<Error>> {
            let ghost input=self.path.0@;
            let result=ScratchPath::anchor(&mut self.path,&mut self.cwd);
            proof {
                Cwd::<C>::first_effect(old(self).cwd,self.cwd);
                self.anchor=Ghost(Some((input,result)));
            }
            match result {
                Ok(())=>Ok(()),
                Err(Reason::Io(error))=>Err(Reason::Io(Error::Os(error))),
                Err(_)=>Err(Reason::InvalidDirectoryPath),
            }
        }

        fn open(&mut self)->Result<Option<Owner>,Error> {
            let result=acquire::open_candidate(&mut self.path,self.target);
            proof {
                if result==Ok(None) {
                    self.physical().missed(&old(self).physical(),self.target,self.place().spelling);
                }
                self.candidate=Ghost(match &result {Ok(Some(h))=>Candidate::Open(*h),_=>Candidate::Vacant});
            }
            result
        }

        fn discard(&mut self,dir:Owner,retry:Ghost<Option<(K,K,K,Option<FileIdentity>)>>) {
            close_owned(self.path.1.as_mut().unwrap(),self.target,dir);
            proof {
                if let Some((origin,opened,locked,binding)) = retry@ {
                    self.physical().retired(&origin,&opened,&locked,&old(self).physical(),self.target,self.place().spelling,dir,binding);
                }
                self.candidate=Ghost(Candidate::Vacant);
            }
        }

        fn metadata(&mut self,dir:&Owner)->Result<acquire::Directory,Error> {
            match descriptor_status(self.path.1.as_mut().unwrap(),self.target,dir) {
                Ok(info)=>Ok(acquire::Directory{identity:file_identity(&info),uid:info.uid,mode:info.mode}),
                Err(e)=>Err(Error::Os(e)),
            }
        }

        fn lock(&mut self,dir:&Owner)->Result<(),Error> {
            let result=lock_slot(self.path.1.as_mut().unwrap(),self.target,dir);
            proof {
                if result is Ok {self.candidate=Ghost(Candidate::Locked(*dir));}
            }
            result
        }

        fn path_identity(&mut self)->Result<Option<FileIdentity>,Error> {
            binding(self.path.1.as_mut().unwrap(),self.target,&self.path.0)
        }

        fn entries(&mut self,path:Vec<u8>,owner:u32,marker:&[u8],dir:&Owner,checked:Ghost<(K,acquire::Directory)>)->Result<K::Listing,Error> {
            let actor = self.path.1.take().unwrap();
            let (idle, result) = actor.read_directory(self.target, dir, &path, owner, marker);
            self.path.1 = idle;
            proof {
                if let Ok(list) = &result {
                    self.cursor = Ghost(Some(list.cursor()));
                }
            }
            result
        }

        fn finish_entries(&mut self,list:K::Listing) {
            let dir = Ghost(self.locked().unwrap());
            self.path.1 = Some(K::close_read_directory(list,dir));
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
            receipt:&mut Ghost<acquire::Receipt<Self>>,observed:&mut Ghost<Option<public::Record<Owner,Error>>>,marker:&[u8])
            ->(r:Result<ScratchDirectory<Owner>,ScratchAcquireError<Error>>)
            requires old(receipt)@ == acquire::empty::<Self>(), old(self).consistent(), old(self).fresh(), old(self).candidate() is None, old(self).listing_cursor() is None,
            ensures
                final(observed)@ matches Some(raw) && public::acquisition(*old(self),*final(self),uid.effective(),marker@,raw,final(receipt)@,r),
                r matches Ok(dir) ==> public::holds_owner(&final(self).path.1.unwrap(),Some(dir)) && public::release_spelling(Some(dir)),
        {
            let result=ScratchDirectory::acquire_with_marker(self,uid,receipt,observed,marker);
            proof { if let Ok(dir)=&result { public::handoff(&self.path.1.unwrap(),*dir); } }
            result
        }

        fn acquire<U:Credentials>(&mut self,uid:&U,
            receipt:&mut Ghost<acquire::Receipt<Self>>,observed:&mut Ghost<Option<public::Record<Owner,Error>>>)
            ->(r:Result<ScratchDirectory<Owner>,ScratchAcquireError<Error>>)
            requires old(receipt)@ == acquire::empty::<Self>(), old(self).consistent(), old(self).fresh(), old(self).candidate() is None, old(self).listing_cursor() is None,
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
