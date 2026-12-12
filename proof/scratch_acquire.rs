//! Native scratch requests and their ordinary Linux replies.

use super::*;
use crate::native_commit::{self, Observations};
use crate::native_direct_output::close_call;
use crate::native_directory::{self, Physical, Slots};
use crate::native_directory_stat::{self, Observed};
use crate::native_dirstream::release::{self, Streams};
use crate::native_fdopendir::{self, BlockStat};
use crate::native_listing::{DirectoryBuffer, ListingContext};
use crate::native_metadata::marker_stat;
pub(super) use crate::native_metadata::{Stat, file_identity};
use crate::native_pipes as opens;
use crate::native_readdir::{self, Reader, ScanState};
use crate::public_files::{Utf8, descriptor_path};
use crate::unix_path::prefix;
use crate::{
    acquire,
    native_commit::Abi,
    native_fcntl::{self, Target},
    native_mkdir, native_named_entry, native_path_status, native_unlink, prepare,
};
use native_mkdir::{Error, create as mkdir};

verus! {
    const ENOENT:i32 = include!(concat!(env!("RUST_SCRATCH"),"/ENOENT.rs"));
    pub(in crate::scratch_lease) const EEXIST:i32 = include!(concat!(env!("RUST_SCRATCH"),"/EEXIST.rs"));
    use super::public::ScratchPath;

    spec fn created<M:native_mkdir::Kernel>(after:M,path:Seq<u8>)->Result<(),Error> {
        if path.contains(0) {Err(Error::InvalidPath)} else {native_mkdir::result(after.mkdirs().last().raw)}
    }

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

    // Both requests observe the one stored path. The mkdir port records
    // pathname effects and open owns the descriptor table transition.
    impl<K:Linux> ScratchPath<Option<K>> {
        fn open<M:native_mkdir::Kernel>(&mut self,maker:&mut M,target:Target)->(r:Result<Option<Owner>,Error>)
            requires old(self).1 is Some,
            ensures final(self).1 is Some, final(self).0==old(self).0,
                descriptor_frame(&old(self).1.unwrap(),&final(self).1.unwrap()),
                native_commit::retains(&old(self).1.unwrap(),&final(self).1.unwrap()),
                if old(self).0@.contains(0) { *final(maker)==*old(maker) } else {
                    native_mkdir::returned(old(maker),final(maker),native_mkdir::arguments(target.abi(),0o700),old(self).0@,final(maker).mkdirs().last().raw)
                },
                match created(*final(maker),old(self).0@) {
                    Err(e) if e!=Error::Os(EEXIST) => r==Err(e) && final(self).1==old(self).1,
                    _ => exists|opened:Result<Owner,i32>|
                        #[trigger] directory_opened(&old(self).1.unwrap(),&final(self).1.unwrap(),target,None,old(self).0@,opened) &&
                        r==match opened {
                            Ok(file)=>Ok(Some(file)),
                            Err(e) if e==ENOENT=>Ok(None),
                            Err(e)=>Err(Error::Os(e)),
                        }
                },
        {
            include!(concat!(env!("RUST_SCRATCH"),"/acquire_open.rs"))
        }

        fn discard(&mut self,target:Target,dir:Owner)
            requires old(self).1 matches Some(io) && io.returning_context() && live(descriptor_view(&io),dir),
            ensures final(self).1 is Some, final(self).0==old(self).0,
                descriptor_frame(&old(self).1.unwrap(),&final(self).1.unwrap()),
                native_commit::retains(&old(self).1.unwrap(),&final(self).1.unwrap()),
                descriptor_view(&final(self).1.unwrap())==descriptor_view(&old(self).1.unwrap()).remove(dir.slot()),
                exists|raw:i64| -4095<=raw<=0 && #[trigger] observed_close(&old(self).1.unwrap(),&final(self).1.unwrap(),close_call(target.abi(),dir.slot() as i32),raw),
        {
            include!(concat!(env!("RUST_SCRATCH"),"/discard.rs"));
        }
    }

    pub(in crate::scratch_lease) enum Location {
        Path(Seq<u8>),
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
        include!(concat!(env!("RUST_SCRATCH"),"/metadata.rs"))
    }

    fn metadata<K:CandidateStatus>(io:&mut K,target:Target,dir:&Owner)
        ->(r:(Result<acquire::Directory,i32>,Ghost<(Result<Stat,i32>,native_fd_status::Receipt)>))
        requires owns_candidate(old(io),*dir),
        ensures native_path_status::preserved(old(io),final(io)),
            native_fd_status::recorded(old(io),final(io),r.1@.1),
            native_fd_status::observed(target,old(io).linked(),dir.slot() as i32,r.1@.1,r.1@.0),
            r.0==sampled_directory(r.1@.0),
            r.0 matches Ok(d) ==> d.identity==K::inode(dir.description()),
    {
        let slot=dir.raw();
        let (info,receipt)=native_fd_status::fstat(io,target,slot);
        (directory_metadata(info),Ghost((info,receipt@)))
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

    spec fn issued<M:native_mkdir::Kernel>(before:&M,after:&M,target:Target,path:Seq<u8>)->bool {
        &&& !path.contains(0u8)
        &&& native_mkdir::returned(before,after,native_mkdir::arguments(target.abi(),0o700),path,after.mkdirs().last().raw)
        &&& created(*after,path) is Ok || created(*after,path)==Err(Error::Os(EEXIST))
    }

    spec fn displaced<K:CandidateStatus>(before:&K,sampled:&K,target:Target,path:Seq<u8>,h:Owner)->bool {
        exists|locked:K,binding:Option<FileIdentity>|
            directory_opened(before,&locked,target,None,path,Ok(h)) &&
            #[trigger] binding_observed(&locked,sampled,target,path,Ok(binding)) &&
            binding!=Some(K::inode(h.description()))
    }

    // Only consecutive retries of this anchored path need be finite.
    // A successful mkdir or EEXIST alone never requires a decrease.
    trait Rebindings<K:CandidateStatus>:native_mkdir::Kernel+Sized {
        spec fn left(&self,io:K,target:Target,path:Seq<u8>)->nat;

        proof fn missed(&self,prior:&Self,before:&K,after:&K,target:Target,path:Seq<u8>)
            requires issued(prior,self,target,path), descriptor_frame(before,after),
                directory_opened(before,after,target,None,path,Err(ENOENT)),
            ensures self.left(*after,target,path)<prior.left(*before,target,path);

        proof fn retired(&self,prior:&Self,before:&K,sampled:&K,after:&K,target:Target,path:Seq<u8>,h:Owner)
            requires issued(prior,self,target,path), descriptor_frame(before,after),
                displaced(before,sampled,target,path,h),
                exists|raw:i64| -4095<=raw<=0 && #[trigger] observed_close(sampled,after,close_call(target.abi(),h.slot() as i32),raw),
            ensures self.left(*after,target,path)<prior.left(*before,target,path);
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
        include!(concat!(env!("RUST_SCRATCH"),"/release_binding_projection.rs"))
    }
    struct DirectoryFacts {
        root:Seq<u8>, context:prepare::DirectoryContext,
        cursor:u32,
    }
    spec fn listing_status_scope<K:traversal::Branch>(
        io:&K,world:DirectoryFacts,key:usize,target:Target,
    )->bool {
        &&& io.frame().listing.stream==Some((world.cursor,key,target))
        &&& io.frame().listing.open_path==world.root
        &&& io.frame().listing.marker.0==world.context.marker_name
        &&& traversal::bound_directory(io,world.root,world.cursor)
        &&& io.allocations().contains_pair(key,world.cursor as i32)
        &&& native_directory::has_slot(io.slots(),world.cursor as i32)
    }

    spec fn status_receipts<K:native_path_status::History>(io:&K)->Seq<native_path_status::Observation> {
        native_path_status::History::status_history(io)
    }

    trait ListingStatus:native_path_status::Kernel + traversal::Branch {
        // In the locked, stable directory, the no-follow observation is about
        // the link selected in the same retained root as the live listing.
        proof fn marker_observed(&self,before:&Self,world:DirectoryFacts,key:usize,target:Target,
                reply:Result<Stat,i32>)
            requires listing_status_scope(before,world,key,target), native_path_status::unchanged(before,self),
                status_receipts(before).is_prefix_of(status_receipts(self)),
                native_path_status::observed(target,before.linked(),prefix(world.root)+world.context.marker_name,
                    status_receipts(self).skip(status_receipts(before).len() as int),reply),
            ensures match reply {
                Ok(stat)=>before.frame().listing.marker.1==Some(marker_stat(stat)),
                Err(e) if e==ENOENT=>before.frame().listing.marker.1 is None,
                _=>true,
            };

        proof fn entry_observed(&self,before:&Self,world:DirectoryFacts,key:usize,target:Target,
                name:Seq<u8>,reply:Result<Stat,i32>)
            requires listing_status_scope(before,world,key,target), native_path_status::unchanged(before,self),
                status_receipts(before).is_prefix_of(status_receipts(self)),
                native_path_status::entry_observed(target,before.linked(),world.cursor as i32,world.root,name,
                    status_receipts(self).skip(status_receipts(before).len() as int),reply),
            ensures reply matches Ok(stat) ==> name!=world.context.marker_name && directory_contents(before,world).contains_key(name) ==>
                (stat.mode & 0o170000==0o040000)==directory_contents(before,world)[name].directory;
    }

    fn marker_file(info:Stat)->(m:prepare::MarkerFile)
        ensures m.regular==(info.mode & 0o170000 == 0o100000) && m.uid==info.uid && m.links==info.links && m.size==info.size,
    {
        include!(concat!(env!("RUST_SCRATCH"),"/marker_file.rs"))
    }
    fn marker_status<K:ListingStatus>(io:&mut K,target:Target,root:&[u8],name:&[u8],
            Ghost(world):Ghost<DirectoryFacts>,Ghost(key):Ghost<usize>)->(r:Result<Stat,i32>)
        requires listing_status_scope(old(io),world,key,target), !root@.contains(0u8),
            root@==world.root, name@==world.context.marker_name, prepare::component(name@),
        ensures native_path_status::unchanged(old(io),final(io)),
            native_path_status::observed(target,old(io).linked(),prefix(root@)+name@,
                status_receipts(final(io)).skip(status_receipts(old(io)).len() as int),r),
            match r {
                Ok(stat)=>old(io).frame().listing.marker.1==Some(marker_stat(stat)),
                Err(e) if e==ENOENT=>old(io).frame().listing.marker.1 is None,
                _=>true,
            },
    {
        let ghost before=*io;
        let path=native_path_status::joined(root,name);
        let r=native_path_status::lstat(io,target,&path);
        proof {io.marker_observed(&before,world,key,target,r);}
        r
    }

    fn inspect<K:ListingStatus>(io:&mut K,target:Target,root:&[u8],name:&[u8],
            Ghost(world):Ghost<DirectoryFacts>,Ghost(key):Ghost<usize>)->(r:Result<Option<prepare::MarkerFile>,i32>)
        requires listing_status_scope(old(io),world,key,target), !root@.contains(0u8),
            root@==world.root, name@==world.context.marker_name, prepare::component(name@),
        ensures native_path_status::unchanged(old(io),final(io)),
            exists|reply:Result<Stat,i32>| #[trigger] native_path_status::observed(target,old(io).linked(),prefix(root@)+name@,
                status_receipts(final(io)).skip(status_receipts(old(io)).len() as int),reply) && match (reply,r) {
                    (Ok(s),Ok(Some(m)))=>m==marker_stat(s),
                    (Err(e),Ok(None))=>e==ENOENT,
                    (Err(e),Err(reported))=>reported==e && e!=ENOENT,
                    _=>false,
                },
            r matches Ok(m) ==> m==old(io).frame().listing.marker.1,
    {
        include!(concat!(env!("RUST_SCRATCH"),"/inspect.rs"))
    }

}

verus! {
    pub(in crate::scratch_lease) struct Key { pub(in crate::scratch_lease) root:Vec<u8>, pub(in crate::scratch_lease) name:Vec<u8>, pub(in crate::scratch_lease) dtype:u32 }
    impl Key {
        fn bytes(&self)->(r:Vec<u8>) ensures r@==self.name@ {self.name.clone()}
    }
    fn name_pair(entry:Key)->(r:(Key,Vec<u8>)) ensures r.0==entry && r.1@==entry.name@ {
        include!(concat!(env!("RUST_SCRATCH"),"/name_pair.rs"))
    }
    fn stat_mode(stat:Stat)->(r:u32) ensures r==stat.mode {stat.mode}
    spec fn dot_bytes(name:Seq<u8>)->bool {
        (name.len()==1 || name.len()==2) && name[0]==b'.' && (name.len()==1 || name[1]==b'.')
    }

    spec fn visitable<K:traversal::Branch>(actor:&K,world:DirectoryFacts,key:Key)->bool {
        &&& key.root@==world.root && prepare::component(key.name@)
        &&& if key.name@==world.context.marker_name {actor.frame().listing.marker.1 is Some} else {
            let contents=directory_contents(actor,world);
            contents.contains_key(key.name@) &&
            (known(key.dtype) ==> (key.dtype==DT_DIR)==contents[key.name@].directory)
        }
    }

    fn dot_name(name:&[u8])->(yes:bool)
        ensures yes==dot_bytes(name@),
    {
        (name.len()==1 || name.len()==2) && name[0]==b'.' && (name.len()==1 || name[1]==b'.')
    }

    use native_readdir::{Row, unread};

    // Discard the two special names at the std::fs boundary. Every other
    // entry still carries the exact d_type and filename of its native row.
    closed spec fn children(rows:Seq<Row>)->Seq<Row>
        decreases rows.len(),
    {
        if rows.len()==0 {Seq::empty()} else {
            let tail=children(rows.drop_first());
            if dot_bytes(rows[0].0) {tail} else {seq![rows[0]]+tail}
        }
    }

    // Only preparation requires a complete listing of the stable directory.
    // Deleting the selected name leaves precisely the suffix to be visited.
    closed spec fn covers(rows:Seq<Row>,world:DirectoryFacts,present:bool,contents:prepare::Contents)->bool
        decreases rows.len(),
    {
        if rows.len()==0 {contents.dom().is_empty()} else {
            let (name,kind)=rows[0];
            &&& prepare::component(name)
            &&& if name==world.context.marker_name {present} else {
                &&& contents.contains_key(name)
                &&& known(kind as u32) ==> (kind==DT_DIR)==contents[name].directory
            }
            &&& covers(rows.drop_first(),world,present,if name==world.context.marker_name {contents} else {contents.remove(name)})
        }
    }

    spec fn pending<K:traversal::Branch,S:Reader<World=DirectoryFacts>>(io:&K,stream:S,contents:prepare::Contents)->bool {
        &&& io.frame().listing.marker.0==stream.world().context.marker_name
        &&& covers(children(unread(stream)),stream.world(),io.frame().listing.marker.1 is Some,contents)
    }

    fn stream_next<S:Reader>(io:&mut S,ended:&mut bool,root:&Vec<u8>)->(r:Option<Result<Key,i32>>)
        requires native_readdir::valid(*old(io)), *old(ended) ==> children(unread(*old(io))).len()==0,
        ensures native_readdir::valid(*final(io)), native_readdir::same_stream(*old(io),*final(io)),
            match r {
                None=>children(unread(*old(io))).len()==0 && children(unread(*final(io))).len()==0 && *final(ended),
                Some(Err(e))=>*final(ended) && final(io).error()==e && e!=0,
                Some(Ok(key))=> {
                    &&& !*final(ended) && unread(*final(io)).len()<unread(*old(io)).len()
                    &&& prepare::component(key.name@) && key.root@==root@
                    &&& children(unread(*old(io)))==seq![(key.name@,key.dtype as u8)]+children(unread(*final(io)))
                    &&& exists|prior:S,raw:native_readdir::Record|
                        #[trigger] native_directory::sample(prior,*final(io),Some(raw)) &&
                        raw.name@==key.name@ && raw.dtype==key.dtype
                },
            },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/std_readdir_ended.rs"));
        loop
            invariant native_readdir::valid(*io), !*ended, native_readdir::same_stream(*old(io),*io),
                unread(*io).len()<=unread(*old(io)).len(), children(unread(*io))==children(unread(*old(io))),
            decreases unread(*io).len(),
        {
            let ghost before=*io;
            let Some(key)=native_directory::sample_row(io) else {
                proof {reveal(children);}
                return include!(concat!(env!("RUST_SCRATCH"),"/std_readdir_null.rs"));
            };
            proof {
                reveal(children);
                assert(unread(before).drop_first() =~= unread(*io));
                assert(unread(before)[0]==(key.name@,key.dtype));
            }
            include!(concat!(env!("RUST_SCRATCH"),"/std_readdir_dot.rs"));
            return Some(Ok(Key{root:root.clone(),name:key.name,dtype:key.dtype as u32}));
        }
    }

    struct ProcDirectory {
        candidate:u32, description:int, context:prepare::DirectoryContext, table:DescriptorTable,
    }

    spec fn retained_candidate<K:Physical+?Sized>(io:&K,scope:ProcDirectory)->bool {
        &&& descriptor_view(io)==scope.table
        &&& scope.table.contains_key(scope.candidate) && scope.table[scope.candidate].description==scope.description
        &&& K::inode(scope.description)==scope.context.directory
    }

    spec fn reopened_slot(scope:ProcDirectory,slots:Slots,fd:u32)->bool {
        &&& !scope.table.contains_key(fd) && slots.contains_key(fd)
        &&& native_directory::descriptors(slots.remove(fd))==scope.table
        &&& slots[fd].descriptor.close_on_exec
        &&& forall|previous:u32| #[trigger] scope.table.contains_key(previous) ==>
            scope.table[previous].description!=slots[fd].descriptor.description
    }

    spec fn directory_open(target:Target,path:Seq<u8>)->Call {
        match target {
            Target::Gnu(Abi::Arm)=>Call::Open(56,Some(-100i32),path,542720,0),
            Target::Gnu(Abi::X86)=>Call::Open(257,Some(-100i32),path,591872,0),
            Target::Musl(Abi::Arm)=>Call::Open(56,Some(-100i32),path,671744,0),
            Target::Musl(Abi::X86)=>Call::Open(2,None,path,622592,0),
        }
    }

    fn directory_request(target:Target,path:&[u8])->(r:OpenRequest<'_>)
        ensures r.call()==directory_open(target,path@),
    {
        match target {
            Target::Gnu(Abi::Arm)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-gnu-aarch64.rs")),
            Target::Gnu(Abi::X86)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-gnu-x86_64.rs")),
            Target::Musl(Abi::Arm)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-musl-aarch64.rs")),
            Target::Musl(Abi::X86)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-musl-x86_64.rs")),
        }
    }

    // The retained listing fixes the parent spelling and directory object.
    // Coordinates stay meaningful even after the selected child is gone.
    spec fn child_focus<K:traversal::Branch>(io:&K,base:traversal::CoordinateScope,child:traversal::CoordinateScope)->bool {
        let name=child.root.1.1;
        &&& io.frame().listing.open_path==base.root.0
        &&& io.frame().listing.stream matches Some((slot,_,_))
        &&& io.slots().contains_key(slot) && io.slots()[slot].directory==Some(child.root.1.0)
        &&& prepare::component(name)
        &&& child==traversal::focused(base,prefix(base.root.0)+name,child.root.1)
        &&& base.names.contains_pair(base.root.1,base.target)
        &&& base.names.contains_pair(child.root.1,base.target.push(name))
    }

    trait ReadDirectory: traversal::Branch + ListingStatus {
        type ListingStream:Reader<World=DirectoryFacts>;

        // The kernel commits at most the new link and its fresh descriptor.
        // A retryable interruption leaves the incoming directory in place.
        fn marker_open_word(&mut self,target:Target,request:OpenRequest<'_>,
            Ghost(world):Ghost<DirectoryFacts>,Ghost(key):Ghost<usize>)->(raw:i64)
            requires listing_status_scope(old(self),world,key,target), old(self).frame().listing.marker.1 is None,
                request.call()==opens::marker_call(target,prefix(world.root)+world.context.marker_name),
                !request.path@.contains(0u8), prepare::component(world.context.marker_name),
            ensures -4095<=raw<=i32::MAX,
                native_commit::retry_attempt(old(self),final(self),request.call(),native_commit::fd_word(raw)),
                native_commit::opening(old(self),final(self),request.call(),native_commit::fd_word(raw)),
                marker_change(old(self),final(self),world,if raw<0 {Err((-(raw as int)) as i32)} else {Ok(raw as i32)});

        fn repeat_open_flag(&mut self,request:native_fcntl::Request)->(raw:i64)
            requires request.command==2, request.argument==1, native_directory::has_slot(old(self).slots(),request.fd),
                old(self).slots()[request.fd as u32].descriptor.close_on_exec,
            ensures -4095<=raw<=0,
                final(self).history()==old(self).history().push((Call::SetFlags(request.opcode,request.fd,1),native_commit::unit_word(raw))),
                final(self).metadata()==old(self).metadata(),
                native_commit::unchanged_slots(old(self),final(self)),
                final(self).slots()==old(self).slots(), final(self).frame()==old(self).frame(),
                final(self).allocations()==old(self).allocations(), final(self).returning_context()==old(self).returning_context();

        // Vary which pathname the traversal view describes. This ghost
        // selection issues no filesystem or descriptor operation.
        fn focus(&mut self,Ghost(scope):Ghost<traversal::CoordinateScope>)
            requires child_focus(old(self),old(self).frame().scope,scope) ||
                child_focus(old(self),scope,old(self).frame().scope),
            ensures final(self).frame()==(native_unlink::NamespaceFrame{scope,..old(self).frame()}),
                crate::native_commit::unchanged_history(old(self),final(self)),
                final(self).slots()==old(self).slots(), final(self).allocations()==old(self).allocations(),
                final(self).returning_context()==old(self).returning_context(),
                final(self).status_history()==old(self).status_history(), final(self).linked()==old(self).linked();

        // The retained procfs link resolves to its current inode at open.
        // Success gives a fresh close-on-exec description of that inode.
        fn open_slot(&mut self,target:Target,request:OpenRequest<'_>,Ghost(scope):Ghost<ProcDirectory>)->(raw:i64)
            requires old(self).frame().listing.stream is None, old(self).frame().listing.opened is None,
                retained_candidate(old(self),scope), crate::staged::names_slot(request.path@,scope.candidate),
                !request.path@.contains(0u8), request.call()==directory_open(target,request.path@),
            ensures final(self).returning_context()==old(self).returning_context(), final(self).metadata()==old(self).metadata(),
                -4095<=raw<=i32::MAX,
                final(self).history()==old(self).history().push((request.call(),native_commit::fd_word(raw))),
                native_commit::opening(old(self),final(self),request.call(),native_commit::fd_word(raw)),
                final(self).frame().listing.stream is None, final(self).frame().listing.open_path==request.path@,
                final(self).allocations()==old(self).allocations(),
                if raw<0 {
                    final(self).frame().listing.opened is None
                } else {
                    final(self).frame().listing.opened==Some((raw as u32,scope.context.directory)) &&
                        Self::inode(final(self).slots()[raw as u32].descriptor.description)==scope.context.directory &&
                        traversal::bound_directory(final(self),request.path@,raw as u32) &&
                        final(self).slots()[raw as u32].directory==old(self).slots()[scope.candidate].directory
                };

        fn buffer(&mut self,slot:u32,target:Target,kind:DirectoryBuffer,Ghost(owner):Ghost<u32>,Ghost(marker):Ghost<Seq<u8>>)
            ->(r:Result<Self::ListingStream,i32>)
            requires slot<=i32::MAX, old(self).frame().listing.opened matches Some((opened,_)) && opened==slot,
                old(self).frame().listing.stream is None, old(self).slots().contains_key(slot),
            ensures final(self).frame().scope==old(self).frame().scope,
                final(self).frame().entries==old(self).frame().entries,final(self).frame().stable==old(self).frame().stable,
                final(self).returning_context()==old(self).returning_context(), final(self).metadata()==old(self).metadata(), final(self).frame().listing.open_path==old(self).frame().listing.open_path,
                final(self).slots()==old(self).slots(), native_commit::unchanged_slots(old(self),final(self)),
                final(self).history()==old(self).history().push((Call::DirectoryBuffer(slot,kind),
                    match r {Ok(_)=>Reply::Done,Err(e)=>Reply::Error(e)})),
                match r {
                    Ok(stream)=>{
                        let world=stream.world();
                        &&& world.root==old(self).frame().listing.open_path
                        &&& world.context==(prepare::DirectoryContext{directory:old(self).frame().listing.opened.unwrap().1,owner,marker_name:marker})
                        &&& world.cursor==slot && final(self).frame().listing.opened is None && final(self).frame().listing.stream==Some((slot,stream.key(),stream.libc()))
                        &&& native_readdir::valid(stream) && stream.descriptor()==slot && stream.libc()==target
                        &&& pending(final(self),stream,directory_contents(final(self),world))
                        &&& stream.cursor()==(native_readdir::Cursor{offset:0,size:0,tell:0})
                        &&& stream.allocation()==match kind {DirectoryBuffer::Clamped(n)=>n,DirectoryBuffer::Zeroed=>2048}
                        &&& native_directory::fresh_allocations(old(self).allocations(),final(self).allocations(),slot as i32,stream.key())
                    },
                    Err(_)=>final(self).frame().listing.opened==old(self).frame().listing.opened && final(self).frame().listing.stream is None &&
                        final(self).allocations()==old(self).allocations(),
                };

        // The rollback syscall releases the raw owner without changing libc errno.
        fn rollback(&mut self,opcode:u32,fd:i32)->(raw:i64)
            requires native_directory::has_slot(old(self).slots(),fd), old(self).frame().listing.opened matches Some((slot,_)) && slot==fd as u32,
            ensures -4095<=raw<=0,
                final(self).returning_context()==old(self).returning_context(), final(self).metadata()==old(self).metadata(),
                observed_close(old(self),final(self),Call::Close(opcode,fd),raw),
                final(self).frame().listing==(ListingContext{opened:None,..old(self).frame().listing}),
                final(self).allocations()==old(self).allocations(), final(self).slots()==old(self).slots().remove(fd as u32);

        // Retire the listing annotation after the native destructor. This
        // administrative step issues no syscall and chooses no close result.
        fn finish_return(&mut self,stream:Self::ListingStream)
            requires old(self).frame().listing.stream==Some((stream.world().cursor,stream.key(),stream.libc())),
                !old(self).allocations().contains_key(stream.key()), !old(self).slots().contains_key(stream.world().cursor),
            ensures final(self).frame()==(native_unlink::NamespaceFrame{
                    listing:ListingContext{stream:None,..old(self).frame().listing},..old(self).frame()}),
                final(self).metadata()==old(self).metadata(), final(self).events()==old(self).events(),
                final(self).slots()==old(self).slots(), final(self).allocations()==old(self).allocations(),
                final(self).returning_context()==old(self).returning_context(),
                crate::native_commit::unchanged_history(old(self),final(self));
    }

    spec fn buffer_for(stat:BlockStat)->DirectoryBuffer {
        DirectoryBuffer::Clamped(native_fdopendir::clamped(stat))
    }

    const ENOTDIR:i32=include!(concat!(env!("RUST_SCRATCH"),"/ENOTDIR.rs"));

    spec fn allocated<S:Reader<World=DirectoryFacts>>(body:Seq<(Call,Reply)>,at:int,slot:u32,kind:DirectoryBuffer,r:Result<S,i32>)->bool {
        &&& body.len()==at+1 && body[at].0==Call::DirectoryBuffer(slot,kind)
        &&& match r {
            Ok(stream)=>body[at].1==Reply::Done && stream.world().cursor==slot,
            Err(e)=>body[at].1==Reply::Error(e),
        }
    }

    spec fn unit_result(r:Reply)->bool {
        r==Reply::Done || (r matches Reply::Error(e) && 1<=e<=4095)
    }

    // The first error determines the result. A failure after a successful
    // open ends with exactly one close of that slot, whatever close reports.
    spec fn dir_result<S:Reader<World=DirectoryFacts>>(
        end:Seq<(Call,Reply)>,metadata:Seq<native_directory_stat::Call>,target:Target,path:Seq<u8>,r:Result<S,i32>,
    )->bool {
        &&& end.len()>0 && end[0].0==directory_open(target,path)
        &&& match end[0].1 {
            Reply::Error(e)=>end.len()==1 && metadata.len()==0 && r==Err(e),
            Reply::Opened(fd)=>{
                let body=if r is Err {end.drop_last()} else {end};
                let slot=fd as u32;
                &&& fd>=0
                &&& r is Err ==> end.last().0==close_call(target.abi(),fd) && unit_result(end.last().1)
                &&& match target {
                    Target::Gnu(_)=>exists|observed:Result<BlockStat,i32>|
                        #[trigger] native_directory_stat::observed(target,fd,metadata,observed) &&
                        match observed {
                            Err(e)=>body.len()==1 && r==Err(e),
                            Ok(stat) if stat.stat.mode & 0o170000!=0o040000=>body.len()==1 && r==Err(ENOTDIR),
                            Ok(stat)=>allocated(body,1,slot,buffer_for(stat),r),
                        },
                    Target::Musl(abi)=>metadata.len()==0 && body.len()>1 &&
                        body[1].0==Call::SetFlags(native_fcntl::call(abi,fd,2,1).opcode,fd,1) && unit_result(body[1].1) &&
                        allocated(body,2,slot,DirectoryBuffer::Zeroed,r),
                }
            },
            _=>false,
        }
    }

    fn rollback<K:ReadDirectory>(io:&mut K,target:Target,fd:i32)->(raw:i64)
        requires native_directory::has_slot(old(io).slots(),fd), old(io).frame().listing.opened matches Some((slot,_)) && slot==fd as u32,
        ensures -4095<=raw<=0,
            final(io).returning_context()==old(io).returning_context(), final(io).metadata()==old(io).metadata(),
            observed_close(old(io),final(io),close_call(target.abi(),fd),raw),
            final(io).frame().listing==(ListingContext{opened:None,..old(io).frame().listing}),
            final(io).allocations()==old(io).allocations(), final(io).slots()==old(io).slots().remove(fd as u32),
    {
        let opcode=match target {
            Target::Gnu(Abi::Arm)|Target::Musl(Abi::Arm)=>crate::native_commit::arm::__NR_CLOSE,
            Target::Gnu(Abi::X86)|Target::Musl(Abi::X86)=>crate::native_commit::x86::__NR_CLOSE,
        };
        match target {
            Target::Gnu(_)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-gnu-rollback.rs")),
            Target::Musl(_)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-musl-rollback.rs")),
        }
    }

    spec fn opened_listing<K:ReadDirectory>(
        before:&K,after:&K,target:Target,path:Seq<u8>,scope:ProcDirectory,r:Result<K::ListingStream,i32>,
    )->bool {
        &&& after.returning_context()==before.returning_context()
        &&& after.frame().listing.opened is None && after.frame().listing.open_path==path
        &&& native_commit::retains(before,after) && before.metadata().is_prefix_of(after.metadata())
        &&& dir_result(after.history().skip(before.history().len() as int),
            after.metadata().skip(before.metadata().len() as int),target,path,r)
        &&& match r {
            Ok(stream)=>{
                let world=stream.world();
                &&& world.root==path && world.context==scope.context
                &&& pending(after,stream,directory_contents(after,world))
                &&& traversal::bound_directory(after,path,world.cursor)
                &&& after.slots().remove(world.cursor)==before.slots()
                &&& K::inode(after.slots()[world.cursor].descriptor.description)==scope.context.directory
                &&& after.slots().contains_key(scope.candidate)
                &&& after.slots()[scope.candidate].directory==after.slots()[world.cursor].directory
                &&& after.frame().listing.stream==Some((world.cursor,stream.key(),stream.libc())) && !scope.table.contains_key(world.cursor)
                &&& native_readdir::valid(stream) && stream.descriptor()==world.cursor && stream.libc()==target
                &&& stream.key()!=0 && reopened_slot(scope,after.slots(),world.cursor)
                &&& after.allocations().contains_key(stream.key()) && after.allocations()[stream.key()]==world.cursor
            },
            Err(_)=>after.frame().listing.stream is None && after.slots()==before.slots() &&
                after.allocations()==before.allocations(),
        }
    }

    fn libc_opendir<K:ReadDirectory>(io:&mut K,target:Target,path:&[u8],scope:Ghost<ProcDirectory>)->(r:Result<K::ListingStream,i32>)
        requires old(io).frame().listing.stream is None, old(io).frame().listing.opened is None, retained_candidate(old(io),scope@), crate::staged::names_slot(path@,scope@.candidate),
        ensures opened_listing(old(io),final(io),target,path@,scope@,r),
    {
        let request=directory_request(target,path);
        proof {
            descriptor_spelling_without_nul(path@,scope@.candidate);
            assert(542720u32 & 0o2000000!=0 && 591872u32 & 0o2000000!=0 &&
                671744u32 & 0o2000000!=0 && 622592u32 & 0o2000000!=0) by(compute);
        }
        let raw=io.open_slot(target,request,scope);
        let ghost start=old(io).history().len() as int;
        proof {
            old(io).slots_at_current_cut();
            io.slots_at_current_cut();
            assert(native_commit::retains(old(io),io));
            assert(io.history().skip(start) =~= seq![(request.call(),native_commit::fd_word(raw))]);
            if raw>=0 {
                let slot=raw as u32;
                assert(io.slots().remove(slot) =~= old(io).slots());
                assert(reopened_slot(scope@,io.slots(),slot)) by {
                    assert forall|fd:u32| #[trigger] scope@.table.contains_key(fd) implies
                        scope@.table[fd].description!=io.slots()[slot].descriptor.description by {
                        assert(old(io).slots().contains_key(fd));
                    }
                }
            }
        }
        let slot=match crate::native_commit::owned_fd(raw) {
            Ok(slot)=>slot as u32,Err(e)=>return Err(e),
        };
        let buffer=match target {
            Target::Gnu(_)=>{
                let ghost opened=*io;
                let observed=native_directory_stat::read(io,target,slot as i32);
                proof {
                    native_commit::retain(old(io),&opened,io);
                    native_fdopendir::physical_view(&opened);
                    native_fdopendir::physical_view(io);
                    assert(io.slots()==opened.slots() && io.frame()==opened.frame());
                    traversal::unchanged_directory(&opened,io,path@,slot);
                }
                let error=match observed {
                    Err(e)=>Some(e),
                    Ok(stat) if stat.stat.mode & 0o170000!=0o040000=>Some(ENOTDIR),
                    Ok(_)=>None,
                };
                if let Some(error)=error {
                    let ghost prior=*io;
                    let _=rollback(io,target,slot as i32);
                    proof {
                        native_commit::retain(old(io),&prior,io);
                        assert(io.history().skip(start).drop_last() =~= prior.history().skip(start));
                    }
                    return Err(error);
                }
                DirectoryBuffer::Clamped(native_fdopendir::clamp(observed.unwrap()))
            }
            Target::Musl(_)=>{
                let mark=native_fcntl::request(target,slot as i32,2,1);
                let ghost opened=*io;
                let result=io.repeat_open_flag(mark);
                proof {
                    native_commit::retain(old(io),&opened,io);
                    traversal::unchanged_directory(&opened,io,path@,slot);
                    assert(io.history().skip(start) =~=
                        seq![(request.call(),native_commit::fd_word(raw)),(Call::SetFlags(mark.opcode,mark.fd,1),native_commit::unit_word(result))]);
                }
                DirectoryBuffer::Zeroed
            }
        };
        let ghost opened=*io;
        let ghost before=io.history().skip(start);
        let result=io.buffer(slot,target,buffer,Ghost(scope@.context.owner),Ghost(scope@.context.marker_name));
        proof {
            traversal::unchanged_directory(&opened,io,path@,slot);
            native_commit::retain(old(io),&opened,io);
            let reply=match &result {Ok(_)=>Reply::Done,Err(e)=>Reply::Error(*e)};
            assert(io.history().skip(start) =~= before.push((Call::DirectoryBuffer(slot,buffer),reply)));
        }
        if let Err(_)=result {
            let ghost prior=*io;
            let _=rollback(io,target,slot as i32);
            proof {
                native_commit::retain(old(io),&prior,io);
                assert(io.history().skip(start).drop_last() =~= prior.history().skip(start));
            }
        }
        result
    }

    fn read_dir<K:ReadDirectory>(io:&mut K,target:Target,path:&[u8],scope:Ghost<ProcDirectory>)->(r:Result<K::ListingStream,i32>)
        requires old(io).frame().listing.stream is None, old(io).frame().listing.opened is None, retained_candidate(old(io),scope@), crate::staged::names_slot(path@,scope@.candidate),
        ensures opened_listing(old(io),final(io),target,path@,scope@,r),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/std_read_dir.rs"))
    }

    spec fn returned_release(target:Target,handle:usize,slot:i32,events:Seq<release::Event>)->bool {
        events.len()==2 && match events[if target is Gnu {1} else {0}] {
            release::Event::Close(_,raw)=>-4095<=raw<=0 && events==release::release_order(target,handle,slot,raw) &&
                (release::status(target,raw) is Ok || release::status(target,raw)==Err(crate::native_dirstream::EINTR)),
            _=>false,
        }
    }

    type ListingKey<K>=(u32,usize,Target,K);

    struct CursorKey { raw:Key, parent:Ghost<FileIdentity> }
    struct DirectoryEntries<K:ReadDirectory> {
        actor:Option<K>, entries:K::ListingStream, directory:Vec<u8>, slot:Ghost<u32>,
        origin:Ghost<K>, ended:bool,
        selected:Ghost<Option<CursorKey>>, failed:Ghost<Option<Error>>,
        removals:Ghost<Seq<prepare::Removal<Error>>>,
    }

    fn finish_entries<K:ReadDirectory>(list:DirectoryEntries<K>)->(io:K)
        requires list.connected(),
        ensures io.frame()==(native_unlink::NamespaceFrame{
                    listing:ListingContext{stream:None,..list.actor.unwrap().frame().listing},..list.actor.unwrap().frame()}),
            crate::native_commit::retains(&list.actor.unwrap(),&io),
            io.slots()==list.actor.unwrap().slots().remove(list.cursor().0),
            io.allocations()==list.actor.unwrap().allocations().remove(list.cursor().1), io.returning_context(),
            io.slots()==list.cursor().3.slots(), native_commit::retains(&list.cursor().3,&io),
            returned_release(list.cursor().2,list.cursor().1,list.cursor().0 as i32,
                io.events().skip(list.actor.unwrap().events().len() as int)),
    {
        let ghost cursor=list.cursor();
        let ghost initial=list.actor.unwrap();
        let dir=list.entries.handle();
        let (_,_,_,target)=list.entries.position();
        let mut io=list.actor.unwrap();
        let report=release::drop_directory(&mut io,target,dir);
        io.finish_return(list.entries);
        proof {
            native_commit::retain(&list.cursor().3,&initial,&io);
            let raw=report.raw;
            assert(-4095<=raw<=0 && (release::status(target,raw) is Ok || release::status(target,raw)==Err(crate::native_dirstream::EINTR)));
            assert(io.events().skip(initial.events().len() as int) =~= release::release_order(target,dir,cursor.0 as i32,raw));
        }
        io
    }

    spec fn proc_scope(dir:Owner,table:DescriptorTable,identity:FileIdentity,owner:u32,marker:Seq<u8>)->ProcDirectory {
        ProcDirectory{candidate:dir.slot(),description:dir.description(),table,
            context:prepare::DirectoryContext{directory:identity,owner,marker_name:marker}}
    }

    fn open_listing<K:ReadDirectory>(io:&mut K,target:Target,dir:&Owner,owner:u32,marker:&[u8],Ghost(table):Ghost<DescriptorTable>,Ghost(identity):Ghost<FileIdentity>)
        ->(r:Result<(K::ListingStream,Vec<u8>),i32>)
        requires prepare::component(marker@), old(io).frame().listing.stream is None, old(io).frame().listing.opened is None,
            descriptor_view(old(io))==table, identity==K::inode(dir.description()), live(table,*dir),
        ensures crate::staged::names_slot(final(io).frame().listing.open_path,dir.slot()),
            r matches Ok((_,spelling)) ==> spelling@==final(io).frame().listing.open_path,
            opened_listing(old(io),final(io),target,final(io).frame().listing.open_path,
                proc_scope(*dir,table,identity,owner,marker@),match r {Ok((cursor,_))=>Ok(cursor),Err(e)=>Err(e)}),
    {
        let scope=Ghost(proc_scope(*dir,table,identity,owner,marker@));
        include!(concat!(env!("RUST_SCRATCH"),"/entries.rs"))
    }

    fn entries<K:ReadDirectory>(mut io:K,target:Target,dir:&Owner,owner:u32,marker:&[u8],Ghost(table):Ghost<DescriptorTable>,Ghost(identity):Ghost<FileIdentity>)
        ->(r:(Option<K>,Result<DirectoryEntries<K>,i32>))
        requires prepare::component(marker@), io.frame().listing.stream is None, io.frame().listing.opened is None,
            io.returning_context(), descriptor_view(&io)==table, identity==K::inode(dir.description()), live(table,*dir),
        ensures match r.1 {
            Ok(list)=>r.0 is None && list.connected() && list.failed() is None &&
                list@.context==(prepare::DirectoryContext{directory:identity,owner,marker_name:marker@}) &&
                list@.selected is None && list@.removals.len()==0 &&
                list.cursor().2==target && list.cursor().3==io &&
                opened_listing(&io,&list.actor.unwrap(),target,list.directory@,
                    proc_scope(*dir,table,identity,owner,marker@),Ok(list.entries)),
            Err(e)=>r.0 matches Some(ready) && crate::staged::names_slot(ready.frame().listing.open_path,dir.slot()) &&
                opened_listing(&io,&ready,target,ready.frame().listing.open_path,
                    proc_scope(*dir,table,identity,owner,marker@),Err(e)),
        },
    {
        let ghost origin=io;
        match open_listing(&mut io,target,dir,owner,marker,Ghost(table),Ghost(identity)) {
            Err(error)=>(Some(io),Err(error)),
            Ok((entries,directory))=>(None,Ok(DirectoryEntries {
                actor:Some(io), entries, directory, slot:Ghost(dir.slot()), origin:Ghost(origin), ended:false,
                selected:Ghost(None),failed:Ghost(None),removals:Ghost(Seq::empty()),
            })),
        }
    }
    fn transpose(sample:Option<Result<Key,i32>>)->(r:Result<Option<Key>,i32>)
        ensures r==match sample {Some(Ok(k))=>Ok(Some(k)),Some(Err(e))=>Err(e),None=>Ok(None)},
    {
        include!(concat!(env!("RUST_SCRATCH"),"/transpose.rs"))
    }
    impl<K:ReadDirectory> DirectoryEntries<K> {
        fn read_next(&mut self)->(r:prepare::NextEntry<Key,i32>)
            requires native_readdir::valid(old(self).entries), old(self).entries.world().root==old(self).directory@,
                old(self).actor is Some,
                listing_status_scope(&old(self).actor.unwrap(),old(self).entries.world(),old(self).entries.key(),old(self).entries.libc()),
                pending(&old(self).actor.unwrap(),old(self).entries,directory_contents(&old(self).actor.unwrap(),old(self).entries.world())),
                old(self).ended ==> children(unread(old(self).entries)).len()==0,
            ensures native_readdir::valid(final(self).entries), final(self).entries.key()==old(self).entries.key(), final(self).entries.libc()==old(self).entries.libc(), final(self).directory==old(self).directory, final(self).slot==old(self).slot,
                final(self).selected==old(self).selected, final(self).failed==old(self).failed,
                final(self).removals==old(self).removals, final(self).actor==old(self).actor, final(self).origin==old(self).origin,
                final(self).entries.world()==old(self).entries.world(),
                match r {
                    Ok(None)=>directory_contents(&old(self).actor.unwrap(),old(self).entries.world()).dom().is_empty() && final(self).ended &&
                        children(unread(final(self).entries)).len()==0 &&
                        pending(&final(self).actor.unwrap(),final(self).entries,directory_contents(&old(self).actor.unwrap(),old(self).entries.world())),
                    Err(e)=>final(self).ended && final(self).entries.error()==e && e!=0,
                    Ok(Some((key,name)))=>name@==key.name@ && !final(self).ended &&
                        unread(final(self).entries).len()<unread(old(self).entries).len() &&
                        pending(&final(self).actor.unwrap(),final(self).entries,if name@==old(self).entries.world().context.marker_name {
                            directory_contents(&old(self).actor.unwrap(),old(self).entries.world())
                        } else {directory_contents(&old(self).actor.unwrap(),old(self).entries.world()).remove(name@)}) &&
                        visitable(&old(self).actor.unwrap(),old(self).entries.world(),key),
                },
        {
            let result=include!(concat!(env!("RUST_SCRATCH"),"/next.rs"));
            proof {
                reveal(covers);
                if result is Ok && result.unwrap() is Some {
                    let key=result.unwrap().unwrap().0;
                    let before=children(unread(old(self).entries));
                    assert(before.drop_first() =~= children(unread(self.entries)));
                    assert(before[0]==(key.name@,key.dtype as u8));
                }
            }
            result
        }
    }
    const DT_FIFO:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_FIFO.rs"));
    const S_IFIFO:u32=include!(concat!(env!("RUST_SCRATCH"),"/S_IFIFO.rs"));
    const DT_CHR:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_CHR.rs"));
    const S_IFCHR:u32=include!(concat!(env!("RUST_SCRATCH"),"/S_IFCHR.rs"));
    const DT_DIR:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_DIR.rs"));
    const S_IFDIR:u32=include!(concat!(env!("RUST_SCRATCH"),"/S_IFDIR.rs"));
    const DT_BLK:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_BLK.rs"));
    const S_IFBLK:u32=include!(concat!(env!("RUST_SCRATCH"),"/S_IFBLK.rs"));
    const DT_REG:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_REG.rs"));
    const S_IFREG:u32=include!(concat!(env!("RUST_SCRATCH"),"/S_IFREG.rs"));
    const DT_LNK:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_LNK.rs"));
    const S_IFLNK:u32=include!(concat!(env!("RUST_SCRATCH"),"/S_IFLNK.rs"));
    const DT_SOCK:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_SOCK.rs"));
    const S_IFSOCK:u32=include!(concat!(env!("RUST_SCRATCH"),"/S_IFSOCK.rs"));
    spec fn known(kind:u32)->bool {kind==DT_FIFO || kind==DT_CHR || kind==DT_DIR || kind==DT_BLK || kind==DT_REG || kind==DT_LNK || kind==DT_SOCK}
    fn entry_status<K:ReadDirectory>(io:&mut K,stream:&K::ListingStream,target:Target,entry:&Key)
        ->(r:Result<Stat,i32>)
        requires listing_status_scope(old(io),stream.world(),stream.key(),target), !entry.root@.contains(0u8),
            entry.root@==stream.world().root, prepare::component(entry.name@),
        ensures native_path_status::unchanged(old(io),final(io)),
            native_path_status::entry_observed(target,old(io).linked(),stream.world().cursor as i32,entry.root@,entry.name@,
                status_receipts(final(io)).skip(status_receipts(old(io)).len() as int),r),
            r matches Ok(stat) ==> entry.name@!=stream.world().context.marker_name &&
                directory_contents(old(io),stream.world()).contains_key(entry.name@) ==>
                (stat.mode & 0o170000==0o040000)==directory_contents(old(io),stream.world())[entry.name@].directory,
    {
        let ghost before=*io;
        let handle=stream.handle();
        let r=native_path_status::entry(io,target,handle,&entry.root,&entry.name);
        proof {io.entry_observed(&before,stream.world(),handle,target,entry.name@,r);}
        r
    }

    fn file_type<K:ReadDirectory>(io:&mut K,stream:&K::ListingStream,target:Target,entry:&Key)->(r:Result<u32,i32>)
        requires listing_status_scope(old(io),stream.world(),stream.key(),target), !entry.root@.contains(0u8),
            entry.root@==stream.world().root, prepare::component(entry.name@),
        ensures native_path_status::unchanged(old(io),final(io)),
            if known(entry.dtype) {*final(io)==*old(io) && r is Ok &&
                (r->Ok_0 & 0o170000 == 0o040000) == (entry.dtype==DT_DIR)}
            else {
                exists|reply:Result<Stat,i32>| #[trigger] native_path_status::entry_observed(target,old(io).linked(),
                    stream.world().cursor as i32,entry.root@,entry.name@,status_receipts(final(io)).skip(status_receipts(old(io)).len() as int),reply)
                    && r==match reply {Ok(s)=>Ok(s.mode),Err(e)=>Err(e)}
            },
            r matches Ok(m) ==> directory_contents(old(io),stream.world()).contains_key(entry.name@) &&
                entry.name@!=stream.world().context.marker_name &&
                (known(entry.dtype) ==> (entry.dtype==DT_DIR)==directory_contents(old(io),stream.world())[entry.name@].directory)
                ==> (m & 0o170000==0o040000)==directory_contents(old(io),stream.world())[entry.name@].directory,
    {
        proof {
            assert(S_IFDIR & 0o170000u32 == 0o040000u32) by(compute);
            assert((S_IFREG & 0o170000u32 != 0o040000u32) && (S_IFLNK & 0o170000u32 != 0o040000u32)
                && (S_IFIFO & 0o170000u32 != 0o040000u32) && (S_IFSOCK & 0o170000u32 != 0o040000u32)
                && (S_IFBLK & 0o170000u32 != 0o040000u32) && (S_IFCHR & 0o170000u32 != 0o040000u32)) by(compute);
        }
        include!(concat!(env!("RUST_SCRATCH"),"/file_type.rs"))
    }
    fn is_directory<K:ReadDirectory>(io:&mut K,stream:&K::ListingStream,target:Target,entry:&Key)->(r:Result<bool,i32>)
        requires listing_status_scope(old(io),stream.world(),stream.key(),target), !entry.root@.contains(0u8),
            entry.root@==stream.world().root, prepare::component(entry.name@),
        ensures native_path_status::unchanged(old(io),final(io)),
            r matches Err(e) ==> native_path_status::entry_observed(target,old(io).linked(),stream.world().cursor as i32,
                entry.root@,entry.name@,status_receipts(final(io)).skip(status_receipts(old(io)).len() as int),Err(e)),
            known(entry.dtype) ==> r==Ok(entry.dtype==DT_DIR) && *final(io)==*old(io),
            r matches Ok(directory) ==> directory_contents(old(io),stream.world()).contains_key(entry.name@) &&
                entry.name@!=stream.world().context.marker_name &&
                (known(entry.dtype) ==> (entry.dtype==DT_DIR)==directory_contents(old(io),stream.world())[entry.name@].directory)
                ==> directory==directory_contents(old(io),stream.world())[entry.name@].directory,
    {
        include!(concat!(env!("RUST_SCRATCH"),"/is_directory.rs"))
    }
    proof fn descriptor_spelling_without_nul(root:Seq<u8>,slot:u32)
        requires crate::staged::names_slot(root,slot),
        ensures !root.contains(0u8),
    {
        let prefix=crate::staged::PROC_SELF_FD@;
        let suffix=root.skip(prefix.len() as int);
        if root.contains(0u8) {
            let i=choose|i:int| 0<=i<root.len() && root[i]==0u8;
            if i<prefix.len() {
                assert(root[i]==prefix[i]);
                assert(prefix =~= seq![b'/',b'p',b'r',b'o',b'c',b'/',b's',b'e',b'l',b'f',b'/',b'f',b'd',b'/']);
                assert(prefix[i]!=0u8);
            } else {
                let j=i-prefix.len() as int;
                assert(root[i]==suffix[j]);
                assert(b'0'<=suffix[j]);
            }
        }
    }

    fn entry_path(entry:&Key)->(path:Vec<u8>)
        requires prepare::component(entry.name@), !entry.root@.contains(0u8),
        ensures path@==prefix(entry.root@)+entry.name@, !path@.contains(0u8),
    {
        let path=include!(concat!(env!("RUST_SCRATCH"),"/entry_path.rs"));
        proof {
            let base=prefix(entry.root@);
            if path@.contains(0u8) {
                let i=choose|i:int| 0<=i<path@.len() && path@[i]==0u8;
                if i>=base.len() {
                    assert(entry.name@.contains(0u8));
                } else if i>=entry.root@.len() {
                    assert(base[i]==b'/');
                } else {
                    assert(entry.root@.contains(0u8));
                }
            }
        }
        path
    }

    // The recursive walker reports full namespace coordinates. Preparation
    // observes each live child and the paths relative to that child.
    pub(in crate::scratch_lease) open spec fn relative_tree(
        tree:crate::cleanup::Tree,root:traversal::Path,
    )->crate::cleanup::Tree {
        tree.filter(|path:traversal::Path| traversal::under(root,path) && path.len()>root.len())
            .map(|path:traversal::Path| path.skip(root.len() as int))
    }

    pub(in crate::scratch_lease) open spec fn children_at(
        namespace:traversal::Namespace,parent:traversal::Path,marker:Seq<u8>,
    )->traversal::Namespace {
        namespace.filter(|path:traversal::Path| path.len()==parent.len()+1 &&
            path.take(parent.len() as int)==parent && path.last()!=marker)
    }

    pub(in crate::scratch_lease) open spec fn child_names(
        children:traversal::Namespace,
    )->Set<Seq<u8>> {
        children.map(|path:traversal::Path| path.last())
    }

    pub(in crate::scratch_lease) open spec fn contents_at(
        namespace:traversal::Namespace,directories:Set<traversal::Path>,parent:traversal::Path,marker:Seq<u8>,
    )->prepare::Contents {
        Map::new(child_names(children_at(namespace,parent,marker)), |name:Seq<u8>| {
            let child=parent.push(name);
            let directory=directories.contains(child);
            let descendants=match traversal::subtree(namespace,child) {
                Some(tree) if directory=>relative_tree(tree,child),
                _=>Set::empty(),
            };
            prepare::Node {directory,descendants}
        })
    }

    spec fn directory_contents<K:traversal::Branch>(io:&K,world:DirectoryFacts)->prepare::Contents {
        let frame=io.frame();
        contents_at(traversal::namespace_at(frame.scope,frame.entries),
            traversal::directories_at(frame.scope,frame.entries),frame.scope.target,world.context.marker_name)
    }

    pub(in crate::scratch_lease) proof fn relative_pruning<E>(
        root:traversal::Path,before:crate::cleanup::Tree,after:Option<crate::cleanup::Tree>,reply:Result<(),E>,
    )
        requires crate::cleanup::pruned(before,after,reply),
        ensures crate::cleanup::pruned(relative_tree(before,root),
            match after {Some(tree)=>Some(relative_tree(tree,root)),None=>None},reply),
    {
        if let Some(next)=after {
            let filtered=|path:traversal::Path| traversal::under(root,path) && path.len()>root.len();
            assert forall|suffix:traversal::Path| relative_tree(next,root).contains(suffix) implies
                relative_tree(before,root).contains(suffix) by {
                let witness=choose|path:traversal::Path| #[trigger] next.filter(filtered).contains(path) &&
                    path.skip(root.len() as int)==suffix;
                assert(before.filter(filtered).contains(witness));
            }
        }
    }

    proof fn projected_child(
        namespace:traversal::Namespace,directories:Set<traversal::Path>,parent:traversal::Path,marker:Seq<u8>,name:Seq<u8>,
    )
        ensures contents_at(namespace,directories,parent,marker).contains_key(name)==
            (name!=marker && namespace.contains(parent.push(name))),
    {
        let children=children_at(namespace,parent,marker);
        let names=child_names(children);
        assert(contents_at(namespace,directories,parent,marker).dom()==names);
        if names.contains(name) {
            let child=choose|path:traversal::Path| #[trigger] children.contains(path) && path.last()==name;
            assert(namespace.contains(child) && child.last()!=marker);
            assert(child =~= parent.push(name));
        }
        let child=parent.push(name);
        if name!=marker && namespace.contains(child) {
            assert(child.take(parent.len() as int) =~= parent);
            assert(child.last()==name && child.len()==parent.len()+1);
            assert(children.contains(child));
            assert(names.contains(child.last()));
        }
    }

    proof fn outside_selected(parent:traversal::Path,selected:Seq<u8>,sibling:Seq<u8>,path:traversal::Path)
        requires sibling!=selected, traversal::under(parent.push(sibling),path),
        ensures !traversal::under(parent.push(selected),path),
    {
        let lhs=parent.push(sibling);
        let rhs=parent.push(selected);
        traversal::prefix(lhs,path);
        traversal::prefix(rhs,path);
        assert(lhs.len()==parent.len()+1 && rhs.len()==parent.len()+1);
        if traversal::under(rhs,path) {
            assert(lhs==rhs);
            assert(lhs.last()==sibling && rhs.last()==selected);
        }
    }

    pub(in crate::scratch_lease) proof fn projected_removal<E>(
        before:traversal::Namespace,after:traversal::Namespace,directories:Set<traversal::Path>,
        parent:traversal::Path,event:prepare::Removal<E>,marker:Seq<u8>,
    )
        requires {
            let child=parent.push(event.name);
            &&& event.name!=marker && event.recursive==directories.contains(child) && before.contains(child)
            &&& traversal::subtree(before,child) is Some
            &&& crate::cleanup::pruned(traversal::subtree(before,child).unwrap(),traversal::subtree(after,child),event.result)
            &&& forall|p:traversal::Path| !traversal::under(child,p) ==>
                before.contains(p)==#[trigger] after.contains(p)
        },
        ensures {
            let initial=contents_at(before,directories,parent,marker);
            let final_contents=contents_at(after,directories,parent,marker);
            &&& initial.contains_key(event.name)
            &&& initial.remove(event.name)==final_contents.remove(event.name)
            &&& prepare::confined(event,initial[event.name],final_contents)
        },
    {
        let initial=contents_at(before,directories,parent,marker);
        let final_contents=contents_at(after,directories,parent,marker);
        let child=parent.push(event.name);
        projected_child(before,directories,parent,marker,event.name);
        projected_child(after,directories,parent,marker,event.name);
        traversal::subtree_members(before,child);
        traversal::subtree_members(after,child);
        relative_pruning(child,traversal::subtree(before,child).unwrap(),traversal::subtree(after,child),event.result);
        assert(initial.remove(event.name) =~= final_contents.remove(event.name)) by {
            assert forall|name:Seq<u8>| initial.remove(event.name).contains_key(name) ==
                #[trigger] final_contents.remove(event.name).contains_key(name) by {
                if name!=event.name {
                    let sibling=parent.push(name);
                    assert(sibling.take(sibling.len() as int) =~= sibling);
                    traversal::prefix(sibling,sibling);
                    outside_selected(parent,event.name,name,sibling);
                    assert(before.contains(sibling)==after.contains(sibling));
                    projected_child(before,directories,parent,marker,name);
                    projected_child(after,directories,parent,marker,name);
                }
            }
            assert forall|name:Seq<u8>| initial.remove(event.name).contains_key(name) implies
                initial.remove(event.name)[name]==#[trigger] final_contents.remove(event.name)[name] by {
                let sibling=parent.push(name);
                assert(name!=event.name);
                assert(sibling.take(sibling.len() as int) =~= sibling);
                traversal::prefix(sibling,sibling);
                outside_selected(parent,event.name,name,sibling);
                assert(before.contains(sibling)==after.contains(sibling));
                projected_child(before,directories,parent,marker,name);
                projected_child(after,directories,parent,marker,name);
                assert(final_contents.contains_key(name));
                traversal::subtree_members(before,sibling);
                traversal::subtree_members(after,sibling);
                let old_tree=traversal::subtree(before,sibling).unwrap();
                let new_tree=traversal::subtree(after,sibling).unwrap();
                assert(initial.remove(event.name)[name]==initial[name]);
                assert(final_contents.remove(event.name)[name]==final_contents[name]);
                assert(old_tree =~= new_tree) by {
                    assert forall|p:traversal::Path| old_tree.contains(p)==#[trigger] new_tree.contains(p) by {
                        if traversal::under(sibling,p) {
                            outside_selected(parent,event.name,name,p);
                            assert(before.contains(p)==after.contains(p));
                        }
                        let inside=traversal::under(sibling,p) && p.len()>sibling.len();
                        assert(old_tree.contains(p)==(before.contains(p)&&inside));
                        assert(new_tree.contains(p)==(after.contains(p)&&inside));
                    }
                }
                assert(traversal::subtree(after,sibling)==Some(old_tree));
                let directory=directories.contains(sibling);
                let descendants=if directory {relative_tree(old_tree,sibling)} else {Set::empty()};
                assert(initial[name]==(prepare::Node{directory,descendants}));
                assert(final_contents[name]==(prepare::Node{directory,descendants}));
            }
        }
    }

    proof fn same_types(namespace:traversal::Namespace,old_types:Set<traversal::Path>,new_types:Set<traversal::Path>,
            parent:traversal::Path,marker:Seq<u8>)
        requires forall|p:traversal::Path| #[trigger] namespace.contains(p) ==> old_types.contains(p)==new_types.contains(p),
        ensures contents_at(namespace,old_types,parent,marker)==contents_at(namespace,new_types,parent,marker),
    {
        let before=contents_at(namespace,old_types,parent,marker);
        let after=contents_at(namespace,new_types,parent,marker);
        assert(before =~= after) by {
            assert forall|name:Seq<u8>| #[trigger] before.contains_key(name) implies before[name]==after[name] by {
                projected_child(namespace,old_types,parent,marker,name);
                assert(namespace.contains(parent.push(name)));
            }
        }
    }

    spec fn committed<K:ReadDirectory>(before:&K,after:&K,world:DirectoryFacts)->bool {
        &&& traversal::bound_directory(after,world.root,world.cursor)
        &&& native_commit::retains(before,after)
        &&& after.frame().scope==before.frame().scope && after.frame().listing==before.frame().listing
        &&& after.frame().stable==before.frame().stable && after.returning_context()==before.returning_context()
        &&& after.slots()==before.slots() && after.allocations()==before.allocations()
    }

    fn remove_at<K:ReadDirectory>(mut io:K,target:Target,path:&[u8],recursive:bool,
            Ghost(world):Ghost<DirectoryFacts>,Ghost(name):Ghost<Seq<u8>>,
            Ghost(listing):Ghost<prepare::Listing<Error>>)->(r:(K,Result<(),Error>))
        requires traversal::bound_directory(&io,world.root,world.cursor),
            io.frame().listing.open_path==world.root, io.frame().listing.stream matches Some((slot,_,_)) && slot==world.cursor,
            path@==prefix(world.root)+name, !path@.contains(0u8), prepare::component(name),
            listing.contents==directory_contents(&io,world),
            prepare::allowed(listing,world.context.directory,name,recursive),
        ensures committed(&io,&r.0,world),
            prepare::removed(listing,prepare::Listing{
                contents:directory_contents(&r.0,world),selected:None,
                removals:listing.removals.push(prepare::Removal{parent:world.context.directory,name,recursive,result:r.1}),
                ..listing
            },world.context.directory,name,recursive,r.1),
    {
        let ghost before=io;
        let ghost base=io.frame().scope;
        let ghost initial=io.frame().entries;
        let ghost child=base.target.push(name);
        let ghost focus=traversal::focused(base,path@,(traversal::root_object(&io),name));
        let ghost namespace=traversal::namespace_at(base,initial);
        let ghost types=traversal::directories_at(base,initial);
        proof {
            projected_child(namespace,types,base.target,world.context.marker_name,name);
            traversal::child_coordinates(&io,world.cursor,name);
        }
        io.focus(Ghost(focus));
        proof { traversal::focus_child(&before,&io,path@,world.cursor,name); }
        let ghost selected=io;

        let (mut io,reply)=if recursive {
            let info=native_named_entry::probe(&mut io,target,path);
            proof { traversal::same_named_scope(&selected,&io,path@); }
            let ghost ready=io;
            let pair=traversal::run_named(io,target,path,info);
            proof { native_commit::retain(&selected,&ready,&pair.0); }
            pair
        } else {
            let reply=match native_unlink::remove_file(&mut io,target,path) {
                Ok(())=>Ok(()),
                Err(native_unlink::PathError::Native(errno))=>Err(errno),
                Err(native_unlink::PathError::InvalidInput)=>{assert(false);Err(0)},
            };
            proof { traversal::named_unlink(&selected,&io,target,path@,reply); }
            (io,reply)
        };
        proof {
            traversal::named_projection(&selected,&io,reply);
            native_commit::retain(&before,&selected,&io);
        }
        let ghost removed=io;
        io.focus(Ghost(base));
        proof { native_commit::retain(&before,&removed,&io); }
        let answer=match reply {Ok(())=>Ok(()),Err(e)=>Err(Error::Os(e))};
        assert(answer matches Err(Error::Os(e)) ==> reply==Err(e));
        proof {
            let final_entries=io.frame().entries;
            let final_namespace=traversal::namespace_at(base,final_entries);
            traversal::same_coordinates(base,focus,initial);
            traversal::same_coordinates(base,focus,final_entries);
            traversal::keep_parent(&before,&io,world.root,world.cursor,child);
            traversal::stable_types(&before,final_entries);
            same_types(final_namespace,types,traversal::directories_at(base,final_entries),base.target,world.context.marker_name);
            let event=prepare::Removal{parent:world.context.directory,name,recursive,result:answer};
            assert(crate::cleanup::pruned(
                traversal::subtree(namespace,child).unwrap(),traversal::subtree(final_namespace,child),answer));
            projected_removal(namespace,final_namespace,types,base.target,event,world.context.marker_name);
            let now=directory_contents(&io,world);
            let original=listing.contents;
            let restored=now.insert(name,original[name]);
            assert(original =~= restored) by {
                assert forall|k:Seq<u8>| original.contains_key(k)==#[trigger] restored.contains_key(k) by {
                    if k!=name { assert(original.remove(name).contains_key(k)==now.remove(name).contains_key(k)); }
                }
                assert forall|k:Seq<u8>| original.contains_key(k) implies original[k]==#[trigger] restored[k] by {
                    if k!=name { assert(original.remove(name)[k]==now.remove(name)[k]); }
                }
            }
        }
        (io,answer)
    }

    fn remove<K:ReadDirectory>(io:K,target:Target,entry:Key,recursive:bool,
            world:Ghost<DirectoryFacts>,listing:Ghost<prepare::Listing<Error>>)->(r:(K,Result<(),Error>))
        requires traversal::bound_directory(&io,world@.root,world@.cursor),
            io.frame().listing.open_path==world@.root, io.frame().listing.stream matches Some((slot,_,_)) && slot==world@.cursor,
            entry.root@==world@.root, !entry.root@.contains(0u8), prepare::component(entry.name@),
            listing@.contents==directory_contents(&io,world@),
            prepare::allowed(listing@,world@.context.directory,entry.name@,recursive),
        ensures committed(&io,&r.0,world@),
            prepare::removed(listing@,prepare::Listing{
                contents:directory_contents(&r.0,world@),selected:None,
                removals:listing@.removals.push(prepare::Removal{
                    parent:world@.context.directory,name:entry.name@,recursive,result:r.1}),
                ..listing@
            },world@.context.directory,entry.name@,recursive,r.1),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/remove.rs"))
    }

    // The new marker is the only link which this open may add. Its
    // descriptor is held exclusively until the metadata read and drop.
    spec fn marker_change<K:traversal::Branch>(before:&K,after:&K,world:DirectoryFacts,result:Result<i32,i32>)->bool {
        let old_frame=before.frame();
        let new_frame=after.frame();
        let marker=world.context.marker_name;
        let entry=(traversal::root_object(before),marker);
        &&& traversal::bound_directory(after,world.root,world.cursor)
        &&& native_commit::retains(before,after)
        &&& after.returning_context()==before.returning_context() && after.allocations()==before.allocations()
        &&& match result {
            Err(e)=>after.slots()==before.slots() && new_frame==old_frame,
            Ok(fd)=>{
                let slot=after.slots()[fd as u32];
                &&& fd>=0 && !before.slots().contains_key(fd as u32)
                &&& after.slots()==before.slots().insert(fd as u32,slot)
                &&& slot.descriptor.close_on_exec && slot.directory is None
                &&& slot.stable_marker is Some
                &&& new_frame.listing==(ListingContext{marker:(marker,slot.stable_marker),..old_frame.listing})
                &&& !old_frame.entries.contains_key(entry)
                &&& new_frame.entries==old_frame.entries.insert(entry,new_frame.entries[entry])
                &&& new_frame.unlinks==old_frame.unlinks
                &&& directory_contents(after,world)==directory_contents(before,world)
            },
        }
    }

    fn marker_once<K:ReadDirectory>(io:&mut K,target:Target,path:&[u8],write:bool,mode:u32,exclusive:bool,
        Ghost(world):Ghost<DirectoryFacts>,Ghost(key):Ghost<usize>)->(r:Result<i32,i32>)
        requires listing_status_scope(old(io),world,key,target), old(io).frame().listing.marker.1 is None,
            path@==prefix(world.root)+world.context.marker_name, prepare::component(world.context.marker_name),
            !path@.contains(0u8), write,mode==0o600,exclusive,
        ensures marker_change(old(io),final(io),world,r),
            opens::device_attempts(target,final(io).history(),native_commit::fd_reply(r)) ==
                old(io).history().push((opens::marker_call(target,path@),native_commit::fd_reply(r))),
            opens::repeated_cloexec_recorded(target,final(io).history(),native_commit::fd_reply(r)),
            r==Err(4) ==> final(io).interruptions_left(opens::marker_call(target,path@)) <
                old(io).interruptions_left(opens::marker_call(target,path@)),
    {
        let request=opens::marker_request(target,path,write,mode,exclusive);
        let flags=request.flags;
        let raw=io.marker_open_word(target,request,Ghost(world),Ghost(key));
        if opens::repeat_open_cloexec(target,raw,flags) {
            let ghost opened=*io;
            let flag=native_fcntl::request(target,raw as i32,2,1);
            let _=io.repeat_open_flag(flag);
            proof {
                assert(io.history().take(opened.history().len() as int) =~= opened.history());
                native_commit::retain(old(io),&opened,io);
                traversal::unchanged_directory(&opened,io,world.root,world.cursor);
            }
        }
        opens::open_result(target,raw)
    }

    spec fn marker_attempts<K:ReadDirectory>(before:&K,after:&K,target:Target,path:Seq<u8>,r:Result<i32,i32>)->bool {
        let reply=native_commit::fd_reply(r);
        &&& native_commit::finished(opens::marker_call(target,path),before.history(),
            opens::device_attempts(target,after.history(),reply),reply)
        &&& opens::repeated_cloexec_recorded(target,after.history(),reply)
    }

    fn open_marker<K:ReadDirectory>(io:&mut K,target:Target,path:&[u8],write:bool,mode:u32,exclusive:bool,
        Ghost(world):Ghost<DirectoryFacts>,Ghost(key):Ghost<usize>)->(r:Result<i32,i32>)
        requires listing_status_scope(old(io),world,key,target), old(io).frame().listing.marker.1 is None,
            path@==prefix(world.root)+world.context.marker_name, prepare::component(world.context.marker_name),
            !path@.contains(0u8), write,mode==0o600,exclusive,
        ensures marker_change(old(io),final(io),world,r), marker_attempts(old(io),final(io),target,path@,r),
    {
        let ghost call=opens::marker_call(target,path@);
        loop
            invariant native_commit::interrupted(call,old(io).history(),io.history()),
                call==opens::marker_call(target,path@), native_commit::retains(old(io),io),
                listing_status_scope(io,world,key,target), io.frame().listing.marker.1 is None,
                path@==prefix(world.root)+world.context.marker_name, prepare::component(world.context.marker_name),
                !path@.contains(0u8), write,mode==0o600,exclusive,
                io.frame()==old(io).frame(), io.slots()==old(io).slots(), io.allocations()==old(io).allocations(),
                io.returning_context()==old(io).returning_context(),
            decreases io.interruptions_left(call),
        {
            let ghost prior=*io;
            let answer=marker_once(io,target,path,write,mode,exclusive,Ghost(world),Ghost(key));
            proof {
                native_commit::retain(old(io),&prior,io);
                native_commit::extend(call,old(io).history(),prior.history(),native_commit::fd_reply(answer));
            }
            include!(concat!(env!("NATIVE_PIPES"),"/open-decision.rs"))
        }
    }

    spec fn marker_completion<K:ReadDirectory>(before:&K,after:&K,world:DirectoryFacts,target:Target,
        answer:Result<prepare::MarkerFile,i32>)->bool {
        let path=prefix(world.root)+world.context.marker_name;
        if after.frame().listing.marker.1 is None {
            answer matches Err(e) && marker_attempts(before,after,target,path,Err(e)) && marker_change(before,after,world,Err(e))
        } else {
            exists|opened:K,sampled:K,fd:i32,raw:i64,receipt:native_fd_status::Receipt,info:Result<Stat,i32>| {
                &&& #[trigger] marker_attempts(before,&opened,target,path,Ok(fd))
                &&& marker_change(before,&opened,world,Ok(fd))
                &&& native_path_status::preserved(&opened,&sampled)
                &&& native_fd_status::recorded(&opened,&sampled,receipt)
                &&& #[trigger] native_fd_status::observed(target,opened.linked(),fd,receipt,info)
                &&& #[trigger] observed_close(&sampled,after,close_call(target.abi(),fd),raw)
                &&& after.frame()==opened.frame()
                &&& answer==match info {Ok(s)=>Ok(marker_stat(s)),Err(e)=>Err(e)}
            }
        }
    }

    proof fn retired_marker<K:ReadDirectory>(before:&K,opened:&K,sampled:&K,after:&K,
        world:DirectoryFacts,target:Target,fd:i32,raw:i64,receipt:native_fd_status::Receipt,info:Result<Stat,i32>)
        requires marker_attempts(before,opened,target,prefix(world.root)+world.context.marker_name,Ok(fd)),
            native_fd_status::observed(target,opened.linked(),fd,receipt,info),
            native_fd_status::recorded(opened,sampled,receipt),
            marker_change(before,opened,world,Ok(fd)),
            native_path_status::preserved(opened,sampled),
            observed_close(sampled,after,close_call(target.abi(),fd),raw),
            after.frame()==sampled.frame(), after.returning_context()==sampled.returning_context(),
            after.slots()==sampled.slots().remove(fd as u32),
        ensures native_commit::retains(before,after), after.slots()==before.slots(),
            traversal::bound_directory(after,world.root,world.cursor),
            marker_completion(before,after,world,target,match info {Ok(s)=>Ok(marker_stat(s)),Err(e)=>Err(e)}),
    {
        assert(after.slots() =~= before.slots());
        assert(after.history().take(sampled.history().len() as int) =~= sampled.history());
        native_commit::retain(before,opened,sampled);
        native_commit::retain(before,sampled,after);
        traversal::unchanged_directory(opened,after,world.root,world.cursor);
    }

    fn create<K:ReadDirectory>(io:&mut K,target:Target,root:&[u8],marker:&[u8],
        Ghost(world):Ghost<DirectoryFacts>,Ghost(key):Ghost<usize>)->(r:Result<prepare::MarkerFile,i32>)
        requires prepare::component(marker@), root@==world.root, !root@.contains(0u8),
            marker@==world.context.marker_name, old(io).frame().listing.marker.1 is None, old(io).returning_context(),
            listing_status_scope(old(io),world,key,target),
        ensures native_commit::retains(old(io),final(io)),
            listing_status_scope(final(io),world,key,target),
            marker_completion(old(io),final(io),world,target,r),
            final(io).slots()==old(io).slots(), final(io).allocations()==old(io).allocations(),
            final(io).frame().listing==(ListingContext{marker:final(io).frame().listing.marker,..old(io).frame().listing}),
            directory_contents(final(io),world)==directory_contents(old(io),world),
            final(io).returning_context()==old(io).returning_context(),
            r matches Ok(stat) ==> final(io).frame().listing.marker.1==Some(stat),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/create.rs"))
    }

    impl<K:ReadDirectory> prepare::Entries for DirectoryEntries<K> {
        type Key=CursorKey;
        type Error=Error;
        type Cursor=ListingKey<K>;

        closed spec fn view(&self)->prepare::Listing<Error> {
            let world=self.entries.world();
            prepare::Listing{context:world.context,marker:prepare::classification(self.actor.unwrap().frame().listing.marker.1,world.context.owner),contents:directory_contents(&self.actor.unwrap(),world),
                remaining:unread(self.entries).len(),selected:match self.selected@ {Some(k)=>Some(k.raw.name@),None=>None},
                removals:self.removals@}
        }

        closed spec fn connected(&self)->bool {
            let world=self.entries.world();
            &&& self.actor matches Some(io)
            &&& io.returning_context() && io.frame().listing.opened is None
            &&& listing_status_scope(&io,world,self.entries.key(),self.entries.libc())
            &&& self.entries.key()!=0 && world.cursor<=i32::MAX && io.slots().contains_key(world.cursor)
            &&& io.allocations().contains_pair(self.entries.key(),world.cursor as i32)
            &&& io.slots().remove(world.cursor)==self.origin@.slots()
            &&& native_commit::retains(&self.origin@,&io)
            &&& native_readdir::valid(self.entries)
            &&& world.root==self.directory@
            &&& prepare::component(world.context.marker_name)
            &&& crate::staged::names_slot(world.root,self.slot@)
            &&& io.slots().contains_key(self.slot@)
            &&& io.slots()[self.slot@].directory==io.slots()[world.cursor].directory
            &&& self.failed@ is None ==> {
                let contents=directory_contents(&io,world);
                &&& pending(&io,self.entries,match self.selected@ {
                    Some(key)=>contents.remove(key.raw.name@), None=>contents,
                })
                &&& self.ended ==> contents.dom().is_empty() && children(unread(self.entries)).len()==0
            }
            &&& self.selected@ matches Some(key) ==> {
                let name=key.raw.name@;
                &&& key.raw.root@==world.root && key.parent@==world.context.directory
                &&& name!=world.context.marker_name && prepare::component(name) && directory_contents(&io,world).contains_key(name)
                &&& known(key.raw.dtype) ==> (key.raw.dtype==DT_DIR)==directory_contents(&io,world)[name].directory
            }
        }

        closed spec fn selected_key(&self,key:CursorKey)->bool {self.selected@==Some(key)}
        closed spec fn parent(key:CursorKey)->FileIdentity {key.parent@}
        closed spec fn name(key:CursorKey)->Seq<u8> {key.raw.name@}
        closed spec fn failed(&self)->Option<Error> {self.failed@}
        closed spec fn cursor(&self)->Self::Cursor {(self.entries.world().cursor,self.entries.key(),self.entries.libc(),self.origin@)}

        fn inspect(&mut self,name:&[u8])->Result<Option<prepare::MarkerFile>,Error> {
            proof {descriptor_spelling_without_nul(self.directory@,self.slot@);}
            let (_,_,_,target)=self.entries.position();
            let answer=report(inspect(self.actor.as_mut().unwrap(),target,&self.directory,name,
                    Ghost(self.entries.world()),Ghost(self.entries.key())),&mut self.failed);
            proof {
                native_commit::retain(&self.origin@,&old(self).actor.unwrap(),&self.actor.unwrap());
                if let Some(Error::Os(e))=self.failed@ {
                    let before=old(self).actor.unwrap();
                    assert(native_path_status::observed(target,before.linked(),prefix(self.directory@)+name@,
                        status_receipts(&self.actor.unwrap()).skip(status_receipts(&before).len() as int),Err(e)));
                }
                traversal::unchanged_directory(&old(self).actor.unwrap(),&self.actor.unwrap(),self.directory@,self.entries.world().cursor);
            }
            answer
        }

        fn next(&mut self)->prepare::NextEntry<CursorKey,Error> {
            match self.read_next() {
                Err(e)=>{
                    let answer=report(Err(e),&mut self.failed);
                    assert(self.failed@==Some(Error::Os(self.entries.error())));
                    answer
                },
                Ok(None)=>Ok(None),
                Ok(Some((raw,name)))=>{
                    let key=CursorKey{raw,parent:Ghost(self.entries.world().context.directory)};
                    proof {
                        if name@!=self.entries.world().context.marker_name {self.selected=Ghost(Some(key));}
                    }
                    Ok(Some((key,name)))
                }
            }
        }

        fn is_directory(&mut self,key:&CursorKey)->Result<bool,Error> {
            proof {descriptor_spelling_without_nul(key.raw.root@,self.slot@);}
            let (_,_,_,target)=self.entries.position();
            let answer=report(is_directory(self.actor.as_mut().unwrap(),&self.entries,target,&key.raw),&mut self.failed);
            proof {
                native_commit::retain(&self.origin@,&old(self).actor.unwrap(),&self.actor.unwrap());
                if let Some(Error::Os(e))=self.failed@ {
                    let before=old(self).actor.unwrap();
                    assert(native_path_status::entry_observed(target,before.linked(),self.entries.world().cursor as i32,
                        key.raw.root@,key.raw.name@,status_receipts(&self.actor.unwrap()).skip(status_receipts(&before).len() as int),Err(e)));
                }
                traversal::unchanged_directory(&old(self).actor.unwrap(),&self.actor.unwrap(),self.directory@,self.entries.world().cursor);
            }
            answer
        }

        fn remove(&mut self,key:CursorKey,recursive:bool)->Result<(),Error> {
            let listing=Ghost(self@);
            let ghost name=key.raw.name@;
            proof {descriptor_spelling_without_nul(key.raw.root@,self.slot@);}
            let (_,_,_,target)=self.entries.position();
            let owner=self.actor.take().unwrap();
            let (owner,reply)=remove(owner,target,key.raw,recursive,Ghost(self.entries.world()),listing);
            self.actor=Some(owner);
            proof {
                native_commit::retain(&self.origin@,&old(self).actor.unwrap(),&self.actor.unwrap());
                if reply is Ok {
                    assert(directory_contents(&self.actor.unwrap(),self.entries.world()) =~= listing@.contents.remove(name));
                }
                self.failed=Ghost(reply.err());
                self.selected=Ghost(None);
                self.removals=Ghost(self.removals@.push(prepare::Removal{parent:key.parent@,name,recursive,result:reply}));
            }
            reply
        }

        fn create(&mut self,name:&[u8])->Result<prepare::MarkerFile,Error> {
            proof {
                reveal(covers);
                assert(children(unread(self.entries)).len()==0);
            }
            proof { descriptor_spelling_without_nul(self.directory@,self.slot@); }
            let (_,_,_,target)=self.entries.position();
            let answer=report(create(self.actor.as_mut().unwrap(),target,&self.directory,name,
                Ghost(self.entries.world()),Ghost(self.entries.key())),&mut self.failed);
            proof {
                native_commit::retain(&self.origin@,&old(self).actor.unwrap(),&self.actor.unwrap());
                assert(self.failed@ matches Some(Error::Os(e)) ==>
                    marker_completion(&old(self).actor.unwrap(),&self.actor.unwrap(),self.entries.world(),target,Err(e)));
            }
            answer
        }
    }

}

#[path = "scratch_remove.rs"]
pub(super) mod removal;

verus! {
    use super::public::{self,Credentials,Reason,ScratchAcquireError,ScratchDirectory};
    use acquire::Acquire;
    use prepare::Entries;
    use crate::path_coordinates::WorkingDirectory;
    use crate::public_files::{Cwd,CwdKernel};

    const ARM_FLOCK:u32=include!(concat!(env!("RUST_SCRATCH"),"/flock-aarch64.rs"));
    const X86_FLOCK:u32=include!(concat!(env!("RUST_SCRATCH"),"/flock-x86_64.rs"));
    pub(super) closed spec fn flock_number(target:Target)->u32 {
        match target.abi() {Abi::Arm=>ARM_FLOCK,Abi::X86=>X86_FLOCK}
    }

    pub(super) open spec fn same_status<K:status::History + Observed>(before:&K,after:&K)->bool {
        &&& status::unchanged(before,after)
        &&& before.status_history()==after.status_history()
        &&& before.metadata()==after.metadata()
    }

    pub(super) trait Blocking:status::History + Observed {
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
        include!(concat!(env!("RUST_SCRATCH"),"/flock_cvt.rs"))
    }

    fn lock_slot<K:CandidateStatus>(kernel:&mut K,target:Target,dir:&Owner)->(r:Result<(),i32>)
        requires owns_candidate(old(kernel),*dir),
        ensures same_status(old(kernel),final(kernel)),
            final(kernel).flock_request().0==flock_number(target) && final(kernel).flock_request().1==dir.slot() &&
            final(kernel).flock_request().2==LOCK_EX,
            r is Ok ==> !(final(kernel).blocker() matches Some(other) && other!=dir.description()),
            r==if final(kernel).flock_request().3<0 {Err((-(final(kernel).flock_request().3 as int)) as i32)} else {Ok(())},
    {
        include!(concat!(env!("RUST_SCRATCH"),"/blocking_slot.rs"))
    }


    struct Candidate {
        owner:Option<Owner>, held:bool,
        binding:Option<FileIdentity>,
        checks:Seq<acquire::Check<Owner,Error>>,
    }

    spec fn latest<K:Linux>(checks:Seq<acquire::Check<Owner,Error>>,dir:Owner)->acquire::Directory
        decreases checks.len(),
    {
        if checks.len()==0 {acquire::Directory{identity:K::inode(dir.description()),uid:0,mode:0}} else {
            match checks.last() {
                acquire::Check::Status(h,Ok(status)) if h==dir => status,
                _ => latest::<K>(checks.drop_last(),dir),
            }
        }
    }

    // One Linux actor moves into the active ReadDir. The cursor retains
    // the candidate table without the transient stream until its destructor.
    struct NativeScratch<K:Linux,M,C> {
        path:ScratchPath<Option<K>>, mkdir:M, cwd:Cwd<C>, target:Target,
        cursor:Ghost<Option<ListingKey<K>>>,
        anchor:Ghost<Option<(Seq<u8>,Result<(),Reason<i32>>)>>,
        candidate:Ghost<Candidate>, failed:Ghost<Option<Error>>,
    }

    impl<K:CandidateStatus+ReadDirectory,M:Rebindings<K>,C:CwdKernel> acquire::Acquire
        for NativeScratch<K,M,C> {
        type Error=Error;
        type Handle=Owner;
        type Listing=DirectoryEntries<K>;
        type Actor=K;

        closed spec fn failed(&self)->Option<Error> {self.failed@}
        closed spec fn physical(&self)->K {
            match self.path.1 {Some(io)=>io,None=>self.cursor@.unwrap().3}
        }

        closed spec fn anchored(&self)->bool {
            self.anchor@ matches Some((_,Ok(())))
        }
        closed spec fn consistent(&self)->bool {
            &&& self.candidate@.owner matches Some(f) ==> self.anchored() && !self.path.0@.contains(0u8) &&
                live(self.descriptors(),f)
            &&& match self.path.1 {
                Some(io)=>self.cursor@ is None && io.frame().listing.opened is None &&
                    io.frame().listing.stream is None && io.returning_context(),
                None=>self.cursor@ matches Some((_,_,target,_)) && target==self.target,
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
        closed spec fn admission(&self)->Seq<acquire::Check<Owner,Error>> {self.candidate@.checks}
        closed spec fn locked(&self)->Option<Owner> {
            if self.candidate@.held {self.candidate@.owner} else {None}
        }
        closed spec fn candidate(&self)->Option<Owner> {self.candidate@.owner}
        closed spec fn listing_cursor(&self)->Option<ListingKey<K>> {self.cursor@}
        closed spec fn binding(&self)->Option<FileIdentity> {self.candidate@.binding}
        closed spec fn rebindings(&self)->nat {self.mkdir.left(self.physical(),self.target,self.spelling())}
        closed spec fn opened(&self,start:Self,h:Owner)->bool {
            &&& start.target==self.target && start.spelling()==self.spelling()
            &&& issued(&start.mkdir,&self.mkdir,self.target,self.spelling())
            &&& descriptor_frame(&start.physical(),&self.physical())
            &&& directory_opened(&start.physical(),&self.physical(),self.target,None,self.spelling(),Ok(h))
        }
        closed spec fn superseded(&self,start:Self,h:Owner)->bool {
            &&& start.target==self.target && start.spelling()==self.spelling()
            &&& issued(&start.mkdir,&self.mkdir,self.target,self.spelling())
            &&& descriptor_frame(&start.physical(),&self.physical())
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
            let result=ScratchPath::open(&mut self.path,&mut self.mkdir,self.target);
            proof {
                if result==Ok(None) {
                    self.mkdir.missed(&old(self).mkdir,&old(self).physical(),&self.physical(),self.target,self.spelling());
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
                    self.mkdir.retired(&start.mkdir,&start.physical(),&old(self).physical(),&self.physical(),self.target,self.spelling(),dir);
                }
                self.candidate=Ghost(Candidate{owner:None,held:false,..self.candidate@});
            }
        }

        fn metadata(&mut self,dir:&Owner)->Result<acquire::Directory,Error> {
            let (sample,receipt)=metadata(self.path.1.as_mut().unwrap(),self.target,dir);
            let result=report(sample,&mut self.failed);
            proof {
                assert(native_fd_status::observed(self.target,old(self).path.1.unwrap().linked(),dir.slot() as i32,receipt@.1,receipt@.0));
                assert(match (sampled_directory(receipt@.0),result) {
                    (Ok(expected),Ok(actual))=>expected==actual,
                    (Err(expected),Err(Error::Os(actual)))=>expected==actual,
                    _=>false,
                });
                self.candidate=Ghost(Candidate{checks:self.admission().push(acquire::Check::Status(*dir,result)),..self.candidate@});
            }
            result
        }

        fn lock(&mut self,dir:&Owner)->Result<(),Error> {
            let raw=include!(concat!(env!("RUST_SCRATCH"),"/acquire_lock.rs"));
            let result=report(raw,&mut self.failed);
            proof {
                let request=self.path.1.unwrap().flock_request();
                assert(request.0==flock_number(self.target) && request.1==dir.slot() && request.2==LOCK_EX);
                assert(result==if request.3<0 {Err(Error::Os((-(request.3 as int)) as i32))} else {Ok(())});
                self.candidate=Ghost(Candidate{held:result is Ok,
                    checks:self.admission().push(acquire::Check::Lock(*dir,result)),..self.candidate@});
            }
            result
        }

        fn path_identity(&mut self)->Result<Option<FileIdentity>,Error> {
            let result=include!(concat!(env!("RUST_SCRATCH"),"/acquire_binding.rs"));
            proof {
                assert(binding_observed(&old(self).path.1.unwrap(),&self.path.1.unwrap(),self.target,self.path.0@,result));
                if let Ok(binding)=result {self.candidate=Ghost(Candidate{binding,..self.candidate@});}
            }
            let answer=report(result,&mut self.failed);
            assert(self.failed@ matches Some(Error::Os(e)) ==>
                binding_observed(&old(self).path.1.unwrap(),&self.path.1.unwrap(),self.target,self.path.0@,Err(e)));
            answer
        }

        fn entries(&mut self,dir:&Owner,owner:u32,marker:&[u8])->Result<DirectoryEntries<K>,Error> {
            let ghost table=self.descriptors();
            let actor=self.path.1.take().unwrap();
            let (idle,result)=entries(actor,self.target,dir,owner,marker,Ghost(table),Ghost(K::inode(dir.description())));
            self.path.1=idle;
            proof {
                if let Ok(list)=&result {
                    self.cursor=Ghost(Some(list.cursor()));
                }
            }
            let answer=report(result,&mut self.failed);
            proof {
                if let Some(Error::Os(e))=self.failed@ {
                    let ready=self.path.1.unwrap();
                    assert(opened_listing(&actor,&ready,self.target,ready.frame().listing.open_path,
                        proc_scope(*dir,table,K::inode(dir.description()),owner,marker@),Err(e)));
                }
            }
            answer
        }

        fn finish_entries(&mut self,list:DirectoryEntries<K>) {
            proof { self.failed=Ghost(list.failed()); }
            include!(concat!(env!("RUST_SCRATCH"),"/finish_entries.rs"));
            proof { self.cursor=Ghost(None); }
        }

    }

    impl<K:CandidateStatus+ReadDirectory,M:Rebindings<K>,C:CwdKernel> super::public::Location
        for NativeScratch<K,M,C> {
        fn export(&self)->(r:Vec<u8>) { self.path.0.clone() }
    }

    impl<K:CandidateStatus+ReadDirectory,M:Rebindings<K>,C:CwdKernel>
        NativeScratch<K,M,C> {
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
