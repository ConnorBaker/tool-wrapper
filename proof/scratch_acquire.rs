//! Native scratch requests and their ordinary Linux replies.

use super::*;
use crate::native_direct_output::close_call;
use crate::native_directory::{self, Physical, Slots};
use crate::native_directory_stat::{self, Observed};
use crate::native_dirstream::release::{self, Destructor, Report, Streams};
use crate::native_fdopendir::{self, BlockStat};
use crate::native_listing::{DirectoryBuffer, DirectoryCall, DirectoryOpen, ListingContext};
pub(super) use crate::native_metadata::{Stat, file_identity};
use crate::native_readdir::{self, Reader, ScanState};
use crate::public_files::{Utf8, descriptor_path};
use crate::unix_path::prefix;
use crate::{
    acquire,
    native_commit::Abi,
    native_fcntl::{self, Target},
    native_mkdir, native_named_entry, native_path_status, native_unlink, prepare,
};
use native_mkdir::Error;

verus! {
    const ENOENT:i32 = include!(concat!(env!("RUST_SCRATCH"),"/ENOENT.rs"));
    pub(in crate::scratch_lease) const EEXIST:i32 = include!(concat!(env!("RUST_SCRATCH"),"/EEXIST.rs"));
    use super::public::ScratchPath;

    pub(in crate::scratch_lease) trait MakeDirectory: native_mkdir::Kernel + Sized {
        spec fn attempts(&self)->nat;

        proof fn progress(before:Self,after:Self)
            requires after.mkdirs().drop_last()==before.mkdirs(), after.mkdirs().len()==before.mkdirs().len()+1,
                after.mkdirs().last().raw==0 || after.mkdirs().last().raw==-(EEXIST as int),
            ensures after.attempts()<before.attempts();

    }

    spec fn created<M:MakeDirectory>(after:M,path:Seq<u8>)->Result<(),Error> {
        if path.contains(0) {Err(Error::InvalidPath)} else {native_mkdir::result(after.mkdirs().last().raw)}
    }

    fn mkdir<M:MakeDirectory>(maker:&mut M,target:Target,path:&[u8],mode:u32)->(r:Result<(),Error>)
        ensures r==created(*final(maker),path@),
            (r is Ok || r==Err(Error::Os(EEXIST))) ==> final(maker).attempts()<old(maker).attempts(),
            if path@.contains(0) { *final(maker)==*old(maker) } else {
                native_mkdir::returned(old(maker),final(maker),native_mkdir::arguments(target.abi(),mode),path@,final(maker).mkdirs().last().raw)
            },
    {
        let result=native_mkdir::create(maker,target,path,mode);
        proof {
            if !path@.contains(0) {
                assert(maker.mkdirs().drop_last() =~= old(maker).mkdirs());
                if result is Ok || result==Err(Error::Os(EEXIST)) { M::progress(*old(maker),*maker); }
            }
        }
        result
    }

    // Both requests observe the one stored path. The mkdir port records
    // pathname effects and open owns the descriptor table transition.
    impl<K:Linux> ScratchPath<K> {
        fn open<M:MakeDirectory>(&mut self,maker:&mut M,target:Target)->(r:Result<Option<K::File>,Error>)
            ensures final(self).0==old(self).0, final(self).1.closes()==old(self).1.closes(),
                r is Ok ==> final(maker).attempts()<old(maker).attempts(),
                if old(self).0@.contains(0) { *final(maker)==*old(maker) } else {
                    native_mkdir::returned(old(maker),final(maker),native_mkdir::arguments(target.abi(),0o700),old(self).0@,final(maker).mkdirs().last().raw)
                },
                match created(*final(maker),old(self).0@) {
                    Err(e) if e!=Error::Os(EEXIST) => r==Err(e) && descriptor_view(&final(self).1)==descriptor_view(&old(self).1) &&
                        final(self).1.last_open()==old(self).1.last_open(),
                    _ => {
                        let last=final(self).1.last_open();
                        &&& last.base is None && last.path==old(self).0@ && last.mode==0
                        &&& last.flags == (OFlags::RDONLY|OFlags::DIRECTORY|OFlags::NOFOLLOW|OFlags::CLOEXEC|OFlags::LARGEFILE)
                        &&& match (last.answer,r) {
                            (Ok((slot,ofd,inode)),Ok(Some(f))) => f.slot()==slot && f.description()==ofd && f.identity()==inode &&
                                fresh(descriptor_view(&old(self).1),f) && descriptor_view(&final(self).1)==descriptor_view(&old(self).1).insert(slot,
                                    Descriptor{description:ofd,close_on_exec:true}),
                            (Err(e),Ok(None)) => e==ENOENT && descriptor_view(&final(self).1)==descriptor_view(&old(self).1),
                            (Err(e),Err(Error::Os(reported))) => reported==e && e!=ENOENT && e!=EINTR && descriptor_view(&final(self).1)==descriptor_view(&old(self).1),
                            _ => false,
                        }
                    }
                },
        {
            include!(concat!(env!("RUST_SCRATCH"),"/acquire_open.rs"))
        }

        fn discard(&mut self,dir:K::File)
            where K::File:Slot
            requires descriptor_view(&old(self).1).contains_key(dir.slot()), descriptor_view(&old(self).1)[dir.slot()].description==dir.description(),
            ensures final(self).0==old(self).0, descriptor_view(&final(self).1)==descriptor_view(&old(self).1).remove(dir.slot()),
                final(self).1.closes()==old(self).1.closes().push(dir.slot()),
        {
            include!(concat!(env!("RUST_SCRATCH"),"/discard.rs"));
        }
    }

    fn close_candidate<K:Linux>(io:&mut K,candidate:K::File)
        where K::File:Slot
        requires descriptor_view(old(io)).contains_key(candidate.slot()), descriptor_view(old(io))[candidate.slot()].description==candidate.description(),
        ensures descriptor_view(final(io))==descriptor_view(old(io)).remove(candidate.slot()), final(io).closes()==old(io).closes().push(candidate.slot()),
    {
        close_slot(io,candidate.raw() as u32);
    }
    pub(in crate::scratch_lease) enum Location {
        Path(Seq<u8>),
    }
    spec fn owns_candidate<K:Linux>(io:&K,dir:K::File)->bool {
        descriptor_view(io).contains_key(dir.slot()) &&
            descriptor_view(io)[dir.slot()].description==dir.description()
    }
    trait CandidateStatus:Linux + native_fd_status::Kernel + Blocking {
        // A successful status of this retained Linux descriptor names its inode.
        proof fn observed_candidate_inode(
            &self,target:Target,dir:Self::File,receipt:native_fd_status::Receipt,info:Stat,
        )
            requires owns_candidate(self,dir), dir.slot()<=i32::MAX,
                native_fd_status::observed(target,self.linked(),dir.slot() as i32,receipt,Ok(info)),
            ensures (info.dev,info.ino)==dir.identity();
    }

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

    fn metadata<K:CandidateStatus>(io:&mut K,target:Target,dir:&K::File)
        ->(r:(Result<acquire::Directory,i32>,Ghost<(Result<Stat,i32>,native_fd_status::Receipt)>))
        where K::File:Slot
        requires owns_candidate(old(io),*dir),
        ensures native_path_status::preserved(old(io),final(io)),
            native_fd_status::observed(target,old(io).linked(),dir.slot() as i32,r.1@.1,r.1@.0),
            r.0==sampled_directory(r.1@.0),
            r.0 matches Ok(d) ==> d.identity==dir.identity(),
    {
        let slot=dir.raw();
        let (info,receipt)=native_fd_status::fstat(io,target,slot);
        proof {
            if let Ok(stat)=info {old(io).observed_candidate_inode(target,*dir,receipt@,stat);}
        }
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
        marker:prepare::Marker, remaining:nat, created:Option<u32>, cursor:u32,
    }
    spec fn listing_status_scope<K:traversal::Branch>(
        io:&K,world:DirectoryFacts,key:usize,target:Target,
    )->bool {
        &&& io.frame().listing.stream==Some((world.cursor,key,target))
        &&& io.frame().listing.open_path==world.root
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
                native_path_status::observed(target,before.linked(),prefix(world.root)+world.context.marker_name,
                    status_receipts(self).skip(status_receipts(before).len() as int),reply),
            ensures match reply {
                Ok(stat)=>prepare::classification(Some(marker_stat(stat)),world.context.owner)==world.marker,
                Err(e) if e==ENOENT=>world.marker==prepare::Marker::Missing,
                _=>true,
            };

        proof fn entry_observed(&self,before:&Self,world:DirectoryFacts,key:usize,target:Target,
                name:Seq<u8>,reply:Result<Stat,i32>)
            requires listing_status_scope(before,world,key,target), native_path_status::unchanged(before,self),
                native_path_status::entry_observed(target,before.linked(),world.cursor as i32,world.root,name,
                    status_receipts(self).skip(status_receipts(before).len() as int),reply),
            ensures reply matches Ok(stat) ==> name!=world.context.marker_name && directory_contents(before,world).contains_key(name) ==>
                (stat.mode & 0o170000==0o040000)==directory_contents(before,world)[name].directory;
    }

    spec fn marker_stat(info:Stat)->prepare::MarkerFile {
        prepare::MarkerFile{regular:info.mode & 0o170000 == 0o100000,uid:info.uid,links:info.links,size:info.size}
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
                Ok(stat)=>prepare::classification(Some(marker_stat(stat)),world.context.owner)==world.marker,
                Err(e) if e==ENOENT=>world.marker==prepare::Marker::Missing,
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
            r matches Ok(m) ==> prepare::classification(m,world.context.owner)==world.marker,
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
    pub(in crate::scratch_lease) trait Slot:File {
        fn raw(&self)->(slot:i32) ensures slot>=0, slot==self.slot();
    }
    spec fn dot_bytes(name:Seq<u8>)->bool {
        (name.len()==1 || name.len()==2) && name[0]==b'.' && (name.len()==1 || name[1]==b'.')
    }
    spec fn dot_entry(key:Key)->bool { dot_bytes(key.name@) }

    spec fn visitable<K:traversal::Branch>(actor:&K,world:DirectoryFacts,key:Key)->bool {
        &&& key.root@==world.root && prepare::component(key.name@)
        &&& if key.name@==world.context.marker_name {world.marker!=prepare::Marker::Missing} else {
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

    fn read_pointer<K:ReadDirectory>(actor:&K,io:&mut K::ListingStream)->(r:Option<Key>)
        requires native_readdir::valid(*old(io)),listing_status_scope(actor,old(io).world(),old(io).key(),old(io).libc()),
        ensures native_readdir::valid(*final(io)), final(io).key()==old(io).key(), final(io).libc()==old(io).libc(), final(io).world()==(DirectoryFacts{remaining:final(io).world().remaining,..old(io).world()}),
            match r {
                None=>final(io).error()==0 ==> directory_contents(actor,old(io).world()).dom().is_empty(),
                Some(key)=>final(io).world().remaining<old(io).world().remaining &&
                    (dot_entry(key) || visitable(actor,old(io).world(),key)),
            },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/std_readdir.rs"))
    }

    fn stream_next<K:ReadDirectory>(actor:&K,io:&mut K::ListingStream,ended:&mut bool)->(r:Option<Result<Key,i32>>)
        requires native_readdir::valid(*old(io)),listing_status_scope(actor,old(io).world(),old(io).key(),old(io).libc()),
            *old(ended) ==> directory_contents(actor,old(io).world()).dom().is_empty(),
        ensures native_readdir::valid(*final(io)), final(io).key()==old(io).key(), final(io).libc()==old(io).libc(), final(io).world()==(DirectoryFacts{remaining:final(io).world().remaining,..old(io).world()}),
            match r {
                None=>directory_contents(actor,old(io).world()).dom().is_empty() && *final(ended),
                Some(Err(e))=>*final(ended) && final(io).error()==e && e!=0,
                Some(Ok(key))=>!*final(ended) && final(io).world().remaining<old(io).world().remaining &&
                    visitable(actor,old(io).world(),key),
            },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/std_readdir_ended.rs"));
        let ghost initial=io.world();
        loop
            invariant native_readdir::valid(*io), !*ended, initial==old(io).world(), io.world()==(DirectoryFacts{remaining:io.world().remaining,..initial}),
                io.world().remaining<=initial.remaining, io.key()==old(io).key(), io.libc()==old(io).libc(),
                listing_status_scope(actor,io.world(),io.key(),io.libc()),
            decreases io.world().remaining,
        {
            let item=read_pointer(actor,io);
            let key=match item {
                Some(key)=>key,
                None=>return include!(concat!(env!("RUST_SCRATCH"),"/std_readdir_null.rs")),
            };
            include!(concat!(env!("RUST_SCRATCH"),"/std_readdir_dot.rs"));
            return Some(Ok(key));
        }
    }

    struct ProcDirectory {
        candidate:u32, description:int, context:prepare::DirectoryContext, table:DescriptorTable,
    }

    spec fn retained_candidate(scope:ProcDirectory)->bool {
        scope.table.contains_key(scope.candidate) && scope.table[scope.candidate].description==scope.description
    }

    spec fn reopened_slot(scope:ProcDirectory,slots:Slots,fd:u32)->bool {
        &&& !scope.table.contains_key(fd) && slots.contains_key(fd)
        &&& native_directory::descriptors(slots.remove(fd))==scope.table
        &&& slots[fd].descriptor.close_on_exec
        &&& forall|previous:u32| #[trigger] scope.table.contains_key(previous) ==>
            scope.table[previous].description!=slots[fd].descriptor.description
    }

    spec fn directory_open(target:Target)->DirectoryOpen {
        match target {
            Target::Gnu(Abi::Arm)=>DirectoryOpen{number:56,base:Some(-100i32),flags:542720,mode:0},
            Target::Gnu(Abi::X86)=>DirectoryOpen{number:257,base:Some(-100i32),flags:591872,mode:0},
            Target::Musl(Abi::Arm)=>DirectoryOpen{number:56,base:Some(-100i32),flags:671744,mode:0},
            Target::Musl(Abi::X86)=>DirectoryOpen{number:2,base:None,flags:622592,mode:0},
        }
    }

    fn directory_request(target:Target)->(r:DirectoryOpen)
        ensures r==directory_open(target),
    {
        match target {
            Target::Gnu(Abi::Arm)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-gnu-aarch64.rs")),
            Target::Gnu(Abi::X86)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-gnu-x86_64.rs")),
            Target::Musl(Abi::Arm)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-musl-aarch64.rs")),
            Target::Musl(Abi::X86)=>include!(concat!(env!("RUST_SCRATCH"),"/opendir-musl-x86_64.rs")),
        }
    }

    trait ReadDirectory: traversal::Branch + ListingStatus {
        type ListingStream:Mutate;

        // A complete enumeration of the live bound directory supplies the
        // selected record, or accounts for every remaining non-marker child.
        fn publish(&self,stream:&mut Self::ListingStream,row:Option<native_readdir::Record>)->(r:Option<Key>)
            requires listing_status_scope(self,old(stream).world(),old(stream).key(),old(stream).libc()),
            ensures native_readdir::same_buffer(*old(stream),*final(stream)), final(stream).error()==old(stream).error(),
                final(stream).world()==(DirectoryFacts{remaining:final(stream).world().remaining,..old(stream).world()}),
                match (row,r) {
                    (None,None)=>final(stream).error()==0 ==> directory_contents(self,old(stream).world()).dom().is_empty(),
                    (Some(entry),Some(key))=>key.name@==entry.name@ && key.dtype==entry.dtype &&
                        key.root@==old(stream).world().root && final(stream).world().remaining<old(stream).world().remaining &&
                        (dot_entry(key) || visitable(self,old(stream).world(),key)),
                    _=>false,
                };

        // Vary which pathname the traversal view describes. This ghost
        // selection issues no filesystem or descriptor operation.
        fn focus(&mut self,Ghost(scope):Ghost<traversal::CoordinateScope>)
            requires traversal::coordinates(scope)==traversal::coordinates(old(self).frame().scope),
            ensures final(self).frame()==(native_unlink::NamespaceFrame{scope,..old(self).frame()}),
                crate::native_commit::unchanged_history(old(self),final(self)),
                final(self).slots()==old(self).slots(), final(self).allocations()==old(self).allocations(),
                final(self).returning_context()==old(self).returning_context(),
                final(self).status_history()==old(self).status_history(), final(self).linked()==old(self).linked();

        // The retained procfs link resolves to its current inode at open.
        // Success gives a fresh close-on-exec description of that inode.
        fn open_slot(&mut self,request:DirectoryOpen,path:&[u8],Ghost(scope):Ghost<ProcDirectory>)->(raw:i64)
            requires old(self).frame().listing.stream is None, old(self).frame().listing.opened is None, retained_candidate(scope),
                crate::staged::names_slot(path@,scope.candidate), !path@.contains(0u8), request.flags & 0o2000000!=0,
            ensures final(self).returning_context()==old(self).returning_context(), final(self).metadata()==old(self).metadata(), -4095<=raw<=i32::MAX, final(self).frame().listing.operations==old(self).frame().listing.operations.push(DirectoryCall::Open(request,path@,raw)),
                final(self).frame().listing.stream is None, final(self).frame().listing.open_path==path@, final(self).frame().listing.rollback==old(self).frame().listing.rollback,
                final(self).allocations()==old(self).allocations(),
                if raw<0 {
                    final(self).frame().listing.opened is None && native_directory::descriptors(final(self).slots())==scope.table
                } else {
                    final(self).frame().listing.opened==Some((raw as u32,scope.context.directory)) &&
                        reopened_slot(scope,final(self).slots(),raw as u32) &&
                        traversal::bound_directory(final(self),path@,raw as u32) &&
                        final(self).slots().contains_key(scope.candidate) &&
                        final(self).slots()[scope.candidate].directory==final(self).slots()[raw as u32].directory
                };

        fn mark(&mut self,request:native_fcntl::Request)->(raw:i64)
            requires request.fd>=0, old(self).frame().listing.opened matches Some((slot,_)) && slot==request.fd as u32, old(self).slots().contains_key(request.fd as u32),
            ensures final(self).frame().scope==old(self).frame().scope,
                final(self).frame().entries==old(self).frame().entries,final(self).frame().stable==old(self).frame().stable,
                final(self).returning_context()==old(self).returning_context(), final(self).metadata()==old(self).metadata(), final(self).frame().listing.opened==old(self).frame().listing.opened, final(self).frame().listing.stream==old(self).frame().listing.stream,
                final(self).frame().listing.open_path==old(self).frame().listing.open_path,
                final(self).frame().listing.operations==old(self).frame().listing.operations.push(DirectoryCall::Flag(request,raw)), -4095<=raw<=0,
                final(self).frame().listing.rollback==old(self).frame().listing.rollback, final(self).slots()==native_directory::marked(old(self).slots(),request.fd,raw),
                final(self).allocations()==old(self).allocations();

        fn buffer(&mut self,slot:u32,target:Target,kind:DirectoryBuffer,Ghost(owner):Ghost<u32>,Ghost(marker):Ghost<Seq<u8>>)
            ->(r:Result<Self::ListingStream,i32>)
            requires slot<=i32::MAX, old(self).frame().listing.opened matches Some((opened,_)) && opened==slot,
                old(self).frame().listing.stream is None, old(self).slots().contains_key(slot),
            ensures final(self).frame().scope==old(self).frame().scope,
                final(self).frame().entries==old(self).frame().entries,final(self).frame().stable==old(self).frame().stable,
                final(self).returning_context()==old(self).returning_context(), final(self).metadata()==old(self).metadata(), final(self).frame().listing.open_path==old(self).frame().listing.open_path,
                final(self).slots()==old(self).slots(), final(self).frame().listing.rollback==old(self).frame().listing.rollback,
                final(self).frame().listing.operations==old(self).frame().listing.operations.push(DirectoryCall::Allocate(slot,kind,match r {Ok(_)=>Ok(()),Err(e)=>Err(e)})),
                match r {
                    Ok(stream)=>{
                        let world=stream.world();
                        &&& world.root==old(self).frame().listing.open_path && world.created is None
                        &&& world.context==(prepare::DirectoryContext{directory:old(self).frame().listing.opened.unwrap().1,owner,marker_name:marker})
                        &&& world.cursor==slot && final(self).frame().listing.opened is None && final(self).frame().listing.stream==Some((slot,stream.key(),stream.libc()))
                        &&& native_readdir::valid(stream) && stream.descriptor()==slot && stream.libc()==target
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
                final(self).frame().listing==(ListingContext{opened:None,rollback:old(self).frame().listing.rollback.push(
                    release::Event::Close(crate::native_commit::Call::Close(opcode,fd),raw)),..old(self).frame().listing}),
                final(self).allocations()==old(self).allocations(), final(self).slots()==old(self).slots().remove(fd as u32);

        // In the returning source projection, the owner finishes dropping.
        // The native destructor itself has already consumed the resources.
        fn finish_return(&mut self,stream:Self::ListingStream,Ghost(report):Ghost<Report>)
            requires old(self).frame().listing.stream==Some((stream.world().cursor,stream.key(),stream.libc())),
                !old(self).allocations().contains_key(stream.key()), !old(self).slots().contains_key(stream.world().cursor),
            ensures final(self).frame().listing==(ListingContext{stream:None,..old(self).frame().listing}),
                final(self).metadata()==old(self).metadata(), final(self).events()==old(self).events(),
                final(self).slots()==old(self).slots(), final(self).allocations()==old(self).allocations(),
                final(self).returning_context()==old(self).returning_context(), report.destructor==Destructor::Returned;
    }

    spec fn buffer_for(stat:BlockStat)->DirectoryBuffer {
        DirectoryBuffer::Clamped(native_fdopendir::clamped(stat))
    }

    spec fn dir_result<S:Mutate>(end:Seq<DirectoryCall>,metadata:Seq<native_directory_stat::Call>,target:Target,path:Seq<u8>,r:Result<S,i32>)->bool {
        end.len()>0 && match end[0] {
            DirectoryCall::Open(request,coordinate,raw) if request==directory_open(target) && coordinate==path =>
                if raw<0 {end.len()==1 && metadata.len()==0 && r==Err((-(raw as int)) as i32)} else {
                    let slot=raw as u32;
                    match target {
                        Target::Gnu(_)=>exists|observed:Result<BlockStat,i32>|
                            #[trigger] native_directory_stat::observed(target,slot as i32,metadata,observed) &&
                            match observed {
                                Err(e)=>end.len()==1 && r==Err(e),
                                Ok(stat) if stat.stat.mode & 0o170000!=0o040000=>
                                    end.len()==1 && r==Err(ENOTDIR),
                                Ok(stat)=>allocated(end,1,slot,buffer_for(stat),r),
                            },
                        Target::Musl(abi)=>metadata.len()==0 && end.len()>1 && match end[1] {
                            DirectoryCall::Flag(req,_) if req==native_fcntl::call(abi,slot as i32,2,1) =>
                                allocated(end,2,slot,DirectoryBuffer::Zeroed,r),
                            _=>false,
                        },
                    }
                },
            _=>false,
        }
    }

    spec fn allocated<S:Mutate>(calls:Seq<DirectoryCall>,at:int,slot:u32,kind:DirectoryBuffer,r:Result<S,i32>)->bool {
        calls.len()>at && match r {
            Ok(stream)=>calls.len()==at+1 && calls[at]==DirectoryCall::Allocate(slot,kind,Ok(())) && stream.world().cursor==slot,
            Err(e)=>calls.len()==at+1 && calls[at]==DirectoryCall::Allocate(slot,kind,Err(e)),
        }
    }

    const ENOTDIR:i32=include!(concat!(env!("RUST_SCRATCH"),"/ENOTDIR.rs"));

    proof fn mark_preserves_ambient(slots:Slots,fd:i32,raw:i64)
        ensures native_directory::marked(slots,fd,raw).remove(fd as u32)==slots.remove(fd as u32),
    {
        assert(native_directory::marked(slots,fd,raw).remove(fd as u32) =~= slots.remove(fd as u32));
    }

    // An open failure owns no new slot. A later failure releases the one
    // returned by open, with a single raw close that leaves its error intact.
    spec fn rollback_effect<S>(target:Target,calls:Seq<DirectoryCall>,events:Seq<release::Event>,r:Result<S,i32>)->bool {
        match calls.first() {
            DirectoryCall::Open(_,_,raw) if raw>=0 && r is Err => events.len()==1 &&
                match events[0] {
                    release::Event::Close(call,word)=>call==close_call(target.abi(),raw as i32) && -4095<=word<=0,
                    _=>false,
                },
            _=>events.len()==0,
        }
    }

    fn rollback<K:ReadDirectory>(io:&mut K,target:Target,fd:i32)->(raw:i64)
        requires native_directory::has_slot(old(io).slots(),fd), old(io).frame().listing.opened matches Some((slot,_)) && slot==fd as u32,
        ensures -4095<=raw<=0,
            final(io).returning_context()==old(io).returning_context(), final(io).metadata()==old(io).metadata(),
            final(io).frame().listing==(ListingContext{opened:None,rollback:old(io).frame().listing.rollback.push(
                release::Event::Close(close_call(target.abi(),fd),raw)),..old(io).frame().listing}),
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

    fn libc_opendir<K:ReadDirectory>(io:&mut K,target:Target,path:&[u8],scope:Ghost<ProcDirectory>)->(r:Result<K::ListingStream,i32>)
        requires old(io).frame().listing.stream is None, old(io).frame().listing.opened is None, retained_candidate(scope@), crate::staged::names_slot(path@,scope@.candidate),
        ensures final(io).returning_context()==old(io).returning_context(),
            final(io).frame().listing.opened is None, final(io).frame().listing.open_path==path@,
            dir_result(final(io).frame().listing.operations.skip(old(io).frame().listing.operations.len() as int),
                final(io).metadata().skip(old(io).metadata().len() as int),target,path@,r),
            rollback_effect(target,final(io).frame().listing.operations.skip(old(io).frame().listing.operations.len() as int),
                final(io).frame().listing.rollback.skip(old(io).frame().listing.rollback.len() as int),r),
            match r {
                Ok(stream)=>{
                    let world=stream.world();
                    &&& world.root==path@ && world.context==scope@.context && world.created is None
                    &&& traversal::bound_directory(final(io),path@,world.cursor)
                    &&& final(io).slots().contains_key(scope@.candidate)
                    &&& final(io).slots()[scope@.candidate].directory==final(io).slots()[world.cursor].directory
                    &&& final(io).frame().listing.stream==Some((world.cursor,stream.key(),stream.libc())) && !scope@.table.contains_key(world.cursor)
                    &&& native_readdir::valid(stream) && stream.descriptor()==world.cursor && stream.libc()==target
                    &&& stream.key()!=0 && reopened_slot(scope@,final(io).slots(),world.cursor)
                    &&& final(io).allocations().contains_key(stream.key()) && final(io).allocations()[stream.key()]==world.cursor
                },
                Err(_)=>final(io).frame().listing.stream is None && native_directory::descriptors(final(io).slots())==scope@.table,
            },
    {
        let request=directory_request(target);
        proof {
            descriptor_spelling_without_nul(path@,scope@.candidate);
            assert(542720u32 & 0o2000000!=0 && 591872u32 & 0o2000000!=0 &&
                671744u32 & 0o2000000!=0 && 622592u32 & 0o2000000!=0) by(compute);
        }
        let raw=io.open_slot(request,path,scope);
        let ghost start=old(io).frame().listing.operations.len() as int;
        let ghost first=old(io).frame().listing.rollback.len() as int;
        proof {
            assert(io.frame().listing.operations.skip(start) =~= seq![DirectoryCall::Open(request,path@,raw)]);
        }
        let slot=match crate::native_commit::owned_fd(raw) {
            Ok(slot)=>slot as u32,Err(e)=>return Err(e),
        };
        let buffer=match target {
            Target::Gnu(_)=>{
                let ghost opened=*io;
                let observed=native_directory_stat::read(io,target,slot as i32);
                proof {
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
                    let word=rollback(io,target,slot as i32);
                    proof {
                        assert(io.frame().listing.rollback.skip(first) =~= seq![release::Event::Close(close_call(target.abi(),slot as i32),word)]);
                    }
                    return Err(error);
                }
                DirectoryBuffer::Clamped(native_fdopendir::clamp(observed.unwrap()))
            }
            Target::Musl(_)=>{
                let mark=native_fcntl::request(target,slot as i32,2,1);
                let ghost opened=*io;
                let ghost before=io.slots();
                let result=io.mark(mark);
                proof {
                    traversal::unchanged_directory(&opened,io,path@,slot);
                    mark_preserves_ambient(before,slot as i32,result);
                    assert(io.frame().listing.operations.skip(start) =~=
                        seq![DirectoryCall::Open(request,path@,raw),DirectoryCall::Flag(mark,result)]);
                }
                DirectoryBuffer::Zeroed
            }
        };
        let ghost opened=*io;
        let ghost before=io.frame().listing.operations.skip(start);
        let result=io.buffer(slot,target,buffer,Ghost(scope@.context.owner),Ghost(scope@.context.marker_name));
        proof {
            traversal::unchanged_directory(&opened,io,path@,slot);
            let reply=match &result {Ok(_)=>Ok(()),Err(e)=>Err(*e)};
            assert(io.frame().listing.operations.skip(start) =~= before.push(DirectoryCall::Allocate(slot,buffer,reply)));
        }
        if let Err(_)=result {
            let word=rollback(io,target,slot as i32);
            proof {
                assert(io.frame().listing.rollback.skip(first) =~= seq![release::Event::Close(close_call(target.abi(),slot as i32),word)]);
            }
        }
        result
    }

    fn read_dir<K:ReadDirectory>(io:&mut K,target:Target,path:&[u8],scope:Ghost<ProcDirectory>)->(r:Result<K::ListingStream,i32>)
        requires old(io).frame().listing.stream is None, old(io).frame().listing.opened is None, retained_candidate(scope@), crate::staged::names_slot(path@,scope@.candidate),
        ensures final(io).returning_context()==old(io).returning_context(),
            final(io).frame().listing.opened is None, final(io).frame().listing.open_path==path@,
            dir_result(final(io).frame().listing.operations.skip(old(io).frame().listing.operations.len() as int),
                final(io).metadata().skip(old(io).metadata().len() as int),target,path@,r),
            rollback_effect(target,final(io).frame().listing.operations.skip(old(io).frame().listing.operations.len() as int),
                final(io).frame().listing.rollback.skip(old(io).frame().listing.rollback.len() as int),r),
            match r {
                Ok(stream)=>{
                    let world=stream.world();
                    &&& world.root==path@ && world.context==scope@.context && world.created is None
                    &&& traversal::bound_directory(final(io),path@,world.cursor)
                    &&& final(io).slots().contains_key(scope@.candidate)
                    &&& final(io).slots()[scope@.candidate].directory==final(io).slots()[world.cursor].directory
                    &&& final(io).frame().listing.stream==Some((world.cursor,stream.key(),stream.libc())) && !scope@.table.contains_key(world.cursor)
                    &&& native_readdir::valid(stream) && stream.descriptor()==world.cursor && stream.libc()==target
                    &&& stream.key()!=0 && reopened_slot(scope@,final(io).slots(),world.cursor)
                    &&& final(io).allocations().contains_key(stream.key()) && final(io).allocations()[stream.key()]==world.cursor
                },
                Err(_)=>final(io).frame().listing.stream is None && native_directory::descriptors(final(io).slots())==scope@.table,
            },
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

    type ListingKey=(u32,usize,Target,DescriptorTable);

    struct CursorKey { raw:Key, parent:Ghost<FileIdentity> }
    struct DirectoryEntries<K:ReadDirectory> {
        actor:Option<K>, entries:K::ListingStream, directory:Vec<u8>, slot:Ghost<u32>,
        table:Ghost<DescriptorTable>, ended:bool,
        selected:Ghost<Option<CursorKey>>, failed:Ghost<Option<Error>>,
        removals:Ghost<Seq<prepare::Removal<Error>>>,
    }

    fn finish_entries<K:ReadDirectory>(list:DirectoryEntries<K>)->(io:K)
        requires list.connected(),
        ensures io.frame().listing==(ListingContext{stream:None,..list.actor.unwrap().frame().listing}),
            io.slots()==list.actor.unwrap().slots().remove(list.cursor().0),
            io.allocations()==list.actor.unwrap().allocations().remove(list.cursor().1), io.returning_context(),
            native_directory::descriptors(io.slots())==list.cursor().3,
            returned_release(list.cursor().2,list.cursor().1,list.cursor().0 as i32,
                io.events().skip(list.actor.unwrap().events().len() as int)),
    {
        let ghost cursor=list.cursor();
        let ghost initial=list.actor.unwrap();
        let dir=list.entries.handle();
        let (_,_,_,target)=list.entries.position();
        let mut io=list.actor.unwrap();
        let report=release::drop_directory(&mut io,target,dir);
        io.finish_return(list.entries,Ghost(report));
        proof {
            let raw=report.raw;
            assert(-4095<=raw<=0 && (release::status(target,raw) is Ok || release::status(target,raw)==Err(crate::native_dirstream::EINTR)));
            assert(io.events().skip(initial.events().len() as int) =~= release::release_order(target,dir,cursor.0 as i32,raw));
        }
        io
    }

    fn open_listing<K:ReadDirectory,F:Slot>(io:&mut K,target:Target,dir:&F,owner:u32,marker:&[u8],Ghost(table):Ghost<DescriptorTable>)
        ->(r:Result<(K::ListingStream,Vec<u8>),i32>)
        requires prepare::component(marker@), old(io).frame().listing.stream is None, old(io).frame().listing.opened is None,
            table.contains_key(dir.slot()), table[dir.slot()].description==dir.description(),
        ensures final(io).returning_context()==old(io).returning_context(),
            crate::staged::names_slot(final(io).frame().listing.open_path,dir.slot()), final(io).frame().listing.opened is None,
            match r {
                Ok((cursor,spelling))=>{
                    let world=cursor.world();
                    &&& spelling@==final(io).frame().listing.open_path && world.root==spelling@
                    &&& traversal::bound_directory(final(io),spelling@,world.cursor)
                    &&& final(io).slots().contains_key(dir.slot())
                    &&& final(io).slots()[dir.slot()].directory==final(io).slots()[world.cursor].directory
                    &&& world.context==(prepare::DirectoryContext{directory:dir.identity(),owner,marker_name:marker@})
                    &&& final(io).frame().listing.stream==Some((world.cursor,cursor.key(),cursor.libc()))
                    &&& world.created is None && native_readdir::valid(cursor) && cursor.libc()==target
                    &&& cursor.key()!=0 && world.cursor<=i32::MAX && final(io).slots().contains_key(world.cursor)
                    &&& final(io).allocations().contains_key(cursor.key()) && final(io).allocations()[cursor.key()]==world.cursor
                    &&& !table.contains_key(world.cursor)
                    &&& native_directory::descriptors(final(io).slots().remove(world.cursor))==table
                },
                Err(_)=>final(io).frame().listing.stream is None && native_directory::descriptors(final(io).slots())==table,
            },
    {
        let scope=Ghost(ProcDirectory{candidate:dir.slot(),description:dir.description(),table,
            context:prepare::DirectoryContext{directory:dir.identity(),owner,marker_name:marker@}});
        include!(concat!(env!("RUST_SCRATCH"),"/entries.rs"))
    }

    fn entries<K:ReadDirectory,F:Slot>(mut io:K,target:Target,dir:&F,owner:u32,marker:&[u8],Ghost(table):Ghost<DescriptorTable>)
        ->(r:(Option<K>,Result<DirectoryEntries<K>,i32>))
        requires prepare::component(marker@), io.frame().listing.stream is None, io.frame().listing.opened is None,
            io.returning_context(), table.contains_key(dir.slot()), table[dir.slot()].description==dir.description(),
        ensures match r.1 {
            Ok(list)=>r.0 is None && list.connected() && list.failed() is None &&
                list@.context==(prepare::DirectoryContext{directory:dir.identity(),owner,marker_name:marker@}) &&
                list@.selected is None && list@.removals.len()==0 &&
                list.cursor().2==target && list.cursor().3==table,
            Err(_)=>r.0 matches Some(ready) && ready.frame().listing.stream is None &&
                ready.frame().listing.opened is None && ready.returning_context(),
        },
    {
        match open_listing(&mut io,target,dir,owner,marker,Ghost(table)) {
            Err(error)=>(Some(io),Err(error)),
            Ok((entries,directory))=>(None,Ok(DirectoryEntries {
                actor:Some(io), entries, directory, slot:Ghost(dir.slot()), table:Ghost(table), ended:false,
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
                old(self).ended ==> directory_contents(&old(self).actor.unwrap(),old(self).entries.world()).dom().is_empty(),
            ensures native_readdir::valid(final(self).entries), final(self).entries.key()==old(self).entries.key(), final(self).entries.libc()==old(self).entries.libc(), final(self).directory==old(self).directory, final(self).slot==old(self).slot,
                final(self).selected==old(self).selected, final(self).failed==old(self).failed,
                final(self).removals==old(self).removals, final(self).actor==old(self).actor, final(self).table==old(self).table,
                final(self).entries.world()==(DirectoryFacts{remaining:final(self).entries.world().remaining,..old(self).entries.world()}),
                match r {
                    Ok(None)=>directory_contents(&old(self).actor.unwrap(),old(self).entries.world()).dom().is_empty() && final(self).ended,
                    Err(e)=>final(self).ended && final(self).entries.error()==e && e!=0,
                    Ok(Some((key,name)))=>name@==key.name@ && !final(self).ended &&
                        final(self).entries.world().remaining<old(self).entries.world().remaining &&
                        visitable(&old(self).actor.unwrap(),old(self).entries.world(),key),
                },
        {
            include!(concat!(env!("RUST_SCRATCH"),"/next.rs"))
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

    enum Action {Create{write:bool, mode:u32, exclusive:bool}}
    trait Mutate:Reader<World=DirectoryFacts> {
        spec fn effects(&self)->Seq<(Seq<u8>,Action,Result<(),i32>)>;
        spec fn closed(&self)->Seq<u32>;
        spec fn marker_status(&self)->Option<(u32,Result<Stat,i32>)>;
        type Created:Slot;

        fn create(&mut self,root:&[u8],name:&[u8],write:bool,mode:u32,exclusive:bool)->(r:Result<Self::Created,i32>)
            requires root@==old(self).world().root, name@==old(self).world().context.marker_name, old(self).world().created is None,
                old(self).world().marker==prepare::Marker::Missing,
            ensures native_readdir::same_buffer(*old(self),*final(self)), final(self).effects()==old(self).effects().push((prefix(root@)+name@,Action::Create{write,mode,exclusive},match r {Ok(_)=>Ok(()),Err(e)=>Err(e)})),
                final(self).closed()==old(self).closed(),
                final(self).world()==(DirectoryFacts{marker:final(self).world().marker,created:final(self).world().created,..old(self).world()}),
                final(self).world().created==match r {Ok(file)=>Some(file.slot()),Err(_)=>None};
        fn fstat_marker(&mut self,file:&Self::Created)->(r:Result<Stat,i32>)
            requires old(self).world().created==Some(file.slot()),
            ensures native_readdir::same_buffer(*old(self),*final(self)), final(self).world().created==old(self).world().created, final(self).effects()==old(self).effects(),
                final(self).closed()==old(self).closed(), final(self).world()==old(self).world(),
                final(self).marker_status()==Some((file.slot(),r)),
                r matches Ok(stat) ==> prepare::classification(Some(marker_stat(stat)),old(self).world().context.owner)==old(self).world().marker;
        fn close_marker(&mut self,file:Self::Created)
            requires old(self).world().created==Some(file.slot()),
            ensures native_readdir::same_buffer(*old(self),*final(self)), final(self).world().created is None, final(self).effects()==old(self).effects(),
                final(self).marker_status()==old(self).marker_status(),
                final(self).closed()==old(self).closed().push(file.slot()),
                final(self).world()==(DirectoryFacts{created:None,..old(self).world()});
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
        &&& after.frame().scope==before.frame().scope && after.frame().listing==before.frame().listing
        &&& after.frame().stable==before.frame().stable && after.returning_context()==before.returning_context()
        &&& after.slots()==before.slots() && after.allocations()==before.allocations()
    }

    fn remove_at<K:ReadDirectory>(mut io:K,target:Target,path:&[u8],recursive:bool,
            Ghost(world):Ghost<DirectoryFacts>,Ghost(name):Ghost<Seq<u8>>,
            Ghost(listing):Ghost<prepare::Listing<Error>>)->(r:(K,Result<(),Error>))
        requires traversal::bound_directory(&io,world.root,world.cursor),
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
        proof { projected_child(namespace,types,base.target,world.context.marker_name,name); }
        io.focus(Ghost(focus));
        proof { traversal::focus_child(&before,&io,path@,world.cursor,name); }
        let ghost selected=io;

        let (mut io,reply)=if recursive {
            let info=native_named_entry::probe(&mut io,target,path);
            proof { traversal::same_named_scope(&selected,&io,path@); }
            traversal::run_named(io,target,path,info)
        } else {
            let reply=match native_unlink::remove_file(&mut io,target,path) {
                Ok(())=>Ok(()),
                Err(native_unlink::PathError::Native(errno))=>Err(errno),
                Err(native_unlink::PathError::InvalidInput)=>{assert(false);Err(0)},
            };
            proof { traversal::named_unlink(&selected,&io,target,path@,reply); }
            (io,reply)
        };
        proof { traversal::named_projection(&selected,&io,reply); }
        io.focus(Ghost(base));
        let answer=match reply {Ok(())=>Ok(()),Err(e)=>Err(Error::Os(e))};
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

    fn create<K:Mutate>(io:&mut K,root:&[u8],marker:&[u8])->(r:Result<prepare::MarkerFile,i32>)
        requires prepare::component(marker@), root@==old(io).world().root, old(io).world().created is None,
            marker@==old(io).world().context.marker_name, old(io).world().marker==prepare::Marker::Missing,
        ensures native_readdir::same_buffer(*old(io),*final(io)), final(io).effects()==old(io).effects().push((prefix(root@)+marker@,Action::Create{write:true,mode:0o600,exclusive:true},final(io).effects().last().2)),
            final(io).world()==(DirectoryFacts{marker:final(io).world().marker,..old(io).world()}),
            final(io).world().created is None,
            match final(io).effects().last().2 {
                Err(e)=>r==Err(e) && final(io).closed()==old(io).closed(),
                Ok(())=>final(io).marker_status() matches Some((slot,stat)) && final(io).closed()==old(io).closed().push(slot) &&
                    match (stat,r) {
                        (Ok(s),Ok(m))=>m==marker_stat(s),
                        (Err(e),Err(reported))=>reported==e, _=>false,
                    },
            },
            r matches Ok(stat) ==> final(io).world().marker==prepare::classification(Some(stat),old(io).world().context.owner),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/create.rs"))
    }

    impl<K:ReadDirectory> prepare::Entries for DirectoryEntries<K> {
        type Key=CursorKey;
        type Error=Error;
        type Cursor=ListingKey;

        closed spec fn view(&self)->prepare::Listing<Error> {
            let world=self.entries.world();
            prepare::Listing{context:world.context,marker:world.marker,contents:directory_contents(&self.actor.unwrap(),world),
                remaining:world.remaining,selected:match self.selected@ {Some(k)=>Some(k.raw.name@),None=>None},
                removals:self.removals@}
        }

        closed spec fn connected(&self)->bool {
            let world=self.entries.world();
            &&& self.actor matches Some(io)
            &&& io.returning_context() && io.frame().listing.opened is None
            &&& listing_status_scope(&io,world,self.entries.key(),self.entries.libc())
            &&& self.entries.key()!=0 && world.cursor<=i32::MAX && io.slots().contains_key(world.cursor)
            &&& io.allocations().contains_pair(self.entries.key(),world.cursor as i32)
            &&& native_directory::descriptors(io.slots().remove(world.cursor))==self.table@
            &&& native_readdir::valid(self.entries)
            &&& world.root==self.directory@
            &&& prepare::component(world.context.marker_name)
            &&& crate::staged::names_slot(world.root,self.slot@)
            &&& io.slots().contains_key(self.slot@)
            &&& io.slots()[self.slot@].directory==io.slots()[world.cursor].directory
            &&& world.created is None
            &&& self.ended && self.failed@ is None ==> directory_contents(&io,world).dom().is_empty()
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
        closed spec fn cursor(&self)->Self::Cursor {(self.entries.world().cursor,self.entries.key(),self.entries.libc(),self.table@)}

        fn inspect(&mut self,name:&[u8])->Result<Option<prepare::MarkerFile>,Error> {
            proof {descriptor_spelling_without_nul(self.directory@,self.slot@);}
            let (_,_,_,target)=self.entries.position();
            let answer=match inspect(self.actor.as_mut().unwrap(),target,&self.directory,name,
                    Ghost(self.entries.world()),Ghost(self.entries.key())) {
                Ok(marker)=>Ok(marker),Err(e)=>Err(Error::Os(e)),
            };
            proof {
                traversal::unchanged_directory(&old(self).actor.unwrap(),&self.actor.unwrap(),self.directory@,self.entries.world().cursor);
                self.failed=Ghost(answer.err());
            }
            answer
        }

        fn next(&mut self)->prepare::NextEntry<CursorKey,Error> {
            match self.read_next() {
                Err(e)=>{
                    proof {self.failed=Ghost(Some(Error::Os(e)));}
                    Err(Error::Os(e))
                }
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
            let answer=match is_directory(self.actor.as_mut().unwrap(),&self.entries,target,&key.raw) {
                Ok(directory)=>Ok(directory),Err(e)=>Err(Error::Os(e)),
            };
            proof {
                traversal::unchanged_directory(&old(self).actor.unwrap(),&self.actor.unwrap(),self.directory@,self.entries.world().cursor);
                self.failed=Ghost(answer.err());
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
                self.failed=Ghost(reply.err());
                self.selected=Ghost(None);
                self.removals=Ghost(self.removals@.push(prepare::Removal{parent:key.parent@,name,recursive,result:reply}));
            }
            reply
        }

        fn create(&mut self,name:&[u8])->Result<prepare::MarkerFile,Error> {
            let answer=match create(&mut self.entries,&self.directory,name) {
                Ok(marker)=>Ok(marker),Err(e)=>Err(Error::Os(e)),
            };
            proof {self.failed=Ghost(answer.err());}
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

    fn lock_slot<K:CandidateStatus>(kernel:&mut K,target:Target,dir:&K::File)->(r:Result<(),i32>)
        where K::File:Slot
        requires owns_candidate(old(kernel),*dir),
        ensures same_status(old(kernel),final(kernel)),
            final(kernel).flock_request().0==flock_number(target) && final(kernel).flock_request().1==dir.slot() &&
            final(kernel).flock_request().2==LOCK_EX,
            r is Ok ==> !(final(kernel).blocker() matches Some(other) && other!=dir.description()),
            r==if final(kernel).flock_request().3<0 {Err((-(final(kernel).flock_request().3 as int)) as i32)} else {Ok(())},
    {
        include!(concat!(env!("RUST_SCRATCH"),"/blocking_slot.rs"))
    }


    struct Candidate<F> {
        owner:Option<F>, held:bool,
        binding:Option<FileIdentity>,
        checks:Seq<acquire::Check<F,Error>>,
        contents:prepare::Contents,
    }

    spec fn latest<F:File>(checks:Seq<acquire::Check<F,Error>>,dir:F)->acquire::Directory
        decreases checks.len(),
    {
        if checks.len()==0 {acquire::Directory{identity:dir.identity(),uid:0,mode:0}} else {
            match checks.last() {
                acquire::Check::Status(h,Ok(status)) if h==dir => status,
                _ => latest(checks.drop_last(),dir),
            }
        }
    }

    struct NativeScratch<K:Linux,M,C,R> {
        path:ScratchPath<K>, mkdir:M, cwd:Cwd<C>, listing:Option<R>, target:Target,
        cursor:Ghost<Option<ListingKey>>,
        anchor:Ghost<Option<(Seq<u8>,Result<(),Reason<i32>>)>>,
        candidate:Ghost<Candidate<K::File>>,
    }

    impl<K:CandidateStatus,M:MakeDirectory,C:CwdKernel,R:ReadDirectory> acquire::Acquire
        for NativeScratch<K,M,C,R> where K::File:Slot {
        type Error=Error;
        type Handle=K::File;
        type Listing=DirectoryEntries<R>;

        closed spec fn anchored(&self)->bool {
            self.anchor@ matches Some((_,Ok(())))
        }
        closed spec fn consistent(&self)->bool {
            &&& self.candidate@.owner matches Some(f) ==> self.anchored() && !self.path.0@.contains(0u8) &&
                owns_candidate(&self.path.1,f)
            &&& match self.listing {
                Some(io)=>self.cursor@ is None && io.frame().listing.opened is None &&
                    io.frame().listing.stream is None && io.returning_context(),
                None=>self.cursor@ matches Some((_,_,target,table)) && target==self.target && table==descriptor_view(&self.path.1),
            }
            &&& C::libc()==self.target
            &&& self.cwd.first_capture()
            &&& match self.anchor@ {
                Some((input,r))=>public::anchored(input,self.cwd.observations(),self.path.0,r),
                None=>self.cwd.observations().len()==0,
            }
        }
        closed spec fn fresh(&self)->bool { self.anchor@ is None && self.cwd.unused() && self.cwd.observations().len()==0 }
        closed spec fn descriptors(&self)->DescriptorTable { descriptor_view(&self.path.1) }
        closed spec fn slot(h:K::File)->u32 { h.slot() }
        closed spec fn description(h:K::File)->int { h.description() }
        closed spec fn spelling(&self)->Seq<u8> { self.path.0@ }
        closed spec fn original(&self)->Seq<u8> {
            match self.anchor@ {Some((s,_))=>s,None=>self.path.0@}
        }
        closed spec fn observed(&self,dir:K::File)->acquire::Directory {
            acquire::Directory{identity:dir.identity(),..latest(self.candidate@.checks,dir)}
        }
        closed spec fn admission(&self)->Seq<acquire::Check<K::File,Error>> {self.candidate@.checks}
        closed spec fn locked(&self)->Option<K::File> {
            if self.candidate@.held {self.candidate@.owner} else {None}
        }
        closed spec fn candidate(&self)->Option<K::File> {self.candidate@.owner}
        closed spec fn listing_cursor(&self)->Option<ListingKey> {self.cursor@}
        closed spec fn binding(&self)->Option<FileIdentity> {self.candidate@.binding}
        closed spec fn initial_contents(&self,dir:K::File)->prepare::Contents {self.candidate@.contents}
        closed spec fn attempts(&self)->nat {self.mkdir.attempts()}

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

        fn open(&mut self)->Result<Option<K::File>,Error> {
            let result=ScratchPath::open(&mut self.path,&mut self.mkdir,self.target);
            proof {
                self.candidate=Ghost(Candidate{owner:match &result {Ok(h)=>*h,Err(_)=>None},
                    held:false,binding:None,..self.candidate@});
            }
            result
        }

        fn discard(&mut self,dir:K::File) {
            ScratchPath::discard(&mut self.path,dir);
            proof {self.candidate=Ghost(Candidate{owner:None,held:false,..self.candidate@});}
        }

        fn metadata(&mut self,dir:&K::File)->Result<acquire::Directory,Error> {
            let (sample,receipt)=metadata(&mut self.path.1,self.target,dir);
            let result=match sample {Ok(status)=>Ok(status),Err(e)=>Err(Error::Os(e))};
            proof {
                assert(native_fd_status::observed(self.target,old(self).path.1.linked(),dir.slot() as i32,receipt@.1,receipt@.0));
                assert(match (sampled_directory(receipt@.0),result) {
                    (Ok(expected),Ok(actual))=>expected==actual,
                    (Err(expected),Err(Error::Os(actual)))=>expected==actual,
                    _=>false,
                });
                self.candidate=Ghost(Candidate{checks:self.admission().push(acquire::Check::Status(*dir,result)),..self.candidate@});
            }
            result
        }

        fn lock(&mut self,dir:&K::File)->Result<(),Error> {
            let raw=include!(concat!(env!("RUST_SCRATCH"),"/acquire_lock.rs"));
            let result=match raw {Ok(())=>Ok(()),Err(e)=>Err(Error::Os(e))};
            proof {
                let request=self.path.1.flock_request();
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
                assert(binding_observed(&old(self).listing.unwrap(),&self.listing.unwrap(),self.target,self.path.0@,result));
                if let Ok(binding)=result {self.candidate=Ghost(Candidate{binding,..self.candidate@});}
            }
            match result {Ok(binding)=>Ok(binding),Err(e)=>Err(Error::Os(e))}
        }

        fn entries(&mut self,dir:&K::File,owner:u32,marker:&[u8])->Result<DirectoryEntries<R>,Error> {
            let actor=self.listing.take().unwrap();
            let (idle,result)=entries(actor,self.target,dir,owner,marker,Ghost(descriptor_view(&self.path.1)));
            self.listing=idle;
            match result {
                Err(error)=>Err(Error::Os(error)),
                Ok(list)=>{
                    proof {
                        self.cursor=Ghost(Some(list.cursor()));
                        self.candidate=Ghost(Candidate{contents:list@.contents,..self.candidate@});
                    }
                    Ok(list)
                }
            }
        }

        fn finish_entries(&mut self,list:DirectoryEntries<R>) {
            include!(concat!(env!("RUST_SCRATCH"),"/finish_entries.rs"));
            proof { self.cursor=Ghost(None); }
        }

    }

    impl<K:CandidateStatus,M:MakeDirectory,C:CwdKernel,R:ReadDirectory> super::public::Location
        for NativeScratch<K,M,C,R> where K::File:Slot {
        fn export(&self)->(r:Vec<u8>) { self.path.0.clone() }
    }

    impl<K:CandidateStatus,M:MakeDirectory,C:CwdKernel,R:ReadDirectory>
        NativeScratch<K,M,C,R> where K::File:Slot {
        fn acquire_with_marker<U:Credentials>(&mut self,uid:&U,marker:&[u8])
            ->(r:Result<ScratchDirectory<K::File>,ScratchAcquireError<Error>>)
            requires old(self).consistent(), old(self).fresh(), old(self).candidate() is None, old(self).listing_cursor() is None,
            ensures final(self).consistent(), final(self).original()==old(self).path.0@, final(self).listing_cursor() is None,
                acquire::retained::<Self>(old(self).descriptors(),final(self).descriptors(),final(self).candidate()),
                match r {
                    Ok(dir)=>dir.path@==final(self).spelling() && dir.lease is Some &&
                        dir.lease==final(self).candidate() && dir.lease==final(self).locked(),
                    Err(error)=>error.path@==final(self).spelling() && final(self).candidate() is None,
                },
                !prepare::component(marker@) ==> *final(self)==*old(self),
        {
            let mut receipt=Ghost(None);
            let mut observed=Ghost(None);
            ScratchDirectory::acquire_with_marker(self,uid,&mut receipt,&mut observed,marker)
        }

        fn acquire<U:Credentials>(&mut self,uid:&U)
            ->(r:Result<ScratchDirectory<K::File>,ScratchAcquireError<Error>>)
            requires old(self).consistent(), old(self).fresh(), old(self).candidate() is None, old(self).listing_cursor() is None,
            ensures final(self).consistent(), final(self).original()==old(self).path.0@, final(self).listing_cursor() is None,
                acquire::retained::<Self>(old(self).descriptors(),final(self).descriptors(),final(self).candidate()),
                match r {
                    Ok(dir)=>dir.path@==final(self).spelling() && dir.lease is Some &&
                        dir.lease==final(self).candidate() && dir.lease==final(self).locked(),
                    Err(error)=>error.path@==final(self).spelling() && final(self).candidate() is None,
                },
        {
            let mut receipt=Ghost(None);
            let mut observed=Ghost(None);
            ScratchDirectory::acquire(self,uid,&mut receipt,&mut observed)
        }
    }
}
