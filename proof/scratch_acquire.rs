//! Native scratch requests and their ordinary Linux replies.

use super::*;
pub(super) use crate::native_metadata::{Stat, file_identity};
use crate::public_files::{Utf8, descriptor_path};
use crate::{acquire, prepare};

verus! {
    const ENOENT:i32 = include!(concat!(env!("RUST_SCRATCH"),"/ENOENT.rs"));
    const EEXIST:i32 = include!(concat!(env!("RUST_SCRATCH"),"/EEXIST.rs"));
    use super::public::ScratchPath;

    type Creation = (Seq<u8>,u32,Result<(),i32>);
    pub(in crate::scratch_lease) trait MakeDirectory: Linux {
        spec fn request(&self) -> Creation;
        fn mkdir(&mut self,path:&[u8],mode:u32)->(r:Result<(),i32>)
            ensures final(self).request()==(path@,mode,r), final(self).table()==old(self).table(),
                final(self).closes()==old(self).closes(), final(self).last_open()==old(self).last_open();
    }

    fn mkdir<K:MakeDirectory>(kernel:&mut K,path:&[u8],mode:u32,created:&mut Ghost<Creation>)->(r:Result<(),i32>)
        ensures final(created)@==(path@,mode,r), final(kernel).table()==old(kernel).table(),
            final(kernel).closes()==old(kernel).closes(), final(kernel).last_open()==old(kernel).last_open(),
    {
        let result=kernel.mkdir(path,mode);
        proof { *created=Ghost(kernel.request()); }
        result
    }

    // mkdir and open observe the same stored path and descriptor table.
    impl<K:MakeDirectory> ScratchPath<K> {
        fn open(&mut self,created:&mut Ghost<Creation>)->(r:Result<Option<K::File>,i32>)
            ensures final(self).0@==old(self).0@,
                final(created)@.0==old(self).0@, final(created)@.1==0o700,
                final(self).1.closes()==old(self).1.closes(),
                match final(created)@.2 {
                    Err(e) if e!=EEXIST => r==Err(e) && final(self).1.table()==old(self).1.table() &&
                        final(self).1.last_open()==old(self).1.last_open(),
                    _ => {
                        let last=final(self).1.last_open();
                        &&& last.base is None && last.path==old(self).0@ && last.mode==0
                        &&& last.flags == (OFlags::RDONLY|OFlags::DIRECTORY|OFlags::NOFOLLOW|OFlags::CLOEXEC|OFlags::LARGEFILE)
                        &&& match (last.answer,r) {
                            (Ok((slot,ofd,inode)),Ok(Some(f))) => f.slot()==slot && f.description()==ofd && f.identity()==inode &&
                                fresh(old(self).1.table(),f) && final(self).1.table()==old(self).1.table().insert(slot,
                                    Descriptor{description:ofd,close_on_exec:true}),
                            (Err(e),Ok(None)) => e==ENOENT && final(self).1.table()==old(self).1.table(),
                            (Err(e),Err(reported)) => reported==e && e!=ENOENT && e!=EINTR && final(self).1.table()==old(self).1.table(),
                            _ => false,
                        }
                    }
                },
        {
            include!(concat!(env!("RUST_SCRATCH"),"/acquire_open.rs"))
        }

        fn discard(&mut self,dir:K::File)
            where K::File:Slot
            requires old(self).1.table().contains_key(dir.slot()), old(self).1.table()[dir.slot()].description==dir.description(),
            ensures final(self).0@==old(self).0@, final(self).1.table()==old(self).1.table().remove(dir.slot()),
                final(self).1.closes()==old(self).1.closes().push(dir.slot()),
        {
            include!(concat!(env!("RUST_SCRATCH"),"/discard.rs"));
        }
    }

    fn close_candidate<K:Linux>(io:&mut K,candidate:K::File)
        where K::File:Slot
        requires old(io).table().contains_key(candidate.slot()), old(io).table()[candidate.slot()].description==candidate.description(),
        ensures final(io).table()==old(io).table().remove(candidate.slot()), final(io).closes()==old(io).closes().push(candidate.slot()),
    {
        close_slot(io,candidate.raw() as u32);
    }
    pub(in crate::scratch_lease) enum Location {
        Fd(u32),
        Path(Seq<u8>),
        Entry(Seq<u8>,Seq<u8>),
    }
    pub(in crate::scratch_lease) trait PathStatus {
        spec fn sampled(&self)->(Location,Result<Stat,i32>);
        fn lstat(&mut self,path:&[u8])->(r:Result<Stat,i32>)
            ensures final(self).sampled()==(Location::Path(path@),r);
    }
    trait Status:PathStatus {
        fn fstat<F:File>(&mut self, dir:&F)->(r:Result<Stat,i32>)
            ensures final(self).sampled()==(Location::Fd(dir.slot()),r),
                r matches Ok(s) ==> (s.dev,s.ino)==dir.identity();
        fn lstat_entry(&mut self,root:&[u8],name:&[u8])->(r:Result<Stat,i32>)
            ensures final(self).sampled()==(Location::Entry(root@,name@),r);
    }
    fn metadata<K:Status,F:File>(io:&mut K, dir:&F)->(r:Result<acquire::Directory,i32>)
        ensures final(io).sampled().0==Location::Fd(dir.slot()), match (final(io).sampled().1,r) {
            (Ok(s),Ok(d)) => d.identity==(s.dev,s.ino) && d.identity==dir.identity() && d.uid==s.uid && d.mode==s.mode,
            (Err(e),Err(reported)) => reported==e, _=>false,
        },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/metadata.rs"))
    }
    fn binding<K:Status>(io:&mut K,path:&[u8])->(r:Result<Option<FileIdentity>,i32>)
        ensures final(io).sampled().0==Location::Path(path@), r==match final(io).sampled().1 {
            Ok(s)=>Ok(Some((s.dev,s.ino))),Err(e) if e==ENOENT=>Ok(None),Err(e)=>Err(e),
        },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/binding.rs"))
    }
    fn blocking<F:File>(file:&mut F)->(r:Result<(),i32>)
        requires old(file).observation() is Ready, !old(file).locked(),
        ensures final(file).identity()==old(file).identity(), final(file).description()==old(file).description(),
            r is Ok <==> final(file).locked(), r matches Err(e) ==> e==final(file).errno(),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/blocking.rs"))
    }
    fn lock<F:File>(dir:&mut F)->(r:Result<(),i32>)
        requires old(dir).observation() is Ready, !old(dir).locked(),
        ensures final(dir).identity()==old(dir).identity(), final(dir).description()==old(dir).description(),
            r is Ok <==> final(dir).locked(), r matches Err(e) ==> e==final(dir).errno(),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/acquire_lock.rs"))
    }

    fn marker_file(info:Stat)->(m:prepare::MarkerFile)
        ensures m.regular==(info.mode & 0o170000 == 0o100000) && m.uid==info.uid && m.links==info.links && m.size==info.size,
    {
        include!(concat!(env!("RUST_SCRATCH"),"/marker_file.rs"))
    }
    fn inspect<K:Status>(io:&mut K,root:&[u8],name:&[u8])->(r:Result<Option<prepare::MarkerFile>,i32>)
        requires prepare::component(name@),
        ensures final(io).sampled().0==Location::Entry(root@,name@), match (final(io).sampled().1,r) {
            (Ok(s),Ok(Some(m))) => m.regular == (s.mode & 0o170000 == 0o100000) && m.uid==s.uid && m.links==s.links && m.size==s.size,
            (Err(e),Ok(None))=>e==ENOENT, (Err(e),Err(reported))=>reported==e && e!=ENOENT, _=>false,
        },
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
    trait Stream {
        spec fn root(&self)->Seq<u8>;
        spec fn sample(&self)->Option<Result<Key,i32>>;
        fn next(&mut self)->(r:Option<Result<Key,i32>>)
            ensures final(self).root()==old(self).root(), final(self).sample()==r,
                r matches Some(Ok(key)) ==> key.root@==old(self).root() && prepare::component(key.name@);
    }
    trait ReadDirectory:Utf8 {
        type Stream:Stream;
        spec fn request(&self)->(Seq<u8>,Result<(),i32>);
        fn read_dir(&mut self,path:&[u8])->(r:Result<Self::Stream,i32>)
            ensures final(self).request()==(path@,match r {Ok(_)=>Ok(()),Err(e)=>Err(e)}),
                r matches Ok(stream) ==> stream.root()==path@;
    }
    struct DirectoryEntries<S> {entries:S,directory:Vec<u8>}
    fn entries<K:ReadDirectory,F:Slot>(io:&mut K,dir:&F)->(r:Result<DirectoryEntries<K::Stream>,i32>)
        ensures crate::staged::names_slot(final(io).request().0,dir.slot()),
            match r {
                Ok(list)=>final(io).request().1==Ok(()) && list.directory@==final(io).request().0 && list.entries.root()==list.directory@,
                Err(e)=> final(io).request().1==Err(e),
            },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/entries.rs"))
    }
    fn transpose(sample:Option<Result<Key,i32>>)->(r:Result<Option<Key>,i32>)
        ensures r==match sample {Some(Ok(k))=>Ok(Some(k)),Some(Err(e))=>Err(e),None=>Ok(None)},
    {
        include!(concat!(env!("RUST_SCRATCH"),"/transpose.rs"))
    }
    impl<S:Stream> DirectoryEntries<S> {
        fn next(&mut self)->(r:prepare::NextEntry<Key,i32>)
            requires old(self).entries.root()==old(self).directory@,
            ensures final(self).directory@==old(self).directory@ && final(self).entries.root()==old(self).entries.root(),
                match(final(self).entries.sample(),r) {
                    (None,Ok(None))=>true, (Some(Err(e)),Err(returned))=>returned==e,
                    (Some(Ok(k)),Ok(Some((key,name))))=>key==k && name@==k.name@ && prepare::component(name@) && key.root@==old(self).directory@,
                    _=>false,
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
    fn file_type<K:Status>(io:&mut K,entry:&Key)->(r:Result<u32,i32>)
        requires prepare::component(entry.name@),
        ensures if known(entry.dtype) {*final(io)==*old(io) && r is Ok &&
                (r->Ok_0 & 0o170000 == 0o040000) == (entry.dtype==DT_DIR)}
            else { final(io).sampled().0==Location::Entry(entry.root@,entry.name@) && r==match final(io).sampled().1 {
                Ok(s)=>Ok(s.mode),Err(e)=>Err(e)
            }},
    {
        proof {
            assert(S_IFDIR & 0o170000u32 == 0o040000u32) by(compute);
            assert((S_IFREG & 0o170000u32 != 0o040000u32) && (S_IFLNK & 0o170000u32 != 0o040000u32)
                && (S_IFIFO & 0o170000u32 != 0o040000u32) && (S_IFSOCK & 0o170000u32 != 0o040000u32)
                && (S_IFBLK & 0o170000u32 != 0o040000u32) && (S_IFCHR & 0o170000u32 != 0o040000u32)) by(compute);
        }
        include!(concat!(env!("RUST_SCRATCH"),"/file_type.rs"))
    }
    fn is_directory<K:Status>(io:&mut K,entry:&Key)->(r:Result<bool,i32>)
        requires prepare::component(entry.name@),
        ensures if known(entry.dtype) {r==Ok(entry.dtype==DT_DIR) && *final(io)==*old(io)}
            else { final(io).sampled().0==Location::Entry(entry.root@,entry.name@) && r==match final(io).sampled().1 {
                Ok(s)=>Ok(s.mode & 0o170000 == 0o040000),Err(e)=>Err(e)
            }},
    {
        include!(concat!(env!("RUST_SCRATCH"),"/is_directory.rs"))
    }
    enum Action {Unlink, RemoveTree, Create{write:bool, mode:u32, exclusive:bool}}
    trait Mutate {
        spec fn effects(&self)->Seq<(Seq<u8>,Seq<u8>,Action,Result<(),i32>)>;
        type Created:File;
        spec fn created_slot(&self)->u32;
        spec fn root(&self)->Seq<u8>;
        spec fn contents(&self)->prepare::Contents;
        fn unlink(&mut self,root:&[u8],name:&[u8])->(r:Result<(),i32>)
            requires root@==old(self).root(), old(self).contents().contains_key(name@), !old(self).contents()[name@].directory,
            ensures final(self).effects()==old(self).effects().push((root@,name@,Action::Unlink,r)),
                final(self).contents()==old(self).contents().remove(name@) || (r is Err && final(self).contents()==old(self).contents());
        fn remove_tree(&mut self,root:&[u8],name:&[u8])->(r:Result<(),i32>)
            requires root@==old(self).root(), old(self).contents().contains_key(name@), old(self).contents()[name@].directory,
            ensures final(self).effects()==old(self).effects().push((root@,name@,Action::RemoveTree,r)),
                final(self).contents().remove(name@)==old(self).contents().remove(name@),
                final(self).contents().contains_key(name@) ==> r is Err && final(self).contents()[name@].directory &&
                    final(self).contents()[name@].descendants.subset_of(old(self).contents()[name@].descendants);
        fn create(&mut self,root:&[u8],name:&[u8],write:bool,mode:u32,exclusive:bool)->(r:Result<Self::Created,i32>)
            ensures final(self).effects()==old(self).effects().push((root@,name@,Action::Create{write,mode,exclusive},match r {Ok(_)=>Ok(()),Err(e)=>Err(e)})),
                r matches Ok(file) ==> final(self).created_slot()==file.slot();
    }
    fn remove<K:Mutate>(io:&mut K,entry:Key,recursive:bool,handle:Ghost<Owner>,listing:Ghost<prepare::Listing<i32>>)->(r:Result<(),i32>)
        requires crate::staged::names_slot(entry.root@,handle@.slot), listing@.contents==old(io).contents(),
            prepare::allowed(listing@,handle@.inode,entry.name@,recursive), prepare::component(entry.name@), entry.root@==old(io).root(),
            old(io).contents().contains_key(entry.name@), old(io).contents()[entry.name@].directory==recursive,
        ensures final(io).effects()==old(io).effects().push((entry.root@,entry.name@,if recursive {Action::RemoveTree} else {Action::Unlink},r)),
            old(io).contents()==final(io).contents().insert(entry.name@,old(io).contents()[entry.name@]),
            ({
                let event=prepare::Removal{parent:handle@.inode,name:entry.name@,recursive,result:r};
                let after=prepare::Listing{contents:final(io).contents(),selected:None,removals:listing@.removals.push(event),..listing@};
                prepare::removed(listing@,after,handle@.inode,entry.name@,recursive,r)
            }),
    {
        let result=include!(concat!(env!("RUST_SCRATCH"),"/remove.rs"));
        proof {
            let before=old(io).contents();
            let now=io.contents();
            let name=entry.name@;
            assert(before.remove(name) =~= now.remove(name));
            assert forall|k:Seq<u8>| before.contains_key(k) <==> #[trigger] now.insert(name,before[name]).contains_key(k) by {
                if k!=name {assert(before.remove(name).contains_key(k) == now.remove(name).contains_key(k));}
            }
            assert forall|k:Seq<u8>| before.contains_key(k) implies before[k] == #[trigger] now.insert(name,before[name])[k] by {
                if k!=name {assert(before.remove(name)[k] == now.remove(name)[k]);}
            }
            assert(before =~= now.insert(name,before[name]));
        }
        result
    }
    fn create<K:Mutate,S:Status>(io:&mut K,stat:&mut S,root:&[u8],marker:&[u8])->(r:Result<prepare::MarkerFile,i32>)
        requires prepare::component(marker@),
        ensures final(io).effects()==old(io).effects().push((root@,marker@,Action::Create{write:true,mode:0o600,exclusive:true},final(io).effects().last().3)),
            match final(io).effects().last().3 {
                Err(e)=>r==Err(e) && *final(stat)==*old(stat),
                Ok(())=>final(stat).sampled().0==Location::Fd(final(io).created_slot()) && match (final(stat).sampled().1,r) {
                    (Ok(s),Ok(m))=>m.regular==(s.mode & 0o170000 == 0o100000) && m.uid==s.uid && m.links==s.links && m.size==s.size,
                    (Err(e),Err(reported))=>reported==e, _=>false,
                },
            },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/create.rs"))
    }
}

#[path = "scratch_remove.rs"]
pub(super) mod removal;
