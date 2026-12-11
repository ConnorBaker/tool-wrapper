//! Native scratch requests and their ordinary Linux replies.

use super::*;
pub(super) use crate::native_metadata::{Stat, file_identity};
use crate::public_files::{Utf8, descriptor_path};
use crate::{
    acquire,
    native_commit::Abi,
    native_fcntl::{self, Target},
    native_mkdir, prepare,
};
use native_mkdir::Error;

verus! {
    const ENOENT:i32 = include!(concat!(env!("RUST_SCRATCH"),"/ENOENT.rs"));
    pub(in crate::scratch_lease) const EEXIST:i32 = include!(concat!(env!("RUST_SCRATCH"),"/EEXIST.rs"));
    use super::public::ScratchPath;

    pub(in crate::scratch_lease) trait MakeDirectory: native_mkdir::Kernel + Sized {
        spec fn attempts(&self)->nat;

        proof fn progress(before:Self,after:Self)
            requires after.history().drop_last()==before.history(), after.history().len()==before.history().len()+1,
                after.history().last().2==0 || after.history().last().2==-(EEXIST as int),
            ensures after.attempts()<before.attempts();

    }

    spec fn created<M:MakeDirectory>(after:M,path:Seq<u8>)->Result<(),Error> {
        if path.contains(0) {Err(Error::InvalidPath)} else {native_mkdir::result(after.history().last().2)}
    }

    fn mkdir<M:MakeDirectory>(maker:&mut M,target:Target,path:&[u8],mode:u32)->(r:Result<(),Error>)
        ensures r==created(*final(maker),path@),
            (r is Ok || r==Err(Error::Os(EEXIST))) ==> final(maker).attempts()<old(maker).attempts(),
            if path@.contains(0) { *final(maker)==*old(maker) } else {
                final(maker).history()==old(maker).history().push((native_mkdir::arguments(target.abi(),mode),path@,final(maker).history().last().2))
            },
    {
        let result=native_mkdir::create(maker,target,path,mode);
        proof {
            if !path@.contains(0) {
                assert(maker.history().drop_last() =~= old(maker).history());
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
                    final(maker).history()==old(maker).history().push((native_mkdir::arguments(target.abi(),0o700),old(self).0@,final(maker).history().last().2))
                },
                match created(*final(maker),old(self).0@) {
                    Err(e) if e!=Error::Os(EEXIST) => r==Err(e) && final(self).1.table()==old(self).1.table() &&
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
                            (Err(e),Err(Error::Os(reported))) => reported==e && e!=ENOENT && e!=EINTR && final(self).1.table()==old(self).1.table(),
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
            ensures final(self).0==old(self).0, final(self).1.table()==old(self).1.table().remove(dir.slot()),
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

    struct DirectoryFacts {
        root:Seq<u8>, context:prepare::DirectoryContext,
        marker:prepare::Marker, contents:prepare::Contents, remaining:nat, created:Option<u32>, cursor:u32,
    }
    trait DirectoryState {
        spec fn facts(&self)->DirectoryFacts;
    }
    trait EntryStatus: DirectoryState {
        spec fn sample(&self)->(Location,Result<Stat,i32>);
        fn lstat_entry(&mut self,root:&[u8],name:&[u8])->(r:Result<Stat,i32>)
            requires root@==old(self).facts().root, prepare::component(name@),
            ensures final(self).sample()==(Location::Entry(root@,name@),r), final(self).facts()==old(self).facts(),
                name@==old(self).facts().context.marker_name ==> match r {
                    Ok(stat)=>prepare::classification(Some(marker_stat(stat)),old(self).facts().context.owner)==old(self).facts().marker,
                    Err(e) if e==ENOENT=>old(self).facts().marker==prepare::Marker::Missing,
                    _=>true,
                },
                r matches Ok(stat) ==> (name@!=old(self).facts().context.marker_name && old(self).facts().contents.contains_key(name@)) ==>
                    (stat.mode & 0o170000==0o040000)==old(self).facts().contents[name@].directory;
    }
    spec fn marker_stat(info:Stat)->prepare::MarkerFile {
        prepare::MarkerFile{regular:info.mode & 0o170000 == 0o100000,uid:info.uid,links:info.links,size:info.size}
    }

    fn marker_file(info:Stat)->(m:prepare::MarkerFile)
        ensures m.regular==(info.mode & 0o170000 == 0o100000) && m.uid==info.uid && m.links==info.links && m.size==info.size,
    {
        include!(concat!(env!("RUST_SCRATCH"),"/marker_file.rs"))
    }
    fn inspect<K:EntryStatus>(io:&mut K,root:&[u8],name:&[u8])->(r:Result<Option<prepare::MarkerFile>,i32>)
        requires prepare::component(name@), root@==old(io).facts().root, name@==old(io).facts().context.marker_name,
        ensures final(io).sample().0==Location::Entry(root@,name@), final(io).facts()==old(io).facts(),
            match (final(io).sample().1,r) {
                (Ok(s),Ok(Some(m))) => m==marker_stat(s),
                (Err(e),Ok(None))=>e==ENOENT, (Err(e),Err(reported))=>reported==e && e!=ENOENT, _=>false,
            },
            r matches Ok(m) ==> prepare::classification(m,old(io).facts().context.owner)==old(io).facts().marker,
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
    trait Stream: DirectoryState {
        spec fn yielded(&self)->Option<Result<Key,i32>>;
        fn next(&mut self)->(r:Option<Result<Key,i32>>)
            ensures final(self).facts()==(DirectoryFacts{remaining:final(self).facts().remaining,..old(self).facts()}),
                final(self).yielded()==r, match r {
                    None=>old(self).facts().contents.dom().is_empty(),
                    Some(Ok(key))=>{
                        let world=old(self).facts();
                        &&& final(self).facts().remaining<world.remaining
                        &&& key.root@==world.root && prepare::component(key.name@)
                        &&& if key.name@==world.context.marker_name {world.marker!=prepare::Marker::Missing} else {
                            world.contents.contains_key(key.name@) &&
                            (known(key.dtype) ==> (key.dtype==DT_DIR)==world.contents[key.name@].directory)
                        }
                    },
                    Some(Err(_))=>true,
                };
    }

    struct ProcDirectory {
        candidate:u32, context:prepare::DirectoryContext, table:DescriptorTable,
    }

    trait ReadDirectory: Utf8 {
        type Stream:Stream+EntryStatus+Mutate;
        spec fn request(&self)->(Seq<u8>,Result<(),i32>);
        spec fn stream(&self)->Option<u32>;
        spec fn retired(&self)->Seq<u32>;

        fn opendir(&mut self,path:&[u8],Ghost(scope):Ghost<ProcDirectory>)->(r:Result<Self::Stream,i32>)
            requires old(self).stream() is None, scope.table.contains_key(scope.candidate),
                crate::staged::names_slot(path@,scope.candidate),
            ensures final(self).request()==(path@,match r {Ok(_)=>Ok(()),Err(e)=>Err(e)}),
                final(self).retired()==old(self).retired(),
                match r {
                    Ok(stream)=>{
                        let world=stream.facts();
                        &&& world.root==path@ && world.context==scope.context && world.created is None
                        &&& final(self).stream()==Some(world.cursor) && !scope.table.contains_key(world.cursor)
                    },
                    Err(_)=>final(self).stream() is None,
                };

        // The returning branch of Rust's DirStream destructor admits zero or
        // EINTR. Native error and panic classification is shared with the
        // recursive directory-stream proof.
        fn closedir_returning(&mut self,stream:Self::Stream)->(reply:(i32,i32))
            requires old(self).stream()==Some(stream.facts().cursor),
            ensures final(self).stream() is None, final(self).retired()==old(self).retired().push(stream.facts().cursor),
                reply.0==0 || reply.1==crate::native_dirstream::EINTR;
    }

    fn read_dir<K:ReadDirectory>(io:&mut K,path:&[u8],scope:Ghost<ProcDirectory>)->(r:Result<K::Stream,i32>)
        requires old(io).stream() is None, scope@.table.contains_key(scope@.candidate),
            crate::staged::names_slot(path@,scope@.candidate),
        ensures final(io).request()==(path@,match r {Ok(_)=>Ok(()),Err(e)=>Err(e)}),
            final(io).retired()==old(io).retired(),
            match r {
                Ok(stream)=>{
                    let world=stream.facts();
                    &&& world.root==path@ && world.context==scope@.context && world.created is None
                    &&& final(io).stream()==Some(world.cursor) && !scope@.table.contains_key(world.cursor)
                },
                Err(_)=>final(io).stream() is None,
            },
    {
        include!(concat!(env!("RUST_SCRATCH"),"/std_read_dir.rs"))
    }

    fn finish_entries<K:ReadDirectory>(io:&mut K,list:DirectoryEntries<K::Stream>)
        requires old(io).stream()==Some(list.cursor()),
        ensures final(io).stream() is None, final(io).retired()==old(io).retired().push(list.cursor()),
    {
        let (raw,errno)=io.closedir_returning(list.entries);
        let continues=crate::native_dirstream::close_continues(raw,errno);
        assert(continues);
    }

    struct CursorKey { raw:Key, parent:Ghost<FileIdentity> }
    struct DirectoryEntries<S> {
        entries:S, directory:Vec<u8>, slot:Ghost<u32>,
        selected:Ghost<Option<CursorKey>>, failed:Ghost<Option<Error>>,
        removals:Ghost<Seq<prepare::Removal<Error>>>,
    }

    fn entries<K:ReadDirectory,F:Slot>(io:&mut K,dir:&F,owner:u32,marker:&[u8],Ghost(table):Ghost<DescriptorTable>)
        ->(r:Result<DirectoryEntries<K::Stream>,i32>)
        requires prepare::component(marker@), old(io).stream() is None, table.contains_key(dir.slot()),
        ensures crate::staged::names_slot(final(io).request().0,dir.slot()),
            final(io).retired()==old(io).retired(),
            final(io).stream()==match r {Ok(list)=>Some(list.cursor()),Err(_)=>None},
            match r {
                Ok(list)=>final(io).request().1==Ok(()) && !table.contains_key(list.cursor()) && list.connected() && list.failed() is None &&
                    list@.context.directory==dir.identity() && list@.context.owner==owner &&
                    list@.context.marker_name==marker@ && list@.selected is None && list@.removals.len()==0,
                Err(e)=>final(io).request().1==Err(e),
            },
    {
        let scope=Ghost(ProcDirectory{candidate:dir.slot(),table,
            context:prepare::DirectoryContext{directory:dir.identity(),owner,marker_name:marker@}});
        let slot=Ghost(dir.slot());
        let selected=Ghost(None);
        let failed=Ghost(None);
        let removals=Ghost(Seq::empty());
        include!(concat!(env!("RUST_SCRATCH"),"/entries.rs"))
    }
    fn transpose(sample:Option<Result<Key,i32>>)->(r:Result<Option<Key>,i32>)
        ensures r==match sample {Some(Ok(k))=>Ok(Some(k)),Some(Err(e))=>Err(e),None=>Ok(None)},
    {
        include!(concat!(env!("RUST_SCRATCH"),"/transpose.rs"))
    }
    impl<S:Stream> DirectoryEntries<S> {
        fn read_next(&mut self)->(r:prepare::NextEntry<Key,i32>)
            requires old(self).entries.facts().root==old(self).directory@,
            ensures final(self).directory==old(self).directory, final(self).slot==old(self).slot,
                final(self).selected==old(self).selected, final(self).failed==old(self).failed,
                final(self).removals==old(self).removals,
                final(self).entries.facts()==(DirectoryFacts{remaining:final(self).entries.facts().remaining,..old(self).entries.facts()}),
                match(final(self).entries.yielded(),r) {
                    (None,Ok(None))=>old(self).entries.facts().contents.dom().is_empty(),
                    (Some(Err(e)),Err(returned))=>returned==e,
                    (Some(Ok(k)),Ok(Some((key,name))))=>{
                        let world=old(self).entries.facts();
                        &&& key==k && name@==k.name@ && prepare::component(name@) && key.root@==old(self).directory@
                        &&& final(self).entries.facts().remaining<world.remaining
                        &&& if name@==world.context.marker_name {world.marker!=prepare::Marker::Missing} else {
                            world.contents.contains_key(name@) &&
                            (known(key.dtype) ==> (key.dtype==DT_DIR)==world.contents[name@].directory)
                        }
                    },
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
    fn file_type<K:EntryStatus>(io:&mut K,entry:&Key)->(r:Result<u32,i32>)
        requires prepare::component(entry.name@), entry.root@==old(io).facts().root,
        ensures if known(entry.dtype) {*final(io)==*old(io) && r is Ok &&
                (r->Ok_0 & 0o170000 == 0o040000) == (entry.dtype==DT_DIR)}
            else { final(io).facts()==old(io).facts() && final(io).sample().0==Location::Entry(entry.root@,entry.name@) && r==match final(io).sample().1 {
                Ok(s)=>Ok(s.mode),Err(e)=>Err(e)
            } && (r matches Ok(m) ==> old(io).facts().contents.contains_key(entry.name@) &&
                entry.name@!=old(io).facts().context.marker_name ==>
                    (m & 0o170000==0o040000)==old(io).facts().contents[entry.name@].directory)
            },
    {
        proof {
            assert(S_IFDIR & 0o170000u32 == 0o040000u32) by(compute);
            assert((S_IFREG & 0o170000u32 != 0o040000u32) && (S_IFLNK & 0o170000u32 != 0o040000u32)
                && (S_IFIFO & 0o170000u32 != 0o040000u32) && (S_IFSOCK & 0o170000u32 != 0o040000u32)
                && (S_IFBLK & 0o170000u32 != 0o040000u32) && (S_IFCHR & 0o170000u32 != 0o040000u32)) by(compute);
        }
        include!(concat!(env!("RUST_SCRATCH"),"/file_type.rs"))
    }
    fn is_directory<K:EntryStatus>(io:&mut K,entry:&Key)->(r:Result<bool,i32>)
        requires prepare::component(entry.name@), entry.root@==old(io).facts().root,
        ensures if known(entry.dtype) {r==Ok(entry.dtype==DT_DIR) && *final(io)==*old(io)}
            else { final(io).facts()==old(io).facts() && final(io).sample().0==Location::Entry(entry.root@,entry.name@) && r==match final(io).sample().1 {
                Ok(s)=>Ok(s.mode & 0o170000 == 0o040000),Err(e)=>Err(e)
            }},
            r matches Ok(directory) ==> old(io).facts().contents.contains_key(entry.name@) &&
                entry.name@!=old(io).facts().context.marker_name &&
                (known(entry.dtype) ==> (entry.dtype==DT_DIR)==old(io).facts().contents[entry.name@].directory)
                ==> directory==old(io).facts().contents[entry.name@].directory,
    {
        include!(concat!(env!("RUST_SCRATCH"),"/is_directory.rs"))
    }
    enum Action {Unlink, RemoveTree, Create{write:bool, mode:u32, exclusive:bool}}
    trait Mutate:DirectoryState {
        spec fn effects(&self)->Seq<(Seq<u8>,Seq<u8>,Action,Result<(),i32>)>;
        spec fn closed(&self)->Seq<u32>;
        spec fn marker_status(&self)->Option<(u32,Result<Stat,i32>)>;
        type Created:Slot;

        fn unlink(&mut self,root:&[u8],name:&[u8])->(r:Result<(),i32>)
            requires root@==old(self).facts().root, old(self).facts().contents.contains_key(name@), !old(self).facts().contents[name@].directory,
            ensures final(self).effects()==old(self).effects().push((root@,name@,Action::Unlink,r)),
                final(self).facts()==(DirectoryFacts{contents:final(self).facts().contents,..old(self).facts()}),
                final(self).facts().contents==old(self).facts().contents.remove(name@) || (r is Err && final(self).facts().contents==old(self).facts().contents);
        fn remove_tree(&mut self,root:&[u8],name:&[u8])->(r:Result<(),i32>)
            requires root@==old(self).facts().root, old(self).facts().contents.contains_key(name@), old(self).facts().contents[name@].directory,
            ensures final(self).effects()==old(self).effects().push((root@,name@,Action::RemoveTree,r)),
                final(self).facts()==(DirectoryFacts{contents:final(self).facts().contents,..old(self).facts()}),
                final(self).facts().contents.remove(name@)==old(self).facts().contents.remove(name@),
                final(self).facts().contents.contains_key(name@) ==> r is Err && final(self).facts().contents[name@].directory &&
                    final(self).facts().contents[name@].descendants.subset_of(old(self).facts().contents[name@].descendants);
        fn create(&mut self,root:&[u8],name:&[u8],write:bool,mode:u32,exclusive:bool)->(r:Result<Self::Created,i32>)
            requires root@==old(self).facts().root, name@==old(self).facts().context.marker_name, old(self).facts().created is None,
                old(self).facts().marker==prepare::Marker::Missing,
            ensures final(self).effects()==old(self).effects().push((root@,name@,Action::Create{write,mode,exclusive},match r {Ok(_)=>Ok(()),Err(e)=>Err(e)})),
                final(self).closed()==old(self).closed(),
                final(self).facts()==(DirectoryFacts{marker:final(self).facts().marker,created:final(self).facts().created,..old(self).facts()}),
                final(self).facts().created==match r {Ok(file)=>Some(file.slot()),Err(_)=>None};
        fn fstat_marker(&mut self,file:&Self::Created)->(r:Result<Stat,i32>)
            requires old(self).facts().created==Some(file.slot()),
            ensures final(self).facts().created==old(self).facts().created, final(self).effects()==old(self).effects(),
                final(self).closed()==old(self).closed(), final(self).facts()==old(self).facts(),
                final(self).marker_status()==Some((file.slot(),r)),
                r matches Ok(stat) ==> prepare::classification(Some(marker_stat(stat)),old(self).facts().context.owner)==old(self).facts().marker;
        fn close_marker(&mut self,file:Self::Created)
            requires old(self).facts().created==Some(file.slot()),
            ensures final(self).facts().created is None, final(self).effects()==old(self).effects(),
                final(self).marker_status()==old(self).marker_status(),
                final(self).closed()==old(self).closed().push(file.slot()),
                final(self).facts()==(DirectoryFacts{created:None,..old(self).facts()});
    }

    fn remove<K:Mutate>(io:&mut K,entry:Key,recursive:bool,listing:Ghost<prepare::Listing<Error>>)->(r:Result<(),Error>)
        requires entry.root@==old(io).facts().root, prepare::component(entry.name@), listing@.contents==old(io).facts().contents,
            prepare::allowed(listing@,old(io).facts().context.directory,entry.name@,recursive),
        ensures final(io).facts()==(DirectoryFacts{contents:final(io).facts().contents,..old(io).facts()}),
            final(io).effects()==old(io).effects().push((entry.root@,entry.name@,if recursive {Action::RemoveTree} else {Action::Unlink},
                final(io).effects().last().3)),
            r==match final(io).effects().last().3 {Ok(())=>Ok(()),Err(e)=>Err(Error::Os(e))},
            ({
                let parent=old(io).facts().context.directory;
                let event=prepare::Removal{parent,name:entry.name@,recursive,result:r};
                let after=prepare::Listing{contents:final(io).facts().contents,selected:None,removals:listing@.removals.push(event),..listing@};
                prepare::removed(listing@,after,parent,entry.name@,recursive,r)
            }),
    {
        let reply=include!(concat!(env!("RUST_SCRATCH"),"/remove.rs"));
        proof {
            let before=old(io).facts().contents;
            let now=io.facts().contents;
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
        match reply {Ok(())=>Ok(()),Err(e)=>Err(Error::Os(e))}
    }

    fn create<K:Mutate>(io:&mut K,root:&[u8],marker:&[u8])->(r:Result<prepare::MarkerFile,i32>)
        requires prepare::component(marker@), root@==old(io).facts().root, old(io).facts().created is None,
            marker@==old(io).facts().context.marker_name, old(io).facts().marker==prepare::Marker::Missing,
        ensures final(io).effects()==old(io).effects().push((root@,marker@,Action::Create{write:true,mode:0o600,exclusive:true},final(io).effects().last().3)),
            final(io).facts()==(DirectoryFacts{marker:final(io).facts().marker,..old(io).facts()}),
            final(io).facts().created is None,
            match final(io).effects().last().3 {
                Err(e)=>r==Err(e) && final(io).closed()==old(io).closed(),
                Ok(())=>final(io).marker_status() matches Some((slot,stat)) && final(io).closed()==old(io).closed().push(slot) &&
                    match (stat,r) {
                        (Ok(s),Ok(m))=>m==marker_stat(s),
                        (Err(e),Err(reported))=>reported==e, _=>false,
                    },
            },
            r matches Ok(stat) ==> final(io).facts().marker==prepare::classification(Some(stat),old(io).facts().context.owner),
    {
        include!(concat!(env!("RUST_SCRATCH"),"/create.rs"))
    }

    impl<S:Stream+EntryStatus+Mutate> prepare::Entries for DirectoryEntries<S> {
        type Key=CursorKey;
        type Error=Error;

        closed spec fn view(&self)->prepare::Listing<Error> {
            let world=self.entries.facts();
            prepare::Listing{context:world.context,marker:world.marker,contents:world.contents,
                remaining:world.remaining,selected:match self.selected@ {Some(k)=>Some(k.raw.name@),None=>None},
                removals:self.removals@}
        }

        closed spec fn connected(&self)->bool {
            let world=self.entries.facts();
            &&& world.root==self.directory@
            &&& prepare::component(world.context.marker_name)
            &&& crate::staged::names_slot(world.root,self.slot@)
            &&& world.created is None
            &&& self.selected@ matches Some(key) ==> {
                let name=key.raw.name@;
                &&& key.raw.root@==world.root && key.parent@==world.context.directory
                &&& name!=world.context.marker_name && prepare::component(name) && world.contents.contains_key(name)
                &&& known(key.raw.dtype) ==> (key.raw.dtype==DT_DIR)==world.contents[name].directory
            }
        }

        closed spec fn selected_key(&self,key:CursorKey)->bool {self.selected@==Some(key)}
        closed spec fn parent(key:CursorKey)->FileIdentity {key.parent@}
        closed spec fn name(key:CursorKey)->Seq<u8> {key.raw.name@}
        closed spec fn failed(&self)->Option<Error> {self.failed@}
        closed spec fn cursor(&self)->u32 {self.entries.facts().cursor}

        fn inspect(&mut self,name:&[u8])->Result<Option<prepare::MarkerFile>,Error> {
            let answer=match inspect(&mut self.entries,&self.directory,name) {
                Ok(marker)=>Ok(marker),Err(e)=>Err(Error::Os(e)),
            };
            proof {self.failed=Ghost(answer.err());}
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
                    let key=CursorKey{raw,parent:Ghost(self.entries.facts().context.directory)};
                    proof {
                        if name@!=self.entries.facts().context.marker_name {self.selected=Ghost(Some(key));}
                    }
                    Ok(Some((key,name)))
                }
            }
        }

        fn is_directory(&mut self,key:&CursorKey)->Result<bool,Error> {
            let answer=match is_directory(&mut self.entries,&key.raw) {
                Ok(directory)=>Ok(directory),Err(e)=>Err(Error::Os(e)),
            };
            proof {self.failed=Ghost(answer.err());}
            answer
        }

        fn remove(&mut self,key:CursorKey,recursive:bool)->Result<(),Error> {
            let listing=Ghost(self@);
            let ghost name=key.raw.name@;
            let reply=remove(&mut self.entries,key.raw,recursive,listing);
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

    const ARM_FLOCK:u32=include!(concat!(env!("RUST_SCRATCH"),"/flock-aarch64.rs"));
    const X86_FLOCK:u32=include!(concat!(env!("RUST_SCRATCH"),"/flock-x86_64.rs"));
    spec fn flock_number(target:Target)->u32 {
        match target.abi() {Abi::Arm=>ARM_FLOCK,Abi::X86=>X86_FLOCK}
    }

    trait Blocking {
        spec fn flock_request(&self)->(u32,i32,u32,i64);
        fn flock(&mut self,opcode:u32,slot:i32,flags:u32)->(r:i64)
            requires slot>=0,
            ensures -4095<=r<=0, final(self).flock_request()==(opcode,slot,flags,r);
    }

    fn libc_flock<L:Blocking>(kernel:&mut L,target:Target,slot:i32,flags:u32)->(r:Result<i32,i32>)
        requires slot>=0,
        ensures final(kernel).flock_request().0==flock_number(target) && final(kernel).flock_request().1==slot &&
            final(kernel).flock_request().2==flags, r==if final(kernel).flock_request().3<0 {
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

    fn lock_slot<L:Blocking,F:Slot>(kernel:&mut L,target:Target,dir:&F)->(r:Result<(),i32>)
        ensures final(kernel).flock_request().0==flock_number(target) && final(kernel).flock_request().1==dir.slot() &&
            final(kernel).flock_request().2==LOCK_EX,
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

    struct NativeScratch<K:Linux,M,S,C,B,R> {
        path:ScratchPath<K>, mkdir:M, status:S, cwd:C, flock:B, listing:R, target:Target,
        anchor:Ghost<Option<(Seq<u8>,Result<(),Reason<i32>>)>>,
        candidate:Ghost<Candidate<K::File>>,
    }

    impl<K:Linux,M:MakeDirectory,S:Status,C:WorkingDirectory<Error=i32>,B:Blocking,R:ReadDirectory> acquire::Acquire
        for NativeScratch<K,M,S,C,B,R> where K::File:Slot {
        type Error=Error;
        type Handle=K::File;
        type Listing=DirectoryEntries<R::Stream>;

        closed spec fn anchored(&self)->bool {
            self.anchor@ matches Some((_,Ok(())))
        }
        closed spec fn consistent(&self)->bool {
            &&& self.candidate@.owner matches Some(f) ==> self.path.1.table().contains_key(f.slot()) &&
                self.path.1.table()[f.slot()].description==f.description()
            &&& match self.anchor@ {
                Some((input,r))=>public::anchored(input,self.cwd.observations(),self.path.0,r),
                None=>self.cwd.observations().len()==0,
            }
        }
        closed spec fn fresh(&self)->bool { self.anchor@ is None && self.cwd.observations().len()==0 }
        closed spec fn descriptors(&self)->DescriptorTable { self.path.1.table() }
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
        closed spec fn listing_slot(&self)->Option<u32> {self.listing.stream()}
        closed spec fn binding(&self)->Option<FileIdentity> {self.candidate@.binding}
        closed spec fn initial_contents(&self,dir:K::File)->prepare::Contents {self.candidate@.contents}
        closed spec fn attempts(&self)->nat {self.mkdir.attempts()}

        fn anchor(&mut self)->Result<(),Reason<Error>> {
            let ghost input=self.path.0@;
            let result=ScratchPath::anchor(&mut self.path,&mut self.cwd);
            proof {self.anchor=Ghost(Some((input,result)));}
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
            let result=match metadata(&mut self.status,dir) {Ok(status)=>Ok(status),Err(e)=>Err(Error::Os(e))};
            proof {
                self.candidate=Ghost(Candidate{checks:self.admission().push(acquire::Check::Status(*dir,result)),..self.candidate@});
            }
            result
        }

        fn lock(&mut self,dir:&K::File)->Result<(),Error> {
            let result=match lock_slot(&mut self.flock,self.target,dir) {Ok(())=>Ok(()),Err(e)=>Err(Error::Os(e))};
            proof {
                self.candidate=Ghost(Candidate{held:result is Ok,
                    checks:self.admission().push(acquire::Check::Lock(*dir,result)),..self.candidate@});
            }
            result
        }

        fn path_identity(&mut self)->Result<Option<FileIdentity>,Error> {
            let result=include!(concat!(env!("RUST_SCRATCH"),"/acquire_binding.rs"));
            proof {
                if let Ok(binding)=result {self.candidate=Ghost(Candidate{binding,..self.candidate@});}
            }
            match result {Ok(binding)=>Ok(binding),Err(e)=>Err(Error::Os(e))}
        }

        fn entries(&mut self,dir:&K::File,owner:u32,marker:&[u8])->Result<DirectoryEntries<R::Stream>,Error> {
            let result=match entries(&mut self.listing,dir,owner,marker,Ghost(self.path.1.table())) {
                Ok(entries)=>Ok(entries),Err(e)=>Err(Error::Os(e)),
            };
            proof {
                if let Ok(list)=&result {self.candidate=Ghost(Candidate{contents:list@.contents,..self.candidate@});}
            }
            result
        }

        fn finish_entries(&mut self,list:DirectoryEntries<R::Stream>) {
            include!(concat!(env!("RUST_SCRATCH"),"/finish_entries.rs"));
        }
    }

    impl<K:Linux,M:MakeDirectory,S:Status,C:WorkingDirectory<Error=i32>,B:Blocking,R:ReadDirectory> super::public::Location
        for NativeScratch<K,M,S,C,B,R> where K::File:Slot {
        fn export(&self)->(r:Vec<u8>) { self.path.0.clone() }
    }

    impl<K:Linux,M:MakeDirectory,S:Status,C:WorkingDirectory<Error=i32>,B:Blocking,R:ReadDirectory>
        NativeScratch<K,M,S,C,B,R> where K::File:Slot {
        fn acquire_with_marker<U:Credentials>(&mut self,uid:&U,marker:&[u8])
            ->(r:Result<ScratchDirectory<K::File>,ScratchAcquireError<Error>>)
            requires old(self).consistent(), old(self).fresh(), old(self).candidate() is None, old(self).listing_slot() is None,
            ensures final(self).consistent(), final(self).original()==old(self).path.0@, final(self).listing_slot() is None,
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
            requires old(self).consistent(), old(self).fresh(), old(self).candidate() is None, old(self).listing_slot() is None,
            ensures final(self).consistent(), final(self).original()==old(self).path.0@, final(self).listing_slot() is None,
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
