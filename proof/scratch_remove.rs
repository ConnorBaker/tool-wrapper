//! One directory level of the pinned Linux recursive removal, including the
//! order of its child actions and the distinction between iterator and child errors.
use super::*;
use crate::native_directory::{self, Finite, NativeDirectory};
use crate::native_dirstream::{self, LiveDirectory};
use crate::native_fdopendir::State;
use crate::native_readdir::ScanState;

verus! {
    const DT_UNKNOWN:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_UNKNOWN.rs"));
    pub(in crate::scratch_lease) const AT_FDCWD:i32=include!(concat!(env!("RUST_SCRATCH"),"/AT_FDCWD.rs"));
    const AT_REMOVEDIR:u32=include!(concat!(env!("RUST_SCRATCH"),"/AT_REMOVEDIR.rs"));

    pub(in crate::scratch_lease) struct Recursive<B> {
        kernel:B,
        target:crate::native_unlink::Target,
        origin:Ghost<crate::native_unlink::Entries>,
        pending:Ghost<tree::PendingFrame>,
        finished:Ghost<Seq<tree::Frame>>,
    }

    pub(in crate::scratch_lease) type Reply=Result<(),i32>;
    pub(in crate::scratch_lease) enum Operation { Recurse, Unlink(u32), UnlinkPath }
    pub(in crate::scratch_lease) struct Call { pub(in crate::scratch_lease) base:i32, pub(in crate::scratch_lease) name:Seq<u8>, pub(in crate::scratch_lease) op:Operation, pub(in crate::scratch_lease) reply:Reply }

    pub(in crate::scratch_lease) type Directory<B>=DirectoryFrame<<B as State>::Stream>;

    pub(in crate::scratch_lease) struct DirectoryFrame<S> {
        request:Ghost<Option<(Option<i32>,Seq<u8>,Result<i32,i32>)>>,
        adoption:Ghost<Option<Reply>>,
        reads:Ghost<Seq<Option<Result<Key,i32>>>>,
        depth:Ghost<nat>,
        cursor:Option<NativeDirectory<S>>,
        ended:bool,
    }

    impl<S:Finite> DirectoryFrame<S> {
        spec fn request(&self)->Option<(Option<i32>,Seq<u8>,Result<i32,i32>)> {self.request@}
        spec fn admission(&self)->Option<Reply> {self.adoption@}
        spec fn reads(&self)->Seq<Option<Result<Key,i32>>> {self.reads@}
        spec fn depth(&self)->nat {self.depth@}
        spec fn remaining(&self)->nat {
            if let Some(cursor)=self.cursor {cursor.cursor().remaining()} else {0}
        }

        fn new(depth:Ghost<nat>)->(r:Self)
            ensures r.depth()==depth@, r.request() is None, r.admission() is None,
                r.reads()==Seq::empty(), r.cursor is None, !r.ended,
        {
            Self {request:Ghost(None),adoption:Ghost(None),reads:Ghost(Seq::empty()),depth,
                cursor:None,ended:false}
        }
    }

    fn dot_name(name:&[u8])->(r:bool)
        ensures r==(name@ =~= seq![b'.'] || name@ =~= seq![b'.',b'.']),
    { (name.len()==1 || name.len()==2) && name[0]==b'.' && (name.len()==1 || name[1]==b'.') }

    fn next_record<S:Finite>(cursor:&mut NativeDirectory<S>,ended:&mut bool)->(r:Option<Result<Key,i32>>)
        requires crate::native_readdir::valid(old(cursor).cursor()), !*old(ended),
        ensures crate::native_readdir::valid(final(cursor).cursor()),
            final(cursor).descriptor()==old(cursor).descriptor(), final(cursor).original()==old(cursor).original(),
            final(cursor).handle()==old(cursor).handle(),
            final(cursor).cursor().libc()==old(cursor).cursor().libc(),
            final(cursor).cursor().descriptor()==old(cursor).cursor().descriptor(),
            r matches Some(Ok(k)) ==> !*final(ended) && prepare::component(k.name@) &&
                final(cursor).cursor().remaining()<old(cursor).cursor().remaining(),
    {
        loop
            invariant crate::native_readdir::valid(cursor.cursor()), !*ended,
                cursor.descriptor()==old(cursor).descriptor(), cursor.original()==old(cursor).original(),
                cursor.handle()==old(cursor).handle(),
                cursor.cursor().libc()==old(cursor).cursor().libc(),
                cursor.cursor().descriptor()==old(cursor).cursor().descriptor(),
                cursor.cursor().remaining()<=old(cursor).cursor().remaining(),
            decreases cursor.cursor().remaining(),
        {
            let ghost prior=cursor.cursor();
            let (record,errno)=cursor.read_scoped();
            let Some(record)=record else {
                return include!(concat!(env!("RUST_SCRATCH"),"/remove_read_end.rs"));
            };
            proof {native_directory::name_bytes(prior,cursor.cursor(),record);}
            let key=Key{root:Vec::new(),name:record.name,dtype:record.dtype as u32};
            include!(concat!(env!("RUST_SCRATCH"),"/std_readdir_dot.rs"));
            return Some(Ok(key));
        }
    }

    pub(in crate::scratch_lease) trait Children {
        spec fn reads(&self)->Seq<Option<Result<Key,i32>>>;
        spec fn remaining(&self)->nat;
        spec fn depth(&self)->nat;
        fn next(&mut self)->(r:Option<Result<Key,i32>>)
            ensures final(self).reads()==old(self).reads().push(r), final(self).depth()==old(self).depth(),
                r is Some ==> final(self).remaining()<old(self).remaining(),
                r matches Some(Ok(k)) ==> prepare::component(k.name@) && final(self).depth()>0;
    }
    pub(in crate::scratch_lease) trait Actions {
        spec fn calls(&self)->Seq<Call>;
        spec fn accounted(&self)->bool;
        spec fn completions(&self)->Seq<tree::Frame>;
        spec fn raw_ops(&self)->Seq<tree::NativeReply>;
        spec fn span(&self)->(nat,crate::native_unlink::Target,crate::native_unlink::Entries,tree::CoordinateScope);
        spec fn bindings(&self)->native_dirstream::Bindings;
        spec fn permits(&self,parent:Option<i32>,name:Seq<u8>)->bool;
        fn unlink(&mut self,path:&[u8])->(r:Reply)
            requires old(self).accounted(), !path@.contains(0u8), old(self).permits(None,path@),
            ensures final(self).accounted(), extends(old(self).completions(),final(self).completions()),
                final(self).bindings()==old(self).bindings(),
                extends(old(self).raw_ops(),final(self).raw_ops()), final(self).span()==old(self).span(), final(self).calls()==old(self).calls().push(Call{base:AT_FDCWD,name:path@,op:Operation::UnlinkPath,reply:r});
        fn unlinkat(&mut self,base:i32,name:&[u8],flags:u32)->(r:Reply)
            requires old(self).accounted(), !name@.contains(0u8),
                old(self).permits(if base==AT_FDCWD {None} else {Some(base)},name@),
            ensures final(self).accounted(), extends(old(self).completions(),final(self).completions()),
                final(self).bindings()==old(self).bindings(),
                extends(old(self).raw_ops(),final(self).raw_ops()), final(self).span()==old(self).span(), final(self).calls()==old(self).calls().push(Call{base,name:name@,op:Operation::Unlink(flags),reply:r});
    }

    pub(in crate::scratch_lease) open spec fn extends<T>(before:Seq<T>, after:Seq<T>)->bool {
        before.len()<=after.len() &&
        forall|p:int| 0<=p<before.len() ==> #[trigger] after[p]==before[p]
    }

    spec fn uninterrupted<A:Actions>(before:&A,after:&A)->bool {
        &&& extends(before.completions(),after.completions())
        &&& extends(before.raw_ops(),after.raw_ops())
        &&& before.span()==after.span()
    }

    proof fn retain_prefix<A:Actions>(first:&A,middle:&A,last:&A)
        requires uninterrupted(first,middle),uninterrupted(middle,last),
        ensures uninterrupted(first,last),
    {
        assert forall|p:int| 0<=p<first.completions().len() implies #[trigger] last.completions()[p]==first.completions()[p] by {
            assert(middle.completions()[p]==first.completions()[p]);
        }
        assert forall|p:int| 0<=p<first.raw_ops().len() implies #[trigger] last.raw_ops()[p]==first.raw_ops()[p] by {
            assert(middle.raw_ops()[p]==first.raw_ops()[p]);
        }
    }

    spec fn addressed(k:Key,c:Call,fd:i32)->bool {
        prepare::component(k.name@) && c.name==k.name@ && c.base==fd && c.op==
            if k.dtype==DT_DIR || k.dtype==DT_UNKNOWN {Operation::Recurse} else {Operation::Unlink(0)}
    }

    spec fn completed(read:Option<Result<Key,i32>>,c:Call,fd:i32)->bool {
        read matches Some(Ok(k)) && addressed(k,c,fd) && (c.reply is Ok || c.reply==Err(ENOENT))
    }

    // Every earlier enumeration selected exactly its own descriptor-relative
    // action. Only exhaustion licenses removal of the directory itself.
    spec fn stopped(reads:Seq<Option<Result<Key,i32>>>,calls:Seq<Call>,i:int,j:int,
                    fd:i32,parent:Option<i32>,path:Seq<u8>,r:Reply)->bool {
        let n=reads.len()-i-1;
        &&& n>=0
        &&& earlier(reads,calls,i,j,n,fd)
        &&& match reads.last() {
            Some(Err(e)) => calls.len()==j+n && r==Err(e),
            Some(Ok(k)) => calls.len()==j+n+1 && addressed(k,calls.last(),fd) && r==calls.last().reply && r is Err && r!=Err(ENOENT),
            None => calls.len()==j+n+1 && calls.last().base==parent.unwrap_or(AT_FDCWD) && calls.last().name==path &&
                calls.last().op==Operation::Unlink(AT_REMOVEDIR) &&
                if calls.last().reply==Err(ENOENT) || calls.last().reply is Ok {r is Ok} else {r==calls.last().reply},
        }
    }
    fn is_dir(ent:&Key)->(r:Option<bool>)
        ensures r==if ent.dtype==DT_UNKNOWN {None} else {Some(ent.dtype==DT_DIR)},
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_kind.rs"))}

    fn is_enoent(result:&Reply)->(r:bool) ensures r==(*result==Err(ENOENT)),
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_enoent.rs"))}
    fn ignore_notfound(result:Reply)->(r:Reply) ensures if result==Err(ENOENT) || result is Ok {r is Ok} else {r==result},
    {include!(concat!(env!("RUST_SCRATCH"),"/ignore_notfound.rs"))}
    fn dispatch<B:tree::Branch>(io:&mut Recursive<B>,fd:i32,child:&Key,depth:Ghost<nat>)->(r:Reply)
        requires old(io).accounted(), prepare::component(child.name@), depth@>0, fd>=0,
            old(io).permits(Some(fd),child.name@),
        ensures final(io).accounted(), uninterrupted(old(io),final(io)), final(io).bindings()==old(io).bindings(),
            final(io).calls().len()==old(io).calls().len()+1,
            final(io).calls().drop_last()==old(io).calls(),
            addressed(*child,final(io).calls().last(),fd),final(io).calls().last().reply==r,
        decreases depth@, 1nat,
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_dispatch.rs"))}

    spec fn earlier(reads:Seq<Option<Result<Key,i32>>>,calls:Seq<Call>,i:int,j:int,n:int,fd:i32)->bool {
        forall|p:int| 0<=p<n ==> completed(#[trigger] reads[i+p],#[trigger] calls[j+p],fd)
    }
    proof fn preserve(old_r:Seq<Option<Result<Key,i32>>>,new_r:Seq<Option<Result<Key,i32>>>,old_c:Seq<Call>,new_c:Seq<Call>,i:int,j:int,fd:i32)
        requires 0<=i<=old_r.len(),0<=j<=old_c.len(),old_r.len()-i==old_c.len()-j,
            earlier(old_r,old_c,i,j,old_r.len()-i,fd),new_r.len()==old_r.len()+1,new_r.drop_last()==old_r,
            new_c==old_c || (new_c.len()==old_c.len()+1 && new_c.drop_last()==old_c),
        ensures earlier(new_r,new_c,i,j,old_r.len()-i,fd),
    {
        assert forall|p:int| 0<=p<old_r.len()-i implies completed(#[trigger] new_r[i+p],#[trigger] new_c[j+p],fd) by {
            assert(new_r.drop_last()[i+p]==new_r[i+p]); if new_c!=old_c {assert(new_c.drop_last()[j+p]==new_c[j+p]);}
        }
    }
    fn finish<A:Actions>(io:&mut A,parent_fd:Option<i32>,path:&[u8])->(r:Reply)
        requires old(io).accounted(), !path@.contains(0u8), old(io).permits(parent_fd,path@),
            parent_fd matches Some(fd) ==> fd>=0,
        ensures final(io).accounted(), uninterrupted(old(io),final(io)), final(io).bindings()==old(io).bindings(),
            final(io).calls().len()==old(io).calls().len()+1,
            final(io).calls().drop_last()==old(io).calls(),
            final(io).calls().last().op==Operation::Unlink(AT_REMOVEDIR),
            final(io).calls().last().base==parent_fd.unwrap_or(AT_FDCWD),
            final(io).calls().last().name==path@,
            if final(io).calls().last().reply==Err(ENOENT) || final(io).calls().last().reply is Ok {r is Ok} else {r==final(io).calls().last().reply},
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_final.rs"))}
    fn retire<B:tree::Branch,K:Open<B>>(open:&mut K,io:&mut Recursive<B>,live:LiveDirectory,
            root:Ghost<native_dirstream::RootLookup>, exhausted:bool)
        -> (permit:Ghost<Option<(i32,Seq<u8>,crate::native_unlink::Name)>>)
        requires old(io).accounted(),live.live(old(io).bindings()),live.anchored(old(io).bindings(),root@),
            old(io).permits(live.parent,live.path@),root@==Some(old(io).span().3.root),
        ensures final(io).accounted(), uninterrupted(old(io),final(io)), final(io).calls()==old(io).calls(),
            final(io).bindings()==old(io).bindings().remove(live.fd), *final(open)==*old(open),
            live.anchored(final(io).bindings(),root@),final(io).permits(live.parent,live.path@),
            permit@==if exhausted {Some((live.parent.unwrap_or(AT_FDCWD),live.path@,live.entry@))} else {None},
    {
        let ghost before=*io;
        let ghost bindings=io.bindings();
        proof { io.binding_view(); }
        let (raw,errno)=open.close(&mut io.kernel,live.fd);
        proof { Recursive::same_storage(&before,io); io.binding_view(); }
        let ghost (parent,path)=(live.parent,live.path@);
        let (_,permit)=live.retire(Ghost(bindings),Ghost(io.bindings()),root,exhausted,raw,errno);
        proof { Recursive::permit_retained(&before,io,parent,path); }
        permit
    }
    fn directory<B:tree::Branch,K:Open<B>,S:Children>(open:&mut K,dir:&mut S,io:&mut Recursive<B>,
            live:LiveDirectory, parent_fd:Option<i32>,path:&[u8],depth:Ghost<nat>,
            root:Ghost<native_dirstream::RootLookup>)->(r:Reply)
        requires old(io).accounted(), !path@.contains(0u8), old(dir).depth()==depth@, live.fd>=0,
            live.live(old(io).bindings()),live.anchored(old(io).bindings(),root@),
            live.parent==parent_fd,live.path@==path@,old(io).owns(live),old(io).permits(parent_fd,path@),
            root@==Some(old(io).span().3.root),
            parent_fd matches Some(fd) ==> fd>=0,
        ensures final(io).accounted(), uninterrupted(old(io),final(io)), *final(open)==*old(open),
            final(io).bindings()==old(io).bindings().remove(live.fd),
            stopped(final(dir).reads(),final(io).calls(),old(dir).reads().len() as int,old(io).calls().len() as int,live.fd,parent_fd,path@,r),
        decreases depth@, 2nat,
    {
        let ghost i=dir.reads().len() as int;
        let ghost j=io.calls().len() as int;
        let fd=live.fd;
        loop
            invariant io.accounted(), !path@.contains(0u8), dir.depth()==depth@, fd>=0, uninterrupted(old(io),io), i==old(dir).reads().len(),j==old(io).calls().len(),dir.reads().len()>=i, dir.reads().len()-i==io.calls().len()-j,
                earlier(dir.reads(),io.calls(),i,j,dir.reads().len()-i,fd),
                *open==*old(open), io.bindings()==old(io).bindings(), live.fd==fd,
                live.live(io.bindings()),live.anchored(io.bindings(),root@),live.parent==parent_fd,live.path@==path@,
                io.owns(live),io.permits(parent_fd,path@),parent_fd matches Some(fd) ==> fd>=0,
                root@==Some(io.span().3.root),
            decreases dir.remaining(),
        {
            let ghost old_reads=dir.reads();
            let ghost old_calls=io.calls();
            let sample=dir.next();
            proof { assert(dir.reads().drop_last() =~= old_reads); }
            proof {preserve(old_reads,dir.reads(),old_calls,io.calls(),i,j,fd);}
            let Some(sample)=sample else {
                let ghost prior=*io;
                let permit=retire(open,io,live,root,true);
                proof { retain_prefix(old(io),&prior,io); }
                let ghost prior=*io;
                assert(permit@.unwrap().0==parent_fd.unwrap_or(AT_FDCWD));
                let r=finish(io,parent_fd,path);
                proof { retain_prefix(old(io),&prior,io); }
                proof {preserve(old_reads,dir.reads(),old_calls,io.calls(),i,j,fd);}
                return r
            };
            let child=match sample {
                Ok(child)=>child,
                Err(e)=>{
                    let ghost prior=*io;
                    let _=retire(open,io,live,root,false);
                    proof {retain_prefix(old(io),&prior,io);}
                    return Err(e);
                }
            };
            let ghost prior=*io;
            proof {io.from_child(live,child.name@);}
            let result=dispatch(io,fd,&child,depth);
            proof {
                retain_prefix(old(io),&prior,io);
                Recursive::retained_scope(&prior,io,live);
                Recursive::permit_retained(&prior,io,parent_fd,path@);
            }
            proof {preserve(old_reads,dir.reads(),old_calls,io.calls(),i,j,fd); }
            include!(concat!(env!("RUST_SCRATCH"),"/remove_stop.rs"));
            proof {
                assert forall|p:int| 0<=p<dir.reads().len()-i implies completed(#[trigger] dir.reads()[i+p],#[trigger] io.calls()[j+p],fd) by {
                    if i+p<old_reads.len() {assert(old_calls[j+p]==io.calls().drop_last()[j+p]);}
                }
            }
        }
    }
}

verus! {
    const ENOTDIR:i32=include!(concat!(env!("RUST_SCRATCH"),"/ENOTDIR.rs"));
    const ELOOP:i32=include!(concat!(env!("RUST_SCRATCH"),"/ELOOP.rs"));

    pub(in crate::scratch_lease) trait Open<B:tree::Journal>:Sized {
        spec fn request(&self)->(i32,Seq<u8>,u32,Result<i32,i32>);
        spec fn streams(&self)->Seq<(i32,Reply)>;
        fn openat_retry(&mut self,io:&mut B,base:i32,path:&[u8],flags:u32)->(r:Result<i32,i32>)
            requires flags==self::flags(),
            ensures final(self).request()==(base,path@,flags,r), final(self).streams()==old(self).streams(),
                r matches Ok(slot) ==> slot>=0,
                tree::storage_frame(old(io),final(io)),
                native_dirstream::open_effect(crate::native_unlink::bindings(old(io)),crate::native_unlink::bindings(final(io)),old(io).frame().entries,
                    if base==AT_FDCWD {None} else {Some(base)},path@,old(io).root_lookup(),r),
                r is Ok ==> tree::opens_directory(old(io),if base==AT_FDCWD {None} else {Some(base)},path@);
        fn fdopendir(&mut self,io:&mut B,fd:i32)->(r:Reply)
            requires fd>=0, crate::native_unlink::bindings(old(io)).contains_key(fd),
            ensures final(self).request()==old(self).request(), final(self).streams()==old(self).streams().push((fd,r)),
                tree::storage_frame(old(io),final(io)),
                crate::native_unlink::bindings(final(io))==if r is Ok {crate::native_unlink::bindings(old(io))} else {crate::native_unlink::bindings(old(io)).remove(fd)};
        fn close(&mut self,io:&mut B,fd:i32)->(r:(i32,i32))
            requires crate::native_unlink::bindings(old(io)).contains_key(fd),
            ensures *final(self)==*old(self),tree::storage_frame(old(io),final(io)),
                crate::native_unlink::bindings(final(io))==crate::native_unlink::bindings(old(io)).remove(fd),r.0==0 || r.1==native_dirstream::EINTR;
    }
    pub(in crate::scratch_lease) closed spec fn flags()->u32 { OFlags::CLOEXEC|OFlags::RDONLY|OFlags::NOFOLLOW|OFlags::DIRECTORY }
    fn probe<B:tree::Branch,K:Open<B>>(kernel:&mut K,native:&mut B,parent_fd:Option<i32>,p:&[u8])->(r:Result<i32,i32>)
        requires parent_fd matches Some(fd) ==> fd>=0,
        ensures final(kernel).request()==(parent_fd.unwrap_or(AT_FDCWD),p@,flags(),r),final(kernel).streams()==old(kernel).streams(),
            r matches Ok(slot) ==> slot>=0,
            tree::storage_frame(old(native),final(native)),
            native_dirstream::open_effect(crate::native_unlink::bindings(old(native)),crate::native_unlink::bindings(final(native)),old(native).frame().entries,
                 parent_fd,p@,old(native).root_lookup(),r),
            r is Ok ==> tree::opens_directory(old(native),parent_fd,p@),
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_open.rs"))}
    spec fn walked<B:tree::Branch,K:Open<B>,S:Children,A:Actions>(prior:K,next:K,from:S,to:S,before:A,after:A,parent_fd:Option<i32>,path:Seq<u8>,r:Reply)->bool {
        &&& next.request().0==parent_fd.unwrap_or(AT_FDCWD)
        &&& next.request().1==path
        &&& next.request().2==flags()
        &&& match next.request().3 {
                Err(e)=>next.streams()==prior.streams() && to==from && (
                    if (e==ENOTDIR || e==ELOOP) && parent_fd is Some {
                        after.calls()==before.calls().push(Call{base:parent_fd.unwrap(),name:path,op:Operation::Unlink(0),reply:r})
                    } else { after.calls()==before.calls() && r==Err(e) }
                ),
                Ok(slot)=>next.streams()==prior.streams().push((slot,next.streams().last().1)) && match next.streams().last().1 {
                    Err(e)=>to==from && after.calls()==before.calls() && r==Err(e),
                    Ok(())=>stopped(to.reads(),after.calls(),from.reads().len() as int,before.calls().len() as int,slot,parent_fd,path,r),
                },
            }
    }
    fn walk<B:tree::Branch,K:Open<B>,S:Children>(kernel:&mut K,dir:&mut S,io:&mut Recursive<B>,parent_fd:Option<i32>,path:&[u8],depth:Ghost<nat>)->(r:Reply)
        requires old(io).accounted(), !path@.contains(0u8), old(dir).depth()==depth@,
            parent_fd matches Some(fd) ==> fd>=0, old(io).permits(parent_fd,path@),
        ensures final(io).accounted(), uninterrupted(old(io),final(io)), final(io).bindings()==old(io).bindings(),
            walked(*old(kernel),*final(kernel),*old(dir),*final(dir),*old(io),*final(io),parent_fd,path@,r),
        decreases depth@, 3nat,
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_walk.rs"))}

    spec fn root_result<B:tree::Branch,K:Open<B>,S:Children,A:Actions>(status:(Location,Result<Stat,i32>),prior:K,next:K,from:S,to:S,before:A,after:A,path:Seq<u8>,r:Reply)->bool {
        status.0==Location::Path(path) && match status.1 {
            Err(e)=>prior==next && from==to && before==after && r==Err(e),
            Ok(s) if s.mode & 0o170000 == 0o120000 => prior==next && from==to &&
                after.calls()==before.calls().push(Call{base:AT_FDCWD,name:path,op:Operation::UnlinkPath,reply:r}),
            Ok(_)=>walked(prior,next,from,to,before,after,None,path,r),
        }
    }
    fn root_remove<T:PathStatus,B:tree::Branch,K:Open<B>,S:Children>(status:&mut T,kernel:&mut K,dir:&mut S,io:&mut Recursive<B>,p:&[u8])->(r:Reply)
        requires old(io).accounted(), !p@.contains(0u8), old(io).permits(None,p@),
        ensures final(io).accounted(), uninterrupted(old(io),final(io)), root_result(final(status).sampled(),*old(kernel),*final(kernel),*old(dir),*final(dir),*old(io),*final(io),p@,r),
    {
        let depth = Ghost(dir.depth());
        include!(concat!(env!("RUST_SCRATCH"),"/remove_root.rs"))
    }
    struct Named<'a> {path:&'a [u8]}
    impl Named<'_> {
        fn remove<T:PathStatus,B:tree::Branch,K:Open<B>,S:Children>(&self,status:&mut T,kernel:&mut K,dir:&mut S,io:&mut Recursive<B>)->(r:Reply)
            requires old(io).accounted(), !self.path@.contains(0u8),old(io).permits(None,self.path@),
            ensures final(io).accounted(), uninterrupted(old(io),final(io)), root_result(final(status).sampled(),*old(kernel),*final(kernel),*old(dir),*final(dir),*old(io),*final(io),self.path@,r),
        {include!(concat!(env!("RUST_SCRATCH"),"/remove_named.rs"))}
    }
}

#[path = "scratch_tree.rs"]
pub(in crate::scratch_lease) mod tree;
