//! One directory level of the pinned Linux recursive removal, including the
//! order of its child actions and the distinction between iterator and child errors.
use super::*;

verus! {
    const DT_UNKNOWN:u32=include!(concat!(env!("RUST_SCRATCH"),"/DT_UNKNOWN.rs"));
    pub(in crate::scratch_lease) const AT_FDCWD:i32=include!(concat!(env!("RUST_SCRATCH"),"/AT_FDCWD.rs"));
    const AT_REMOVEDIR:u32=include!(concat!(env!("RUST_SCRATCH"),"/AT_REMOVEDIR.rs"));

    pub(in crate::scratch_lease) type Reply=Result<(),i32>;
    pub(in crate::scratch_lease) enum Operation { Recurse, Unlink(u32), UnlinkPath }
    pub(in crate::scratch_lease) struct Call { pub(in crate::scratch_lease) base:i32, pub(in crate::scratch_lease) name:Seq<u8>, pub(in crate::scratch_lease) op:Operation, pub(in crate::scratch_lease) reply:Reply }

    pub(in crate::scratch_lease) trait Children {
        spec fn reads(&self)->Seq<Option<Result<Key,i32>>>;
        spec fn remaining(&self)->nat;
        fn next(&mut self)->(r:Option<Result<Key,i32>>)
            ensures final(self).reads()==old(self).reads().push(r),
                r is Some ==> final(self).remaining()<old(self).remaining(),
                r matches Some(Ok(k)) ==> prepare::component(k.name@);
    }
    pub(in crate::scratch_lease) trait Actions {
        spec fn calls(&self)->Seq<Call>;
        fn unlink(&mut self,path:&[u8])->(r:Reply)
            ensures final(self).calls()==old(self).calls().push(Call{base:AT_FDCWD,name:path@,op:Operation::UnlinkPath,reply:r});
        fn recurse(&mut self,base:i32,name:&[u8])->(r:Reply)
            ensures final(self).calls()==old(self).calls().push(Call{base,name:name@,op:Operation::Recurse,reply:r});
        fn unlinkat(&mut self,base:i32,name:&[u8],flags:u32)->(r:Reply)
            ensures final(self).calls()==old(self).calls().push(Call{base,name:name@,op:Operation::Unlink(flags),reply:r});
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
    fn dispatch<A:Actions>(io:&mut A,fd:i32,child:&Key)->(r:Reply)
        requires prepare::component(child.name@),
        ensures final(io).calls().len()==old(io).calls().len()+1,
            final(io).calls().drop_last()==old(io).calls(),
            addressed(*child,final(io).calls().last(),fd),final(io).calls().last().reply==r,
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
        ensures final(io).calls().len()==old(io).calls().len()+1,
            final(io).calls().drop_last()==old(io).calls(),
            final(io).calls().last().op==Operation::Unlink(AT_REMOVEDIR),
            final(io).calls().last().base==parent_fd.unwrap_or(AT_FDCWD),
            final(io).calls().last().name==path@,
            if final(io).calls().last().reply==Err(ENOENT) || final(io).calls().last().reply is Ok {r is Ok} else {r==final(io).calls().last().reply},
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_final.rs"))}
    fn directory<S:Children,A:Actions>(dir:&mut S,io:&mut A,fd:i32,parent_fd:Option<i32>,path:&[u8])->(r:Reply)
        ensures stopped(final(dir).reads(),final(io).calls(),old(dir).reads().len() as int,old(io).calls().len() as int,fd,parent_fd,path@,r),
    {
        let ghost i=dir.reads().len() as int;
        let ghost j=io.calls().len() as int;
        loop
            invariant i==old(dir).reads().len(),j==old(io).calls().len(),dir.reads().len()>=i, dir.reads().len()-i==io.calls().len()-j,
                earlier(dir.reads(),io.calls(),i,j,dir.reads().len()-i,fd),
            decreases dir.remaining(),
        {
            let ghost old_reads=dir.reads();
            let ghost old_calls=io.calls();
            let sample=dir.next();
            proof { assert(dir.reads().drop_last() =~= old_reads); }
            proof {preserve(old_reads,dir.reads(),old_calls,io.calls(),i,j,fd);}
            let Some(sample)=sample else {
                let r=finish(io,parent_fd,path);
                proof {preserve(old_reads,dir.reads(),old_calls,io.calls(),i,j,fd);}
                return r
            };
            let child=sample?;
            let result=dispatch(io,fd,&child);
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

    pub(in crate::scratch_lease) trait Open {
        spec fn request(&self)->(i32,Seq<u8>,u32,Result<i32,i32>);
        spec fn streams(&self)->Seq<(i32,Reply)>;
        fn openat_retry(&mut self,base:i32,path:&[u8],flags:u32)->(r:Result<i32,i32>)
            ensures final(self).request()==(base,path@,flags,r), final(self).streams()==old(self).streams(),
                r matches Ok(slot) ==> slot>=0;
        fn fdopendir(&mut self,fd:i32)->(r:Reply)
            requires fd>=0,
            ensures final(self).request()==old(self).request(), final(self).streams()==old(self).streams().push((fd,r));
    }
    spec fn flags()->u32 { OFlags::CLOEXEC|OFlags::RDONLY|OFlags::NOFOLLOW|OFlags::DIRECTORY }
    fn probe<K:Open>(kernel:&mut K,parent_fd:Option<i32>,p:&[u8])->(r:Result<i32,i32>)
        ensures final(kernel).request()==(parent_fd.unwrap_or(AT_FDCWD),p@,flags(),r),final(kernel).streams()==old(kernel).streams(),
            r matches Ok(slot) ==> slot>=0,
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_open.rs"))}
    spec fn walked<K:Open,S:Children,A:Actions>(prior:K,next:K,from:S,to:S,before:A,after:A,parent_fd:Option<i32>,path:Seq<u8>,r:Reply)->bool {
        &&& next.request().0==parent_fd.unwrap_or(AT_FDCWD)
        &&& next.request().1==path
        &&& next.request().2==flags()
        &&& match next.request().3 {
                Err(e)=>next.streams()==prior.streams() && to==from && (
                    if (e==ENOTDIR || e==ELOOP) && parent_fd is Some {
                        after.calls()==before.calls().push(Call{base:parent_fd.unwrap(),name:path,op:Operation::Unlink(0),reply:r})
                    } else { after==before && r==Err(e) }
                ),
                Ok(slot)=>next.streams()==prior.streams().push((slot,next.streams().last().1)) && match next.streams().last().1 {
                    Err(e)=>to==from && after==before && r==Err(e),
                    Ok(())=>stopped(to.reads(),after.calls(),from.reads().len() as int,before.calls().len() as int,slot,parent_fd,path,r),
                },
            }
    }
    fn walk<K:Open,S:Children,A:Actions>(kernel:&mut K,dir:&mut S,io:&mut A,parent_fd:Option<i32>,path:&[u8])->(r:Reply)
        ensures walked(*old(kernel),*final(kernel),*old(dir),*final(dir),*old(io),*final(io),parent_fd,path@,r),
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_walk.rs"))}

    spec fn root_result<K:Open,S:Children,A:Actions>(status:(Location,Result<Stat,i32>),prior:K,next:K,from:S,to:S,before:A,after:A,path:Seq<u8>,r:Reply)->bool {
        status.0==Location::Path(path) && match status.1 {
            Err(e)=>prior==next && from==to && before==after && r==Err(e),
            Ok(s) if s.mode & 0o170000 == 0o120000 => prior==next && from==to &&
                after.calls()==before.calls().push(Call{base:AT_FDCWD,name:path,op:Operation::UnlinkPath,reply:r}),
            Ok(_)=>walked(prior,next,from,to,before,after,None,path,r),
        }
    }
    fn root_remove<T:PathStatus,K:Open,S:Children,A:Actions>(status:&mut T,kernel:&mut K,dir:&mut S,io:&mut A,p:&[u8])->(r:Reply)
        ensures root_result(final(status).sampled(),*old(kernel),*final(kernel),*old(dir),*final(dir),*old(io),*final(io),p@,r),
    {include!(concat!(env!("RUST_SCRATCH"),"/remove_root.rs"))}
    struct Named<'a> {path:&'a [u8]}
    impl Named<'_> {
        fn remove<T:PathStatus,K:Open,S:Children,A:Actions>(&self,status:&mut T,kernel:&mut K,dir:&mut S,io:&mut A)->(r:Reply)
            ensures root_result(final(status).sampled(),*old(kernel),*final(kernel),*old(dir),*final(dir),*old(io),*final(io),self.path@,r),
        {include!(concat!(env!("RUST_SCRATCH"),"/remove_named.rs"))}
    }
}

#[path = "scratch_tree.rs"]
pub(in crate::scratch_lease) mod tree;
