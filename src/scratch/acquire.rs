//! Acquire the lock on the expected private directory before preparing its contents.

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use super::{
    ScratchAcquireError, ScratchDirectory, binding, bytes, cursor::directory_status, effective_uid,
    lock_slot, mkdir, open_directory, prepare, prepare_locked,
};
use crate::file_identity::{FileIdentity, same_identity};
#[cfg(not(verus_keep_ghost))]
use crate::unix_path::absolute;
use prepare::ScratchFailure;
#[cfg(not(verus_keep_ghost))]
use std::{
    convert::identity as os, fs::File as Owner, io::Error, mem::drop as close_owned, path::PathBuf,
};

pub(crate) const ENOENT: i32 = 2;
pub(crate) const EEXIST: i32 = 17;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures native_commit::retains(old(io),final(io)),attempted(old(io),final(io),target,path@,r),
))]
pub(super) fn open_candidate<#[cfg(verus_keep_ghost)] K: Linux + native_mkdir::Kernel>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &[u8],
) -> Result<Option<Owner>, Error> {
    match with_actor!((io, target), mkdir(path, 0o700)) {
        Err(e) if e.raw_os_error() != Some(EEXIST) => return Err(e),
        _ => {}
    }
    proof_decl! { let ghost made = *io; }
    let opened = with_actor!((io, target), open_directory(None, path));
    proof! { native_commit::retain(old(io),&made,&*io); }
    match opened {
        Ok(dir) => Ok(Some(dir)),
        Err(e) => {
            let error = os(e);
            if error.raw_os_error() == Some(ENOENT) {
                Ok(None)
            } else {
                Err(error)
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(marker => ensures marker@ == b".tool-wrapper"@,))]
pub(crate) fn default_marker() -> &'static [u8] {
    b".tool-wrapper"
}

pub(crate) struct Directory {
    pub identity: FileIdentity,
    pub uid: u32,
    pub mode: u32,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(directory_fields), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == directory_fields(dev,ino,uid,mode),))]
pub(crate) fn directory(dev: u64, ino: u64, uid: u32, mode: u32) -> Directory {
    Directory {
        identity: (dev, ino),
        uid,
        mode,
    }
}

verus! {
    spec fn cuts(path: Seq<u8>, start: int, end: int) -> bool {
        &&& 0 <= start <= end <= path.len()
        &&& (end == 0 || path[end - 1] != b'/')
        &&& (start == 0 || path[start - 1] == b'/')
        &&& forall|i: int| end <= i < path.len() ==> #[trigger] path[i] == b'/'
        &&& forall|i: int| start <= i < end ==> #[trigger] path[i] != b'/'
    }

    proof fn unique(path: Seq<u8>, start: int, end: int, other_start: int, other_end: int)
        requires cuts(path,start,end), cuts(path,other_start,other_end),
        ensures (start,end) == (other_start,other_end),
    {}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Some(bytes) => exists|start: int, end: int| #[trigger] cuts(path@,start,end)
        && bytes@ == path@.take(end) && prepare::component(path@.subrange(start,end)),
    None => forall|start: int, end: int| #[trigger] cuts(path@,start,end) ==>
        !prepare::component(path@.subrange(start,end)),
},))]
fn directory_entry(path: &[u8]) -> Option<&[u8]> {
    let mut end = path.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant end <= path.len(),
        forall|i: int| end <= i < path.len() ==> #[trigger] path@[i] == b'/', decreases end,))]
    while end > 0 && path[end - 1] == b'/' {
        end -= 1;
    }
    let mut start = end;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= end <= path.len(),
        forall|i: int| start <= i < end ==> #[trigger] path@[i] != b'/', decreases start,))]
    while start > 0 && path[start - 1] != b'/' {
        start -= 1;
    }
    let named = prepare::marker_component(&path[start..end]);
    proof! {
        assert(cuts(path@, start as int, end as int));
        if !named {
            assert forall|s: int, e: int| #[trigger] cuts(path@,s,e) implies
                !prepare::component(path@.subrange(s,e)) by {
                unique(path@, start as int, end as int, s, e);
            }
        }
    }
    if named { Some(&path[..end]) } else { None }
}

verus! {
    spec fn anchored(input:Seq<u8>,reads:Seq<Result<Seq<u8>,i32>>,path:PathBuf,r:Result<(),ScratchFailure<Error>>)->bool {
        if r==Err(ScratchFailure::InvalidDirectoryPath) {
            &&& path@==input && reads.len()==0
            &&& forall|s:int,e:int| #[trigger] cuts(input,s,e) ==> !prepare::component(input.subrange(s,e))
        } else {
            exists|s:int,e:int| #[trigger] cuts(input,s,e) && prepare::component(input.subrange(s,e)) &&
                match r {
                    Ok(())=>coordinates::resolution(input.take(e),reads,Ok(path)) && coordinates::final_name(path@,input.subrange(s,e)),
                    Err(ScratchFailure::Io(Error::Os(errno)))=>path@==input &&
                        coordinates::resolution(input.take(e),reads,Err(coordinates::ResolveError::CurrentDirectory(errno))),
                    _=>false,
                }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(cwd).observations().len()==0,
    ensures anchored(old(path)@,final(cwd).observations(),*final(path),r), cwd_effect(*old(cwd),*final(cwd)),
))]
fn anchor<#[cfg(verus_keep_ghost)] C: CwdKernel>(
    #[cfg(verus_keep_ghost)] cwd: &mut Cwd<C>,
    path: &mut PathBuf,
) -> Result<(), ScratchFailure<Error>> {
    let entry = directory_entry(bytes(path)).ok_or(ScratchFailure::InvalidDirectoryPath)?;
    proof_decl! {
        let ghost (at,end)=choose|s:int,e:int| #[trigger] cuts(path@,s,e) && entry@==path@.take(e) && prepare::component(path@.subrange(s,e));
    }
    proof! {
        assert(entry@.skip(at) =~= path@.subrange(at,end));
        if at>0 { assert(entry@[at-1]==path@[at-1]); }
    }
    match absolute(
        #[cfg(verus_keep_ghost)]
        cwd,
        entry,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(at)),
    ) {
        Ok(anchored) => {
            *path = anchored;
            Ok(())
        }
        Err(e) => Err(ScratchFailure::Io(os(e))),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(permitted)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (directory.uid == owner && directory.mode & 0o777 == 0o700),
))]
fn private(directory: &Directory, owner: u32) -> bool {
    directory.uid == owner && directory.mode & 0o777 == 0o700
}

// Each successful sample identifies the opened description. Neither the
// owner nor the permissions are assumed to survive a blocking flock.
verus! {
    struct Request { target:Target, path:Seq<u8>, owner:u32, marker:Seq<u8> }
    type Decision=Result<bool,ScratchFailure<Error>>;
    type Outcome=Result<Option<Owner>,ScratchFailure<Error>>;
    type Sample=Result<FileIdentity,ScratchFailure<Error>>;

    spec fn admitted<K:Rebindings>(start:&K,end:&K,h:Owner,owner:u32,r:Sample)->bool {
        &&& status::preserved(start,end)
        &&& r matches Ok(id) ==> id==crate::file_identity::inode(h.description())
        &&& exists|reply| #[trigger] status_for(start,end,h,reply) && r==match reply {
            Err(e)=>Err(ScratchFailure::Io(e)),
            Ok(d) if permitted(&d,owner)=>Ok(d.identity),
            Ok(_)=>Err(ScratchFailure::UnsafeDirectory),
        }
    }

    spec fn checked<K:Rebindings>(start:&K,end:&K,target:Target,path:Seq<u8>,owner:u32,h:Owner,r:Decision)->bool {
        exists|sample:K,first| #[trigger] admitted(start,&sample,h,owner,first) && match first {
            Err(e)=>*end==sample && r==Err(e),
            Ok(_)=>exists|locked:K,lock| #[trigger] locked_slot(&sample,&locked,target,h,lock) && match lock {
                Err(e)=>*end==locked && r==Err(ScratchFailure::Io(e)),
                Ok(())=>rechecked(&locked,end,target,path,owner,h,r),
            },
        }
    }

    spec fn rechecked<K:Rebindings>(locked:&K,end:&K,target:Target,path:Seq<u8>,owner:u32,h:Owner,r:Decision)->bool {
        exists|sample:K,last| #[trigger] admitted(locked,&sample,h,owner,last) && match last {
            Err(e)=>*end==sample && r==Err(e),
            Ok(id)=>live(descriptor_view(&sample),h) &&
                exists|found| #[trigger] binding_observed(&sample,end,target,path,found) &&
                r==match found {
                    Err(e)=>Err(ScratchFailure::Io(e)),
                    Ok(current)=>Ok(current==Some(id)),
                },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires live(descriptor_view(old(io)),*dir),
    ensures admitted(old(io),final(io),*dir,owner,r),
))]
fn inspect<#[cfg(verus_keep_ghost)] K: Rebindings>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    dir: &Owner,
    owner: u32,
) -> Result<FileIdentity, ScratchFailure<Error>> {
    let status = with_actor!(io, directory_status(dir))?;
    if private(&status, owner) {
        Ok(status.identity)
    } else {
        Err(ScratchFailure::UnsafeDirectory)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires live(descriptor_view(old(io)),*dir), !path@.contains(0u8),
    ensures status::preserved(old(io),final(io)), checked(old(io),final(io),target,path@,owner,*dir,r),
        r==Ok(false) ==> exists|sample:K,id| #[trigger] binding_observed(&sample,final(io),target,path@,Ok(id))
            && live(descriptor_view(&sample),*dir) && native_commit::retains(old(io),&sample)
            && id!=Some(crate::file_identity::inode(dir.description())),
))]
fn check<#[cfg(verus_keep_ghost)] K: Rebindings>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &[u8],
    dir: &Owner,
    owner: u32,
) -> Result<bool, ScratchFailure<Error>> {
    with_actor!(io, inspect(dir, owner))?;
    with_actor!((io, target), lock_slot(dir))?;
    proof_decl! { let ghost locked = *io; }
    let id = with_actor!(io, inspect(dir, owner))?;
    let found = with_actor!((io, target), binding(path));
    let result = match found {
        Ok(Some(current)) => Ok(same_identity(id, current)),
        Ok(None) => Ok(false),
        Err(e) => Err(ScratchFailure::Io(e)),
    };
    proof! { assert(rechecked(&locked,&*io,target,path@,owner,*dir,result)); }
    result
}

verus! {
    // A successful check authorizes the listing. All other exits leave
    // the directory untouched and stop at the final observation.
    spec fn evaluated<K:Rebindings+ReadDirectory>(
        opened:&K,done:&K,q:Request,h:Owner,r:Decision,
    )->bool {
        exists|seen:K,decision| #[trigger] checked(opened,&seen,q.target,q.path,q.owner,h,decision)
            && match decision {
                Ok(true)=>exists|list,report| #[trigger] prepared(&seen,done,h,q.owner,q.marker,list,report)
                    && r==match report {Ok(())=>Ok(true),Err(e)=>Err(e)},
                _=>*done==seen && r==decision,
            }
    }

    spec fn finished<K:Rebindings+ReadDirectory>(
        opened:&K,end:&K,q:Request,h:Owner,r:Outcome,
    )->bool {
        exists|done:K,decision| #[trigger] evaluated(opened,&done,q,h,decision) &&
            match decision {
                Ok(true)=>*end==done && r==Ok(Some(h)),
                _=>live(descriptor_view(&done),h) && returned_close(&done,end,q.target,h) &&
                    descriptor_view(end)==descriptor_view(&done).remove(h.slot()) &&
                    r==match decision {Ok(_)=>Ok(None),Err(e)=>Err(e)},
            }
    }

    spec fn attempt<K:Rebindings+ReadDirectory>(start:&K,end:&K,q:Request,r:Outcome)->bool {
        exists|opened:K,reply| #[trigger] attempted(start,&opened,q.target,q.path,reply) &&
            match reply {
                Ok(Some(h))=>finished(&opened,end,q,h,r),
                Ok(None)=>*end==opened && r==Ok(None),
                Err(error)=>*end==opened && r==Err(ScratchFailure::Io(error)),
            }
    }

    spec fn retained<K:Physical>(start:&K,end:&K,r:Outcome)->bool {
        let prior=descriptor_view(start);
        &&& end.returning_context() && native_commit::retains(start,end)
        &&& match r {
            Ok(Some(h))=>fresh(prior,h) && live(descriptor_view(end),h) && descriptor_view(end)==prior.insert(
                h.slot(),Descriptor{description:h.description(),close_on_exec:true}),
            _=>descriptor_view(end)==prior,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(io) matches Some(k) && k.returning_context(), prepare::component(marker@),
    ensures *final(io) matches Some(end) && {
        let start=old(io).unwrap();
        &&& retained(&start,&end,r)
        &&& attempt(&start,&end,Request{target,path:path@,owner,marker:marker@},r)
        &&& r==Ok(None) ==> end.left(target,path@)<start.left(target,path@)
        &&& r matches Ok(Some(_)) ==> !path@.contains(0u8)
        &&& r!=Err(ScratchFailure::InvalidMarkerName) && r!=Err(ScratchFailure::InvalidDirectoryPath)
    },
))]
fn try_once<#[cfg(verus_keep_ghost)] K: Rebindings + ReadDirectory>(
    #[cfg(verus_keep_ghost)] io: &mut Option<K>,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &[u8],
    owner: u32,
    marker: &[u8],
) -> Result<Option<Owner>, ScratchFailure<Error>> {
    proof_decl! { let ghost start=old(io).unwrap(); let ghost q=Request{target,path:path@,owner,marker:marker@}; }
    let reply = with_actor!((io.as_mut().unwrap(), target), open_candidate(path));
    proof_decl! { let ghost opened=io.unwrap(); }
    proof! { assert(attempted(&start,&opened,q.target,q.path,reply)); }
    let Some(dir) = reply? else {
        proof! { io.unwrap().missed(&start,target,path@); }
        return Ok(None);
    };
    let decision = with_actor!((io.as_mut().unwrap(), target), check(path, &dir, owner));
    proof_decl! { let ghost seen=io.unwrap(); }
    #[cfg(verus_keep_ghost)]
    let mut receipt = verus_exec_expr!(Ghost(None));
    let result = match decision {
        Ok(true) => {
            let p = with_actor!(
                (io, target, &mut receipt),
                prepare_locked(&dir, owner, marker)
            );
            proof! { assert(prepared(&seen,&io.unwrap(),dir,q.owner,q.marker,receipt@,p)); }
            match p {
                Ok(()) => Ok(true),
                Err(e) => Err(e),
            }
        }
        other => other,
    };
    proof_decl! { let ghost done=io.unwrap(); }
    proof! {
        native_commit::retain(&opened,&seen,&done);
        native_commit::retain(&start,&opened,&done);
        assert(checked(&opened,&seen,q.target,q.path,q.owner,dir,decision));
        assert(evaluated(&opened,&done,q,dir,result));
    }
    match result {
        Ok(true) => Ok(Some(dir)),
        _ => {
            with_actor!((io.as_mut().unwrap(), target), close_owned(dir));
            proof! {
                let end=io.unwrap();
                native_commit::retain(&start,&done,&end);
                assert(descriptor_view(&end) =~= descriptor_view(&start));
                if result==Ok(false) {
                    let (sample,id)=choose|sample:K,id| #[trigger] binding_observed(&sample,&done,target,path@,Ok(id))
                        && live(descriptor_view(&sample),dir) && native_commit::retains(&opened,&sample)
                        && id!=Some(crate::file_identity::inode(dir.description()));
                    end.retired(&start,&opened,&sample,&done,target,path@,dir,id);
                }
            }
            result?;
            Ok(None)
        }
    }
}

// Only the boundaries of retries need to be retained. Each adjacent pair
// determines a complete failed attempt on the same anchored path.
verus! {
    spec fn retries<K:Rebindings+ReadDirectory>(start:&K,end:&K,q:Request,prior:Seq<K>)->bool
        decreases prior.len(),
    {
        if prior.len()==0 {*start==*end} else {
            &&& retries(start,&prior.last(),q,prior.drop_last())
            &&& attempt(&prior.last(),end,q,Ok(None))
            &&& retained(&prior.last(),end,Ok(None))
        }
    }

    type LeaseResult=Result<Owner,ScratchFailure<Error>>;

    spec fn leased<K:Rebindings+ReadDirectory>(start:&K,end:&K,q:Request,r:LeaseResult)->bool {
        let outcome=match r {Ok(h)=>Ok(Some(h)),Err(e)=>Err(e)};
        &&& retained(start,end,outcome)
        &&& r is Ok ==> !q.path.contains(0u8)
        &&& r!=Err(ScratchFailure::InvalidMarkerName) && r!=Err(ScratchFailure::InvalidDirectoryPath)
        &&& exists|prior:Seq<K>,last:K| #[trigger] retries(start,&last,q,prior)
            && attempt(&last,end,q,outcome)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(io) matches Some(k) && k.returning_context(), prepare::component(marker@),
    ensures *final(io) matches Some(end) && leased(&old(io).unwrap(),&end,Request{target,path:path@,owner,marker:marker@},r),
))]
fn lease<#[cfg(verus_keep_ghost)] K: Rebindings + ReadDirectory>(
    #[cfg(verus_keep_ghost)] io: &mut Option<K>,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &[u8],
    owner: u32,
    marker: &[u8],
) -> Result<Owner, ScratchFailure<Error>> {
    proof_decl! {
        let ghost start=old(io).unwrap();
        let ghost q=Request{target,path:path@,owner,marker:marker@};
        let ghost mut prior:Seq<K>=Seq::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start==old(io).unwrap(), q==(Request{target,path:path@,owner,marker:marker@}),
            io.is_some(), retries(&start,&io.unwrap(),q,prior),
            retained(&start,&io.unwrap(),Ok(None)), prepare::component(marker@),
        decreases io.unwrap().left(target,path@),
    ))]
    loop {
        proof_decl! { let ghost last=io.unwrap(); }
        let attempt = with_actor!((io, target), try_once(path, owner, marker));
        proof! { native_commit::retain(&start,&last,&io.unwrap()); }
        if let Some(dir) = attempt? {
            return Ok(dir);
        }
        proof! {
            assert(prior.push(last).drop_last() =~= prior);
            prior=prior.push(last);
        }
    }
}

verus! {
    type Acquired=Result<ScratchDirectory,ScratchAcquireError>;
    pub(super) closed spec fn acquisition<K:Rebindings+ReadDirectory,C:CwdKernel>(start:&K,end:&K,cwd:&Cwd<C>,after:&Cwd<C>,
        input:Seq<u8>,owner:u32,marker:Seq<u8>,r:Acquired)->bool {
        let (path,reply)=match r {
            Ok(dir)=>(dir.path,Ok(dir.lease.unwrap())),
            Err(e)=>(e.path,Err(e.reason)),
        };
        &&& cwd_effect(*cwd,*after) && after.first_capture()
        &&& r matches Ok(dir) ==> dir.lease is Some && public::holds_owner(end,Some(dir)) && public::release_spelling(Some(dir))
        &&& if !prepare::component(marker) {
            &&& *start==*end && *cwd==*after && path@==input && reply==Err(ScratchFailure::InvalidMarkerName)
        } else if anchored(input,after.observations(),path,Ok(())) {
            leased(start,end,Request{target:C::libc(),path:path@,owner,marker},reply)
        } else {
            &&& *start==*end && path@==input
            &&& reply matches Err(e) && anchored(input,after.observations(),path,Err(e))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(io) matches Some(k) && k.returning_context(),
        old(cwd).observations().len()==0, old(cwd).unused(), C::libc()==target,
    ensures *final(io) matches Some(end) && acquisition(&old(io).unwrap(),&end,old(cwd),final(cwd),path@,uid.effective(),
        match supplied {Some(name)=>name@,None=>b".tool-wrapper"@},r),
        r matches Ok(dir) ==> public::holds_owner(&final(io).unwrap(),Some(dir)) && public::release_spelling(Some(dir)),
))]
pub(super) fn acquire_bytes<
    #[cfg(verus_keep_ghost)] K: Rebindings + ReadDirectory,
    #[cfg(verus_keep_ghost)] C: CwdKernel,
    #[cfg(verus_keep_ghost)] U: Credentials,
>(
    #[cfg(verus_keep_ghost)] io: &mut Option<K>,
    #[cfg(verus_keep_ghost)] target: Target,
    #[cfg(verus_keep_ghost)] cwd: &mut Cwd<C>,
    #[cfg(verus_keep_ghost)] uid: &U,
    mut path: PathBuf,
    supplied: Option<&[u8]>,
) -> Result<ScratchDirectory, ScratchAcquireError> {
    let owner = with_actor!(uid, effective_uid());
    let marker = match supplied {
        Some(name) => name,
        None => default_marker(),
    };
    if !prepare::marker_component(marker) {
        proof! { Cwd::<C>::first_effect(*old(cwd),*cwd); }
        return Err(ScratchAcquireError {
            path,
            reason: ScratchFailure::InvalidMarkerName,
        });
    }
    let resolution = with_actor!(cwd, anchor(&mut path));
    proof! { Cwd::<C>::first_effect(*old(cwd),*cwd); }
    if let Err(reason) = resolution {
        return Err(ScratchAcquireError { path, reason });
    }
    match with_actor!((io, target), lease(bytes(&path), owner, marker)) {
        Ok(lease) => {
            let dir = ScratchDirectory {
                path,
                lease: Some(lease),
            };
            proof! { public::handoff(&io.unwrap(),dir); }
            Ok(dir)
        }
        Err(reason) => Err(ScratchAcquireError { path, reason }),
    }
}
