//! Acquire the lock on the expected private directory before preparing its contents.

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use super::{
    ScratchAcquireError, ScratchDirectory, bytes,
    cursor::{self, binding, directory_status},
    effective_uid, lock_slot, mkdir, open_directory, prepare,
};
use crate::file_identity::same_file;
use crate::unix_path::absolute;
use prepare::ScratchFailure;
use std::fs::Metadata;
use std::os::unix::fs::MetadataExt;
#[cfg(not(verus_keep_ghost))]
use std::{fs::File as Owner, io::Error, mem::drop as close_owned, path::PathBuf};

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
        Err(e) if e.raw_os_error() == Some(ENOENT) => Ok(None),
        Err(e) => Err(e),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(marker => ensures marker@ == b".tool-wrapper"@,))]
pub(crate) fn default_marker() -> &'static [u8] {
    b".tool-wrapper"
}

verus! {
    spec fn cuts(path: Seq<u8>, start: int, end: int) -> bool {
        &&& 0 <= start <= end <= path.len()
        &&& (end == 0 || path[end - 1] != b'/')
        &&& (start == 0 || path[start - 1] == b'/')
        &&& forall|i: int| end <= i < path.len() ==> #[trigger] path[i] == b'/'
        &&& forall|i: int| start <= i < end ==> #[trigger] path[i] != b'/'
    }

    spec fn anchored(input:Seq<u8>,reads:Seq<Result<Seq<u8>,i32>>,path:PathBuf,r:Result<(),ScratchFailure<Error>>)->bool {
        if r==Err(ScratchFailure::InvalidDirectoryPath) {
            &&& path_bytes(&path)==input && reads.len()==0
            &&& forall|s:int,e:int| #[trigger] cuts(input,s,e) ==> !prepare::component(input.subrange(s,e))
        } else {
            exists|s:int,e:int| #[trigger] cuts(input,s,e) && prepare::component(input.subrange(s,e)) &&
                match r {
                    Ok(())=>coordinates::resolved_bytes(input.take(e),reads)==Some(Ok(path_bytes(&path))) && coordinates::final_name(path_bytes(&path),input.subrange(s,e)),
                    Err(ScratchFailure::Io(error))=>io_errno(&error) matches Some(errno) && path_bytes(&path)==input &&
                        coordinates::resolved_bytes(input.take(e),reads)==Some(Err(coordinates::ResolveError::CurrentDirectory(errno))),
                    _=>false,
                }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(cwd)@.len()==0,
    ensures anchored(path_bytes(old(path)),final(cwd)@,*final(path),r),
        one_sample(final(cwd)@),
))]
fn anchor(
    #[cfg(verus_keep_ghost)] cwd: &mut Ghost<crate::public_files::Samples>,
    path: &mut PathBuf,
) -> Result<(), ScratchFailure> {
    let input = bytes(path.as_path());
    let mut end = input.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant end <= input.len(),
        forall|i: int| end <= i < input.len() ==> #[trigger] input@[i] == b'/', decreases end,))]
    while end > 0 && input[end - 1] == b'/' {
        end -= 1;
    }
    let mut start = end;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant start <= end <= input.len(),
        forall|i: int| start <= i < end ==> #[trigger] input@[i] != b'/', decreases start,))]
    while start > 0 && input[start - 1] != b'/' {
        start -= 1;
    }
    proof! { assert(cuts(input@,start as int,end as int)); }
    if !prepare::marker_component(&input[start..end]) {
        proof! {
            assert forall|s:int,e:int| #[trigger] cuts(input@,s,e) implies !prepare::component(input@.subrange(s,e)) by {
                assert(s==start && e==end);
            }
        }
        return Err(ScratchFailure::InvalidDirectoryPath);
    }
    let entry = &input[..end];
    proof! {
        assert(entry@.skip(start as int) =~= input@.subrange(start as int,end as int));
        if start>0 { assert(entry@[start-1]==input@[start-1]); }
        coordinates::scratch_name(entry@,start as int);
    }
    let result = absolute(
        entry,
        #[cfg(verus_keep_ghost)]
        cwd,
    );
    proof! {
        let reports=cwd@;
        coordinates::resolution_samples(entry@,reports,coordinates::resolved_bytes(entry@,reports)->Some_0);
    }
    *path = result?;
    Ok(())
}

// Each successful sample identifies the opened description. Neither the
// owner nor the permissions are assumed to survive a blocking flock.
verus! {
    struct Request { target:Target, path:Seq<u8>, owner:u32, marker:Seq<u8> }
    type Decision=Result<bool,ScratchFailure<Error>>;
    type Outcome=Result<Option<Owner>,ScratchFailure<Error>>;
    type Sample=Result<Metadata,ScratchFailure<Error>>;

    spec fn admitted<K:Rebindings>(start:&K,end:&K,h:Owner,owner:u32,r:Sample)->bool {
        &&& status::preserved(start,end)
        &&& r matches Ok(d) ==> identity(&d)==crate::file_identity::inode(h.description())
        &&& exists|reply| #[trigger] status_for(start,end,h,reply) && r==match reply {
            Err(e)=>Err(ScratchFailure::Io(e)),
            Ok(d) if metadata_fields(&d).uid==owner && metadata_fields(&d).mode & 0o777 == 0o700=>Ok(d),
            Ok(_)=>Err(ScratchFailure::UnsafeDirectory),
        }
    }

    spec fn evaluated<K:Rebindings+ReadDirectory>(start:&K,end:&K,target:Target,path:Seq<u8>,owner:u32,marker:Seq<u8>,h:Owner,r:Decision)->bool {
        exists|sample:K,first| #[trigger] admitted(start,&sample,h,owner,first) && match first {
            Err(e)=>*end==sample && r==Err(e),
            Ok(_)=>exists|locked:K,lock| #[trigger] locked_slot(&sample,&locked,target,h,lock) && match lock {
                Err(e)=>*end==locked && r==Err(ScratchFailure::Io(e)),
                Ok(())=>rechecked(&locked,end,path,owner,marker,h,r),
            },
        }
    }

    // Only a match on the rechecked directory authorizes a listing.
    spec fn rechecked<K:Rebindings+ReadDirectory>(locked:&K,end:&K,path:Seq<u8>,owner:u32,marker:Seq<u8>,h:Owner,r:Decision)->bool {
        exists|sample:K,last| #[trigger] admitted(locked,&sample,h,owner,last) && match last {
            Err(e)=>*end==sample && r==Err(e),
            Ok(dir)=>live(current_slots(&sample),h) &&
                exists|seen:K,found| #[trigger] binding_observed(&sample,&seen,path,found) && match found {
                    Ok(Some(m)) if identity(&m)==identity(&dir)=>
                        exists|report| #[trigger] prepared(&seen,end,h,owner,marker,report)
                            && r==match report {Ok(())=>Ok(true),Err(e)=>Err(e)},
                    Ok(_)=>seen==*end && r==Ok(false),
                    Err(e)=>seen==*end && r==Err(ScratchFailure::Io(e)),
                },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires live(current_slots(old(io)),*dir),
    ensures admitted(old(io),final(io),*dir,owner,r),
))]
fn inspect<#[cfg(verus_keep_ghost)] K: Rebindings>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    dir: &Owner,
    owner: u32,
) -> Result<Metadata, ScratchFailure<Error>> {
    let status = with_actor!(io, directory_status(dir))?;
    if status.uid() == owner && status.mode() & 0o777 == 0o700 {
        Ok(status)
    } else {
        Err(ScratchFailure::UnsafeDirectory)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).returning_context(), live(current_slots(old(io)),*dir), prepare::component(marker@),
    ensures prepared(old(io),final(io),*dir,owner,marker@,r),
))]
pub(super) fn prepare_locked<#[cfg(verus_keep_ghost)] K: ReadDirectory>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    dir: &Owner,
    owner: u32,
    marker: &[u8],
) -> Result<(), ScratchFailure<Error>> {
    let (mut entries, directory) = cursor::open(dir)?;
    let path = cursor::marker_path(directory.as_path(), marker);
    #[cfg(not(verus_keep_ghost))]
    let raw = path.symlink_metadata();
    #[cfg(verus_keep_ghost)]
    let (raw, mut list) = io.marker(&entries, dir, path.as_path(), owner, marker);
    let result = prepare::prepare(
        #[cfg(verus_keep_ghost)]
        &mut list,
        &mut entries,
        path.as_path(),
        cursor::lookup(raw),
        marker,
        owner,
    );
    #[cfg(verus_keep_ghost)]
    verus_exec_expr!(io.close_read_directory(entries, Ghost(*dir), list, Ghost(result)));
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires live(current_slots(old(io)),*dir), !path@.contains(0u8),
        old(io).returning_context(),prepare::component(marker@),
    ensures native_commit::retains(old(io),final(io)),native_commit::current_slots(final(io))==native_commit::current_slots(old(io)),
        final(io).returning_context(),evaluated(old(io),final(io),target,path@,owner,marker@,*dir,r),
        r!=Err(ScratchFailure::InvalidMarkerName) && r!=Err(ScratchFailure::InvalidDirectoryPath),
        r==Ok(false) ==> exists|sample:K,id| #[trigger] binding_observed(&sample,final(io),path@,Ok(id))
            && live(current_slots(&sample),*dir) && native_commit::retains(old(io),&sample)
            && !(id matches Some(m) && identity(&m)==crate::file_identity::inode(dir.description())),
))]
fn prepare_candidate<#[cfg(verus_keep_ghost)] K: Rebindings + ReadDirectory>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &[u8],
    dir: &Owner,
    owner: u32,
    marker: &[u8],
) -> Result<bool, ScratchFailure<Error>> {
    with_actor!(io, inspect(dir, owner))?;
    with_actor!((io, target), lock_slot(dir))?;
    let sample = with_actor!(io, inspect(dir, owner))?;
    proof_decl! {let ghost checked=*io;}
    let Some(current) = with_actor!(io, binding(path))? else {
        return Ok(false);
    };
    if !same_file(&sample, &current) {
        return Ok(false);
    }
    proof_decl! {let ghost seen=*io;}
    let result = with_actor!(io, prepare_locked(dir, owner, marker));
    proof! {
        native_commit::retain(old(io),&seen,&*io);
        assert(binding_observed(&checked,&seen,path@,Ok(Some(current))));
    }
    result?;
    Ok(true)
}

verus! {
    spec fn finished<K:Rebindings+ReadDirectory>(
        opened:&K,end:&K,q:Request,h:Owner,r:Outcome,
    )->bool {
        exists|done:K,decision| #[trigger] evaluated(opened,&done,q.target,q.path,q.owner,q.marker,h,decision) &&
            match decision {
                Ok(true)=>*end==done && r==Ok(Some(h)),
                _=>live(current_slots(&done),h) && returned_close(&done,end,q.target,h) &&
                    current_slots(end)==current_slots(&done).remove(h.slot()) &&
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
        let prior=current_slots(start);
        &&& end.returning_context() && native_commit::retains(start,end)
        &&& match r {
            Ok(Some(h))=>fresh(prior,h) && live(current_slots(end),h) && current_slots(end)==prior.insert(
                h.slot(),Descriptor{description:h.description(),close_on_exec:true,..current_slots(end)[h.slot()]}),
            _=>current_slots(end)==prior,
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
    requires old(io).returning_context(), prepare::component(marker@),
    ensures leased(old(io),final(io),Request{target,path:path@,owner,marker:marker@},r),
))]
fn lease<#[cfg(verus_keep_ghost)] K: Rebindings + ReadDirectory>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    path: &[u8],
    owner: u32,
    marker: &[u8],
) -> Result<Owner, ScratchFailure<Error>> {
    proof_decl! {
        let ghost start=*old(io);
        let ghost q=Request{target,path:path@,owner,marker:marker@};
        let ghost mut prior:Seq<K>=Seq::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start==*old(io), q==(Request{target,path:path@,owner,marker:marker@}),
            retries(&start,&*io,q,prior),
            retained(&start,&*io,Ok(None)), prepare::component(marker@),
        decreases io.left(target,path@),
    ))]
    loop {
        proof_decl! { let ghost last=*io; }
        let reply = with_actor!((io, target), open_candidate(path));
        proof_decl! { let ghost opened=*io; }
        proof! {
            assert(attempted(&last,&opened,q.target,q.path,reply));
            native_commit::retain(&start,&last,&opened);
        }
        if let Some(dir) = reply? {
            let result = with_actor!((io, target), prepare_candidate(path, &dir, owner, marker));
            proof_decl! { let ghost done=*io; }
            proof! {
                native_commit::retain(&last,&opened,&done);
                native_commit::retain(&start,&last,&done);
                assert(evaluated(&opened,&done,q.target,q.path,q.owner,q.marker,dir,result));
            }
            if matches!(result, Ok(true)) {
                return Ok(dir);
            }
            with_actor!((io, target), close_owned(dir));
            proof! {
                native_commit::retain(&last,&done,&*io);
                native_commit::retain(&start,&last,&*io);
                assert(current_slots(io) =~= current_slots(&last));
            }
            result?;
            proof! {
                let (sample,id)=choose|sample:K,id| #[trigger] binding_observed(&sample,&done,path@,Ok(id))
                    && live(current_slots(&sample),dir) && native_commit::retains(&opened,&sample)
                    && !(id matches Some(m) && identity(&m)==crate::file_identity::inode(dir.description()));
                io.retired(&last,&opened,&sample,&done,target,path@,dir,id);
            }
        }
        proof! {
            if reply==Ok(None) { io.missed(&last,target,path@); }
            assert(attempt(&last,&*io,q,Ok(None)));
            assert(prior.push(last).drop_last() =~= prior);
            prior=prior.push(last);
        }
    }
}

verus! {
    type Acquired=Result<ScratchDirectory,ScratchAcquireError>;
    pub(super) closed spec fn acquisition<K:Rebindings+ReadDirectory>(start:&K,end:&K,reads:crate::public_files::Samples,target:Target,
        input:Seq<u8>,owner:u32,marker:Seq<u8>,r:Acquired)->bool {
        let (path,reply)=match r {
            Ok(dir)=>(dir.path,Ok(dir.lease.unwrap())),
            Err(e)=>(e.path,Err(e.reason)),
        };
        &&& one_sample(reads)
        &&& r matches Ok(dir) ==> dir.lease is Some && public::holds_owner(end,Some(dir)) && public::release_spelling(Some(dir))
        &&& if !prepare::component(marker) {
            &&& *start==*end && reads.len()==0 && path_bytes(&path)==input && reply==Err(ScratchFailure::InvalidMarkerName)
        } else if anchored(input,reads,path,Ok(())) {
            leased(start,end,Request{target,path:path_bytes(&path),owner,marker},reply)
        } else {
            &&& *start==*end && path_bytes(&path)==input
            &&& reply matches Err(e) && anchored(input,reads,path,Err(e))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).returning_context(),
        old(cwd)@.len()==0,
    ensures acquisition(old(io),final(io),final(cwd)@,target,path_bytes(&path),uid.effective(),
        match supplied {Some(name)=>name@,None=>b".tool-wrapper"@},r),
        r matches Ok(dir) ==> public::holds_owner(final(io),Some(dir)) && public::release_spelling(Some(dir)),
))]
pub(super) fn acquire_bytes<
    #[cfg(verus_keep_ghost)] K: Rebindings + ReadDirectory,
    #[cfg(verus_keep_ghost)] U: Credentials,
>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    #[cfg(verus_keep_ghost)] target: Target,
    #[cfg(verus_keep_ghost)] cwd: &mut Ghost<crate::public_files::Samples>,
    #[cfg(verus_keep_ghost)] uid: &U,
    mut path: PathBuf,
    supplied: Option<&[u8]>,
) -> Result<ScratchDirectory, ScratchAcquireError> {
    let owner = with_actor!(uid, effective_uid());
    let marker = supplied.unwrap_or(default_marker());
    let result = if prepare::marker_component(marker) {
        match with_actor!(cwd, anchor(&mut path)) {
            Ok(()) => with_actor!((io, target), lease(bytes(path.as_path()), owner, marker)),
            Err(reason) => Err(reason),
        }
    } else {
        Err(ScratchFailure::InvalidMarkerName)
    };
    match result {
        Ok(lease) => {
            let dir = ScratchDirectory {
                path,
                lease: Some(lease),
            };
            Ok(dir)
        }
        Err(reason) => Err(ScratchAcquireError { path, reason }),
    }
}
