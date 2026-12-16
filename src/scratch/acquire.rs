//! Acquire the lock on the expected private directory before preparing its contents.

use super::prepare::{self, Entries, ScratchFailure};
use crate::file_identity::{FileIdentity, same_identity};
#[cfg(verus_keep_ghost)]
use crate::{
    inheritance::{Descriptor, DescriptorTable},
    native_commit,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(marker => ensures marker@ == b".tool-wrapper"@,))]
pub(super) fn default_marker() -> &'static [u8] {
    b".tool-wrapper"
}

/// Export both the result and the final spelling to the caller.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == match result {
    Ok(lease) => Ok((path, lease)),
    Err(reason) => Err((path, reason)),
},))]
pub(super) fn located<P, H, E>(
    path: P,
    result: Result<H, ScratchFailure<E>>,
) -> Result<(P, H), (P, ScratchFailure<E>)> {
    match result {
        Ok(lease) => Ok((path, lease)),
        Err(reason) => Err((path, reason)),
    }
}

pub(super) struct Directory {
    pub identity: FileIdentity,
    pub uid: u32,
    pub mode: u32,
}

verus! {
    pub(super) open spec fn failure<T,E>(r:Result<T,ScratchFailure<E>>)->Option<E> {
        match r {Err(ScratchFailure::Io(e))=>Some(e),_=>None}
    }

    pub(super) struct Preparation<E> {
        pub initial: prepare::Listing<E>,
        pub listing: prepare::Listing<E>,
        pub result: Result<(), ScratchFailure<E>>,
    }

    pub(super) open spec fn prepared<E>(p: Preparation<E>, id: FileIdentity, name: Seq<u8>) -> bool {
        &&& p.listing.context.directory == id && p.listing.context.marker_name == name
        &&& p.initial.removals.len() == 0 && p.initial.selected is None
        &&& prepare::prepared(p.initial, p.listing, p.result)
    }

    pub(super) open spec fn retained<A:Acquire>(prior:DescriptorTable,after:DescriptorTable,handle:Option<A::Handle>)->bool {
        match handle {
            None=>after==prior,
            Some(h)=> !prior.contains_key(A::slot(h)) && after==prior.insert(A::slot(h),
                Descriptor{description:A::description(h),close_on_exec:true}),
        }
    }

    pub(super) open spec fn cuts(path: Seq<u8>, start: int, end: int) -> bool {
        &&& 0 <= start <= end <= path.len()
        &&& (end == 0 || path[end - 1] != b'/')
        &&& (start == 0 || path[start - 1] == b'/')
        &&& forall|i: int| end <= i < path.len() ==> #[trigger] path[i] == b'/'
        &&& forall|i: int| start <= i < end ==> #[trigger] path[i] != b'/'
    }

    proof fn unique(path: Seq<u8>, start: int, end: int, other_start: int, other_end: int)
        requires cuts(path,start,end), cuts(path,other_start,other_end),
        ensures (start,end) == (other_start,other_end),
    {
        if end > other_end { assert(path[end-1] == b'/'); }
        if other_end > end { assert(path[other_end-1] == b'/'); }
        if start > other_start { assert(path[start-1] != b'/'); }
        if other_start > start { assert(path[other_start-1] != b'/'); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Some(bytes) => exists|start: int, end: int| #[trigger] cuts(path@,start,end)
        && bytes@ == path@.take(end) && prepare::component(path@.subrange(start,end)),
    None => forall|start: int, end: int| #[trigger] cuts(path@,start,end) ==>
        !prepare::component(path@.subrange(start,end)),
},))]
pub(super) fn directory_entry(path: &[u8]) -> Option<&[u8]> {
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

proof_trait! {
    trait Acquire: Sized {
        spec {
            type Actor:native_commit::Observations;
            // While the stream owns the actor this is the cut before its open.
            spec fn physical(&self) -> Self::Actor;
            spec fn failed(&self) -> Option<Self::Error>;
            spec fn anchored(&self) -> bool;
            spec fn consistent(&self) -> bool;
            spec fn fresh(&self) -> bool;
            spec fn descriptors(&self) -> DescriptorTable;
            spec fn slot(h: Self::Handle) -> u32;
            spec fn description(h: Self::Handle) -> int;
            spec fn spelling(&self) -> Seq<u8>;
            spec fn original(&self) -> Seq<u8>;
            spec fn observed(&self, handle: Self::Handle) -> Directory;
            spec fn admission(&self) -> Seq<Check<Self::Handle,Self::Error,Self::Actor>>;
            spec fn recorded(check:Check<Self::Handle,Self::Error,Self::Actor>) -> bool;
            spec fn locked(&self) -> Option<Self::Handle>;
            spec fn candidate(&self) -> Option<Self::Handle>;
            spec fn listing_cursor(&self) -> Option<<Self::Listing as Entries>::Cursor>;
            spec fn binding(&self) -> Option<FileIdentity>;
            // Count lost bindings, never successful acquisitions. An open can
            // race immediately. A later mismatch retries only after close.
            spec fn rebindings(&self) -> nat;
            spec fn opening(&self, start: Self, r: Result<Option<Self::Handle>,Self::Error>) -> bool;
            spec fn superseded(&self, start: Self, h: Self::Handle) -> bool;
        }
        type Handle;
        type Error;
        type Listing: Entries<Error = Self::Error>;

        fn anchor(&mut self) -> (r: Result<(),ScratchFailure<Self::Error>>) {
            requires old(self).consistent(), old(self).failed() is None, old(self).fresh(), !old(self).anchored(),
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).admission()==old(self).admission(),
                final(self).failed()==failure(r), final(self).consistent(), final(self).original()==old(self).original(), final(self).anchored() == (r is Ok), final(self).candidate() == old(self).candidate(),
                final(self).descriptors()==old(self).descriptors(), final(self).listing_cursor()==old(self).listing_cursor(),
                r matches Err(e) ==> final(self).spelling() == old(self).spelling() && (e is InvalidDirectoryPath || e is Io),
        }

        fn open(&mut self) -> (result: Result<Option<Self::Handle>, Self::Error>) {
            requires old(self).consistent(), old(self).failed() is None, old(self).anchored(), old(self).candidate() is None, old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).admission()==old(self).admission(),
                final(self).failed()==result.err(), final(self).consistent(), final(self).original()==old(self).original(), final(self).anchored(), final(self).spelling()==old(self).spelling(), final(self).locked() is None,
                final(self).candidate() == match result { Ok(h) => h, Err(_) => None },
                final(self).listing_cursor()==old(self).listing_cursor(),
                match final(self).candidate() {
                    None=>final(self).descriptors()==old(self).descriptors(),
                    Some(h)=> !old(self).descriptors().contains_key(Self::slot(h)) &&
                        final(self).descriptors()==old(self).descriptors().insert(Self::slot(h),
                            Descriptor{description:Self::description(h),close_on_exec:true}),
                },
                result == Ok(None) ==> final(self).rebindings() < old(self).rebindings(),
                final(self).opening(*old(self),result),
        }

        fn discard(&mut self, h: Self::Handle) -> (r: ()) {
            requires old(self).consistent(), old(self).candidate() == Some(h), old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).admission()==old(self).admission(),
                final(self).failed()==old(self).failed(), final(self).consistent(), final(self).original()==old(self).original(), final(self).candidate() is None, final(self).locked() is None,
                final(self).anchored() == old(self).anchored(), final(self).spelling() == old(self).spelling(),
                forall|start:Self| #[trigger] old(self).superseded(start,h) ==> final(self).rebindings()<start.rebindings(),
                final(self).observed(h) == old(self).observed(h),
                final(self).descriptors()==old(self).descriptors().remove(Self::slot(h)),
                final(self).listing_cursor()==old(self).listing_cursor(),
        }

        fn metadata(&mut self, h: &Self::Handle) -> (result: Result<Directory, Self::Error>) {
            requires old(self).consistent(), old(self).failed() is None, old(self).candidate() == Some(*h), old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).failed()==result.err(), final(self).consistent(), final(self).original()==old(self).original(),
                final(self).admission()==old(self).admission().push(Check::Status(*h,result,old(self).physical(),final(self).physical())),
                Self::recorded(Check::Status(*h,result,old(self).physical(),final(self).physical())),
                final(self).descriptors()==old(self).descriptors(), final(self).listing_cursor()==old(self).listing_cursor(),
                result matches Ok(d) ==> d == final(self).observed(*h),
                final(self).candidate() == old(self).candidate(), final(self).locked() == old(self).locked(),
                final(self).anchored() == old(self).anchored(), final(self).spelling() == old(self).spelling(),
                forall|start:Self| #[trigger] old(self).opening(start,Ok(Some(*h))) ==> final(self).opening(start,Ok(Some(*h))),
        }

        fn lock(&mut self, h: &Self::Handle) -> (result: Result<(), Self::Error>) {
            requires old(self).consistent(), old(self).failed() is None, old(self).candidate()==Some(*h), old(self).locked() is None, old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).failed()==result.err(), final(self).consistent(), final(self).original()==old(self).original(),
                final(self).admission()==old(self).admission().push(Check::Lock(*h,result,old(self).physical(),final(self).physical())),
                Self::recorded(Check::Lock(*h,result,old(self).physical(),final(self).physical())),
                final(self).descriptors()==old(self).descriptors(), final(self).listing_cursor()==old(self).listing_cursor(),
                final(self).anchored() == old(self).anchored(),
                final(self).candidate() == old(self).candidate(),
                final(self).spelling()==old(self).spelling(),
                result is Ok ==> final(self).locked() == Some(*h),
                forall|start:Self| #[trigger] old(self).opening(start,Ok(Some(*h))) ==> final(self).opening(start,Ok(Some(*h))),
        }

        fn path_identity(&mut self) -> (result: Result<Option<FileIdentity>, Self::Error>) {
            requires old(self).consistent(), old(self).failed() is None, old(self).locked() is Some, old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).admission()==old(self).admission(),
                final(self).failed()==result.err(), final(self).consistent(), final(self).original()==old(self).original(), final(self).locked()==old(self).locked(),
                final(self).descriptors()==old(self).descriptors(), final(self).listing_cursor()==old(self).listing_cursor(), final(self).candidate()==old(self).candidate(), final(self).anchored()==old(self).anchored(),
                final(self).spelling()==old(self).spelling(),
                final(self).observed(old(self).locked().unwrap())==old(self).observed(old(self).locked().unwrap()),
                result matches Ok(binding) ==> binding == final(self).binding(),
                result matches Ok(binding) ==> {
                    let h=old(self).locked().unwrap();
                    binding != Some(old(self).observed(h).identity) ==>
                        forall|start:Self| #[trigger] old(self).opening(start,Ok(Some(h))) ==> final(self).superseded(start,h)
                },
        }

        fn entries(&mut self, h: &Self::Handle, owner: u32, marker: &[u8]) -> (result: Result<Self::Listing, Self::Error>) {
            requires old(self).consistent(), old(self).failed() is None, old(self).locked() == Some(*h), old(self).listing_cursor() is None,
                old(self).binding() == Some(old(self).observed(*h).identity), old(self).observed(*h).uid == owner,
                old(self).observed(*h).mode & 0o777 == 0o700, prepare::component(marker@),
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).admission()==old(self).admission(),
                final(self).failed()==result.err(), final(self).consistent(), final(self).original()==old(self).original(), final(self).locked()==old(self).locked(),
                final(self).descriptors()==old(self).descriptors(),
                final(self).listing_cursor()==match result {Ok(list)=>Some(list.cursor()),Err(_)=>None}, final(self).candidate()==old(self).candidate(), final(self).anchored()==old(self).anchored(),
                final(self).spelling()==old(self).spelling(),
                final(self).binding()==old(self).binding(), final(self).observed(*h)==old(self).observed(*h),
                result matches Ok(list) ==> list.connected() && list.failed() is None && list@.context.directory == final(self).observed(*h).identity &&
                    list@.context.marker_name == marker@ && list@.context.owner == owner && list@.selected is None &&
                    list@.removals.len() == 0,
        }

        fn finish_entries(&mut self, list:Self::Listing) -> (r:()) {
            requires old(self).consistent(), old(self).failed() is None, list.connected(), old(self).listing_cursor()==Some(list.cursor()),
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).admission()==old(self).admission(),
                final(self).failed()==list.failed(), final(self).consistent(), final(self).original()==old(self).original(), final(self).listing_cursor() is None,
                final(self).descriptors()==old(self).descriptors(), final(self).candidate()==old(self).candidate(),
                final(self).locked()==old(self).locked(), final(self).anchored()==old(self).anchored(),
                final(self).spelling()==old(self).spelling(),
                final(self).binding()==old(self).binding(),
                old(self).candidate() matches Some(h) ==> final(self).observed(h)==old(self).observed(h),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(permitted), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (directory.uid == owner && directory.mode & 0o777 == 0o700),
))]
pub(super) fn private(directory: &Directory, owner: u32) -> bool {
    directory.uid == owner && directory.mode & 0o777 == 0o700
}

// An unsafe observation refuses the directory immediately. The blocking
// call separates two independent status samples of the same handle.
verus! {
    // Each check carries its own physical cuts. A later retry can reuse the
    // descriptor number, but cannot change the evidence for this handle.
    pub(super) enum Check<H,E,K> { Status(H,Result<Directory,E>,K,K), Lock(H,Result<(),E>,K,K) }
    pub(super) type Checks<A> = Seq<Check<<A as Acquire>::Handle,<A as Acquire>::Error,<A as Acquire>::Actor>>;

    // A later close or descriptor reuse must preserve every cut at which
    // this invocation sampled the candidate or waited for its lock.
    impl<H,E,K> Check<H,E,K> {
        pub(super) open spec fn bounds(self)->(K,K) {
            match self { Check::Status(_,_,a,b) | Check::Lock(_,_,a,b)=>(a,b) }
        }
    }

    pub(super) open spec fn within<A:Acquire>(start:A,end:A,i:int)->bool {
        let calls=end.admission();
        let (before,after)=calls[i].bounds();
        &&& A::recorded(calls[i])
        &&& native_commit::retains(&start.physical(),&before)
        &&& native_commit::retains(&after,&end.physical())
        &&& start.admission().len()<i ==> native_commit::retains(&calls[i-1].bounds().1,&before)
    }

    pub(super) open spec fn scoped<A:Acquire>(start:A,end:A)->bool {
        let log=end.admission();
        &&& native_commit::retains(&start.physical(),&end.physical())
        &&& start.admission().is_prefix_of(log)
        &&& forall|i:int| #![trigger log[i]] start.admission().len()<=i<log.len() ==> within(start,end,i)
    }

    proof fn extend<A:Acquire>(start:A,candidate:A,end:A)
        requires scoped(start,candidate), scoped(candidate,end),
        ensures scoped(start,end),
    {
        let log=end.admission();
        assert forall|i:int| #![trigger log[i]] start.admission().len()<=i<log.len() implies within(start,end,i) by {
            if i<candidate.admission().len() { assert(log[i]==candidate.admission()[i]); }
            if start.admission().len()<i<=candidate.admission().len() {
                assert(log[i-1]==candidate.admission()[i-1]);
            }
        }
    }

    pub(super) open spec fn admitted<A:Acquire>(calls:Checks<A>, h:A::Handle, owner:u32, r:Result<Directory,ScratchFailure<A::Error>>)->bool {
        calls.len()>0 && match calls[0] {
            Check::Status(first,before,_,seen) if first==h => match before {
                Err(e)=>calls.len()==1 && r==Err(ScratchFailure::Io(e)),
                Ok(d) if !permitted(&d,owner)=>calls.len()==1 && r==Err(ScratchFailure::UnsafeDirectory),
                Ok(_) => calls.len()>1 && match calls[1] {
                    Check::Lock(locked,Err(e),cut,_)=>cut==seen && locked==h && calls.len()==2 && r==Err(ScratchFailure::Io(e)),
                    Check::Lock(locked,Ok(()),cut,held)=>cut==seen && locked==h && calls.len()==3 && match calls[2] {
                        Check::Status(second,after,cut,_) if cut==held && second==h => match after {
                            Err(e)=>r==Err(ScratchFailure::Io(e)),
                            Ok(d) if !permitted(&d,owner)=>r==Err(ScratchFailure::UnsafeDirectory),
                            Ok(d)=>r==Ok(d),
                        },
                        _=>false,
                    },
                    _=>false,
                },
            },
            _=>false,
        }
    }
    pub(super) open spec fn refusal<A:Acquire>(before:A,after:A,owner:u32)->bool {
        let visits=after.admission();
        &&& visits.len()>before.admission().len()
        &&& visits.last() matches Check::Status(h,Ok(d),_,_) && d==after.observed(h) && !permitted(&d,owner)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).consistent(), old(io).failed() is None, old(io).anchored(), old(io).locked() is None, old(io).candidate()==Some(*dir), old(io).listing_cursor() is None,
    ensures scoped(*old(io),*final(io)),
        final(io).failed()==failure(r), final(io).consistent(), final(io).original()==old(io).original(),
        admitted::<A>(final(io).admission().skip(old(io).admission().len() as int),*dir,owner,r),
        final(io).anchored(), final(io).spelling()==old(io).spelling(),
        forall|start:A| #[trigger] old(io).opening(start,Ok(Some(*dir))) ==> final(io).opening(start,Ok(Some(*dir))),
        final(io).candidate() == old(io).candidate(), final(io).descriptors()==old(io).descriptors(),
        final(io).listing_cursor()==old(io).listing_cursor(),
        r matches Ok(d) ==> final(io).locked() == Some(*dir) && d == final(io).observed(*dir) && permitted(&d,owner),
        r == Err(ScratchFailure::UnsafeDirectory) ==> refusal(*old(io),*final(io),owner)
            && (final(io).admission().last() matches Check::Status(h,_,_,_) && h==*dir),
        final(io).admission().len()>old(io).admission().len(),
))]
fn lock_private<A: Acquire>(
    io: &mut A,
    dir: &A::Handle,
    owner: u32,
) -> Result<Directory, ScratchFailure<A::Error>> {
    if !private(&io.metadata(dir)?, owner) {
        return Err(ScratchFailure::UnsafeDirectory);
    }
    io.lock(dir)?;
    let metadata = io.metadata(dir)?;
    if !private(&metadata, owner) {
        return Err(ScratchFailure::UnsafeDirectory);
    }
    Ok(metadata)
}

verus! {
    // A rebinding can start a new attempt only after a complete,
    // successful admission. Earlier checks belong to their own handles.
    pub(super) open spec fn completed<A:Acquire>(prior:Checks<A>,calls:Checks<A>,uid:u32)->bool
        decreases calls.len(),
    {
        prior==calls || exists|i:int,h:A::Handle,d:Directory|
            0<=i<calls.len() && #[trigger] admitted::<A>(calls.skip(i),h,uid,Ok(d))
                && completed::<A>(prior,calls.take(i),uid)
    }

    // A failed open can follow a completed attempt without another sample.
    // Any terminal admission error belongs to this invocation's result.
    pub(super) open spec fn admissions<A:Acquire>(
        prior:Checks<A>,after:A,uid:u32,end:Result<A::Handle,ScratchFailure<A::Error>>,
    )->bool {
        let calls=after.admission();
        (end is Err && completed::<A>(prior,calls,uid)) ||
            exists|i:int,h:A::Handle,r:Result<Directory,ScratchFailure<A::Error>>|
                0<=i<calls.len() && #[trigger] admitted::<A>(calls.skip(i),h,uid,r)
                && completed::<A>(prior,calls.take(i),uid)
                && (r matches Err(e) ==> end==Err(e))
                && (end matches Ok(held) ==> held==h && r==Ok(after.observed(h)))
    }

    pub(super) open spec fn acquired<A:Acquire>(
        before:A, after:A, owner:u32, marker:Seq<u8>,
        result:Result<A::Handle,ScratchFailure<A::Error>>, receipt:Option<Preparation<A::Error>>,
    )->bool {
        &&& scoped(before,after)
        &&& admissions::<A>(before.admission(),after,owner,result)
        &&& after.failed()==failure(result) && after.consistent() && after.original()==before.original()
        &&& after.candidate()==match result {Ok(h)=>Some(h),Err(_)=>None}
        &&& after.listing_cursor() is None && retained::<A>(before.descriptors(),after.descriptors(),after.candidate())
        &&& result matches Ok(h) ==> after.anchored() && after.locked()==Some(h)
            && after.binding()==Some(after.observed(h).identity) && permitted(&after.observed(h),owner)
            && (receipt matches Some(p) && p.result is Ok && prepared(p,after.observed(h).identity,marker))
        &&& receipt matches Some(p) ==> after.admission().len()>before.admission().len() && prepared(p,p.listing.context.directory,marker) &&
            p.listing.context.owner==owner && match result {Ok(_)=>p.result is Ok,Err(e)=>p.result==Err(e)}
        &&& (result==Err(ScratchFailure::InvalidMarkerName)) == !prepare::component(marker)
        &&& !prepare::component(marker) ==> after==before
        &&& !after.anchored() ==> after.admission()==before.admission() && after.spelling()==before.spelling() && receipt is None &&
            (result matches Err(e) && (e is InvalidMarkerName || e is InvalidDirectoryPath || e is Io))
        &&& result==Err(ScratchFailure::InvalidDirectoryPath) ==> !after.anchored()
        &&& result==Err(ScratchFailure::UnsafeDirectory) ==> refusal(before,after,owner)
        &&& result==Err(ScratchFailure::InvalidMarker) || result==Err(ScratchFailure::UnmarkedContents)
            ==> receipt is Some
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(receipt)@ is None, old(io).failed() is None, old(io).candidate() is None, old(io).listing_cursor() is None, !old(io).anchored(), old(io).fresh(), old(io).consistent(),
    ensures acquired(*old(io),*final(io),owner,marker@,result,final(receipt)@),
))]
pub(super) fn acquire<A: Acquire>(
    io: &mut A,
    owner: u32,
    marker: &[u8],
    // Record the completed listing even when cleanup ends in an error.
    #[cfg(verus_keep_ghost)] receipt: &mut Ghost<Option<Preparation<A::Error>>>,
) -> Result<A::Handle, ScratchFailure<A::Error>> {
    if !prepare::marker_component(marker) {
        return Err(ScratchFailure::InvalidMarkerName);
    }
    io.anchor()?;
    #[cfg(verus_keep_ghost)]
    let anchored = verus_exec_expr!(Ghost(io.spelling()));
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant scoped(*old(io),*io), completed::<A>(old(io).admission(),io.admission(),owner),
            io.failed() is None, io.consistent(), io.original()==old(io).original(),
            io.listing_cursor() is None, io.descriptors()==old(io).descriptors(),
            io.anchored(), io.spelling()==anchored@, prepare::component(marker@),
            receipt@ is None, io.candidate() is None,
        decreases io.rebindings(),
    ))]
    loop {
        let Some(dir) = io.open()? else {
            continue;
        };
        proof_decl! { let ghost candidate = *io; }
        let attempt = prepare_candidate(
            io,
            &dir,
            owner,
            marker,
            #[cfg(verus_keep_ghost)]
            receipt,
        );
        proof! { extend(*old(io),candidate,*io); }
        match attempt {
            Ok(true) => return Ok(dir),
            outcome => {
                io.discard(dir);
                proof! { assert(io.descriptors() =~= old(io).descriptors()); }
                outcome?;
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).consistent(), old(io).failed() is None, old(io).anchored(), old(io).locked() is None, old(io).candidate() == Some(*dir), old(io).listing_cursor() is None,
        prepare::component(marker@), old(receipt)@ is None,
    ensures scoped(*old(io),*final(io)),
        final(io).failed()==failure(r), final(io).consistent(), final(io).original()==old(io).original(), final(io).anchored(), final(io).spelling() == old(io).spelling(),
        final(io).candidate() == Some(*dir),
        admitted::<A>(final(io).admission().skip(old(io).admission().len() as int),*dir,owner,Ok(final(io).observed(*dir))) ||
            (r matches Err(e) && admitted::<A>(final(io).admission().skip(old(io).admission().len() as int),*dir,owner,Err(e))),
        r==Ok(false) ==> forall|start:A| #[trigger] old(io).opening(start,Ok(Some(*dir))) ==> final(io).superseded(start,*dir),
        final(io).descriptors()==old(io).descriptors(), final(io).listing_cursor() is None,
        r == Ok(false) ==> final(receipt)@ is None,
        r == Ok(true) ==> final(io).locked() == Some(*dir)
            && final(io).binding() == Some(final(io).observed(*dir).identity)
            && final(io).observed(*dir).uid == owner && final(io).observed(*dir).mode & 0o777 == 0o700
            && (final(receipt)@ matches Some(p) && p.result is Ok && prepared(p, final(io).observed(*dir).identity, marker@)),
        final(receipt)@ matches Some(p) ==> p.listing.context.owner==owner && prepared(p, p.listing.context.directory, marker@) &&
            match r { Ok(_) => p.result is Ok, Err(e) => p.result == Err(e) },
        r == Err(ScratchFailure::UnsafeDirectory) ==> refusal(*old(io),*final(io),owner)
            && (final(io).admission().last() matches Check::Status(h,_,_,_) && h==*dir),
        final(io).admission().len()>old(io).admission().len(),
        r != Err(ScratchFailure::InvalidMarkerName) && r != Err(ScratchFailure::InvalidDirectoryPath),
        r == Err(ScratchFailure::InvalidMarker) || r == Err(ScratchFailure::UnmarkedContents)
            ==> final(receipt)@ is Some,
))]
fn prepare_candidate<A: Acquire>(
    io: &mut A,
    dir: &A::Handle,
    owner: u32,
    marker: &[u8],
    #[cfg(verus_keep_ghost)] receipt: &mut Ghost<Option<Preparation<A::Error>>>,
) -> Result<bool, ScratchFailure<A::Error>> {
    let metadata = lock_private(io, dir, owner)?;
    let Some(binding) = io.path_identity()? else {
        return Ok(false);
    };
    if !same_identity(metadata.identity, binding) {
        return Ok(false);
    }
    let mut entries = io.entries(dir, owner, marker)?;
    proof_decl! { let ghost initial = entries@; }
    let result = prepare::prepare(&mut entries, marker, owner);
    proof! {
        *receipt = Ghost(Some(Preparation {
            initial, listing: entries@, result,
        }));
    }
    io.finish_entries(entries);
    result?;
    Ok(true)
}
