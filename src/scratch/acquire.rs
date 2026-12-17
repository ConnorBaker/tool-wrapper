//! Acquire the lock on the expected private directory before preparing its contents.

use super::prepare::{self, Entries, ScratchFailure};
use crate::file_identity::{FileIdentity, same_identity};
use crate::staged::{OpenFile, slot_path};
#[cfg(verus_keep_ghost)]
use crate::{
    inheritance::{Descriptor, DescriptorTable},
    native_commit,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) const ENOENT: i32 = 2;
pub(super) const EEXIST: i32 = 17;

proof_trait! {
    trait CandidateDirectory: Sized {
        spec {
            spec fn ready(&self) -> bool;
            spec fn code(error: &Self::Error) -> Option<i32>;
            // The mkdir reply admits attempting open at this cut.
            spec fn admitted(start: &Self, current: &Self, at: Self::Context) -> bool;
            spec fn attempted(start: &Self, end: &Self, at: Self::Context,
                result: Result<Option<Self::Handle>, Self::Error>) -> bool;
        }
        type Context: Copy;
        type Handle;
        type Error;

        fn errno(error: &Self::Error) -> (code: Option<i32>) {
            ensures code == Self::code(error),
        }

        fn create(&mut self, at: Self::Context) -> (r: Result<(), Self::Error>) {
            requires old(self).ready(),
            ensures match r {
                Err(error) if Self::code(&error) != Some(EEXIST) =>
                    Self::attempted(old(self),final(self),at,Err(error)),
                _ => Self::admitted(old(self),final(self),at),
            },
        }

        fn open(&mut self, at: Self::Context, #[cfg(verus_keep_ghost)] origin: Ghost<Self>) ->
            (r: Result<Self::Handle, Self::Error>) {
            requires Self::admitted(&origin@,old(self),at),
            ensures Self::attempted(&origin@,final(self),at,match r {
                Ok(owner) => Ok(Some(owner)),
                Err(error) if Self::code(&error) == Some(ENOENT) => Ok(None),
                Err(error) => Err(error),
            }),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).ready(),
    ensures C::attempted(old(io),final(io),at,r),
))]
pub(super) fn open_candidate<C: CandidateDirectory>(
    io: &mut C,
    at: C::Context,
) -> Result<Option<C::Handle>, C::Error> {
    proof_decl! { let ghost origin = *io; }
    match io.create(at) {
        Err(e) if C::errno(&e) != Some(EEXIST) => return Err(e),
        _ => {}
    }
    match io.open(
        at,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(origin)),
    ) {
        Ok(dir) => Ok(Some(dir)),
        Err(e) if C::errno(&e) == Some(ENOENT) => Ok(None),
        Err(e) => Err(e),
    }
}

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
    pub(super) struct Preparation<E,K> {
        pub after: K,
        pub initial: prepare::Listing<E>,
        pub listing: prepare::Listing<E>,
        pub result: Result<(), ScratchFailure<E>>,
    }

    pub(super) open spec fn prepared<E,K>(p: Preparation<E,K>, id: FileIdentity, name: Seq<u8>) -> bool {
        &&& p.listing.context.directory == id && p.listing.context.marker_name == name
        &&& p.initial.removals.len() == 0 && p.initial.selected is None
        &&& prepare::prepared(p.initial, p.listing, p.result)
    }

    pub(super) open spec fn retained<A:Acquire>(prior:DescriptorTable,after:DescriptorTable,handle:Option<A::Handle>)->bool {
        match handle {
            None=>after==prior,
            Some(h)=> !prior.contains_key(h.slot()) && after==prior.insert(h.slot(),
                Descriptor{description:h.description(),close_on_exec:true}),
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
            spec fn consistent(&self) -> bool;
            spec fn place(&self) -> Place;
            spec fn fresh(&self) -> bool;
            spec fn descriptors(&self) -> DescriptorTable;
            spec fn opened(path:Seq<u8>,h:Self::Handle,before:&Self::Actor,after:&Self::Actor) -> bool;
            spec fn sampled(h:Self::Handle,r:Result<Directory,Self::Error>,before:&Self::Actor,after:&Self::Actor) -> bool;
            spec fn flocked(h:Self::Handle,r:Result<(),Self::Error>,before:&Self::Actor,after:&Self::Actor) -> bool;
            spec fn looked_up(path:Seq<u8>,h:Self::Handle,r:Result<Option<FileIdentity>,Self::Error>,
                before:&Self::Actor,after:&Self::Actor) -> bool;
            spec fn retired(h:Self::Handle,before:&Self::Actor,after:&Self::Actor) -> bool;
            spec fn identity(h: Self::Handle) -> FileIdentity;
            spec fn locked(&self) -> Option<Self::Handle>;
            spec fn candidate(&self) -> Option<Self::Handle>;
            spec fn listing_cursor(&self) -> Option<<Self::Listing as Entries>::Cursor>;
            spec fn listed(actor: &Self::Actor, directory: Self::Handle, listing: prepare::Listing<Self::Error>) -> bool;
            // Count lost bindings, never successful acquisitions. An open can
            // race immediately. A later mismatch retries only after close.
            spec fn rebindings(actor:&Self::Actor, path:Seq<u8>) -> nat;

        }
        type Handle: OpenFile;
        type Error;
        type Listing: Entries<Error = Self::Error>;

        fn anchor(&mut self) -> (r: Result<(),ScratchFailure<Self::Error>>) {
            requires old(self).consistent(), old(self).fresh(), !old(self).place().anchored,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place().original==old(self).place().original, final(self).place().anchored == (r is Ok), final(self).candidate() == old(self).candidate(),
                final(self).descriptors()==old(self).descriptors(), final(self).listing_cursor()==old(self).listing_cursor(),
                r matches Err(e) ==> final(self).place().spelling == old(self).place().spelling && (e is InvalidDirectoryPath || e is Io),
        }

        fn open(&mut self) -> (result: Result<Option<Self::Handle>, Self::Error>) {
            requires old(self).consistent(), old(self).place().anchored, old(self).candidate() is None, old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place().original==old(self).place().original, final(self).place().anchored, final(self).place().spelling==old(self).place().spelling, final(self).locked() is None,
                final(self).candidate() == match result { Ok(h) => h, Err(_) => None },
                final(self).listing_cursor()==old(self).listing_cursor(),
                match final(self).candidate() {
                    None=>final(self).descriptors()==old(self).descriptors(),
                    Some(h)=> !old(self).descriptors().contains_key(h.slot()) &&
                        final(self).descriptors()==old(self).descriptors().insert(h.slot(),
                            Descriptor{description:h.description(),close_on_exec:true}),
                },
                result == Ok(None) ==>
                    Self::rebindings(&final(self).physical(),final(self).place().spelling) <
                    Self::rebindings(&old(self).physical(),old(self).place().spelling),
                result matches Ok(Some(h)) ==> Self::opened(old(self).place().spelling,h,&old(self).physical(),&final(self).physical()),
        }

        fn discard(&mut self, h: Self::Handle,
            #[cfg(verus_keep_ghost)] retry: Ghost<Option<(Self::Actor,Self::Actor,Self::Actor,Option<FileIdentity>)>>) -> (r: ()) {
            requires old(self).consistent(), old(self).candidate() == Some(h), old(self).listing_cursor() is None,
                retry@ matches Some((origin,opened,locked,binding)) ==> {
                    let spelling=old(self).place().spelling;
                    &&& Self::opened(spelling,h,&origin,&opened) && native_commit::retains(&opened,&locked)
                    &&& Self::looked_up(spelling,h,Ok(binding),&locked,&old(self).physical())
                    &&& binding != Some(Self::identity(h))
                },
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place()==old(self).place(), final(self).candidate() is None, final(self).locked() is None,
                retry@ matches Some((origin,_,_,_)) ==>
                    Self::rebindings(&final(self).physical(),final(self).place().spelling) <
                    Self::rebindings(&origin,old(self).place().spelling),
                final(self).descriptors()==old(self).descriptors().remove(h.slot()),
                Self::retired(h,&old(self).physical(),&final(self).physical()),
                final(self).listing_cursor()==old(self).listing_cursor(),
        }

        fn metadata(&mut self, h: &Self::Handle) -> (result: Result<Directory, Self::Error>) {
            requires old(self).consistent(), old(self).candidate() == Some(*h), old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place()==old(self).place(),
                final(self).candidate()==old(self).candidate(), final(self).descriptors()==old(self).descriptors(),
                Self::sampled(*h,result,&old(self).physical(),&final(self).physical()),
                result matches Ok(d) ==> d.identity==Self::identity(*h),
                final(self).listing_cursor()==old(self).listing_cursor(),
                final(self).locked() == old(self).locked(),
        }

        fn lock(&mut self, h: &Self::Handle) -> (result: Result<(), Self::Error>) {
            requires old(self).consistent(), old(self).candidate()==Some(*h), old(self).locked() is None, old(self).listing_cursor() is None,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place()==old(self).place(),
                final(self).candidate()==old(self).candidate(), final(self).descriptors()==old(self).descriptors(),
                Self::flocked(*h,result,&old(self).physical(),&final(self).physical()),
                final(self).listing_cursor()==old(self).listing_cursor(),
                result is Ok ==> final(self).locked() == Some(*h),
        }

        fn path_identity(&mut self) -> (result: Result<Option<FileIdentity>, Self::Error>) {
            requires old(self).consistent(), old(self).listing_cursor() is None,
                old(self).locked() is Some,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place()==old(self).place(),
                final(self).candidate()==old(self).candidate(), final(self).descriptors()==old(self).descriptors(),
                final(self).locked()==old(self).locked(),
                final(self).listing_cursor()==old(self).listing_cursor(),
                Self::looked_up(old(self).place().spelling,old(self).locked().unwrap(),result,&old(self).physical(),&final(self).physical()),
        }

        fn entries(&mut self, path: Vec<u8>, owner: u32, marker: &[u8],
            #[cfg(verus_keep_ghost)] h: &Self::Handle,
            #[cfg(verus_keep_ghost)] checked: Ghost<(Self::Actor,Directory)>) -> (result: Result<Self::Listing, Self::Error>) {
            requires old(self).consistent(), old(self).locked() == Some(*h), old(self).listing_cursor() is None,
                checked@.1.identity==Self::identity(*h) && permitted(&checked@.1,owner), prepare::component(marker@),
                Self::looked_up(old(self).place().spelling,*h,Ok(Some(checked@.1.identity)),&checked@.0,&old(self).physical()),
                crate::staged::names_slot(path@, h.slot()),
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place()==old(self).place(),
                final(self).candidate()==old(self).candidate(), final(self).descriptors()==old(self).descriptors(),
                final(self).locked()==old(self).locked(),
                final(self).listing_cursor()==match result {Ok(list)=>Some(list.cursor()),Err(_)=>None},
                result matches Ok(list) ==> list.connected() && list.failed() is None &&
                    list@.context.directory == Self::identity(*h) &&
                    list@.context.marker_name == marker@ && list@.context.owner == owner && list@.selected is None &&
                    list@.removals.len() == 0 && Self::listed(&old(self).physical(),*h,list@),
        }

        fn finish_entries(&mut self, list:Self::Listing) -> (r:()) {
            requires old(self).consistent(), list.connected(), old(self).listing_cursor()==Some(list.cursor()),
                old(self).locked() is Some,
            ensures native_commit::retains(&old(self).physical(),&final(self).physical()),
                final(self).consistent(), final(self).place()==old(self).place(),
                final(self).candidate()==old(self).candidate(), final(self).descriptors()==old(self).descriptors(),
                final(self).listing_cursor() is None,
                final(self).locked()==old(self).locked(),
                Self::listed(&final(self).physical(),old(self).locked().unwrap(),list@),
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
    pub(super) struct Place {
        pub original:Seq<u8>,
        pub spelling:Seq<u8>,
        pub anchored:bool,
    }

    // All observations in an attempt follow one opened description and
    // one anchored spelling up to the first reply that stops the attempt.
    pub(super) enum Checks<E,K> {
        Initial(Result<Directory,E>),
        LockFailed(Directory,K,E),
        AfterLock(Directory,K,K,Result<Directory,E>),
    }

    pub(super) struct Examined<A:Acquire> {
        pub handle:A::Handle,
        pub origin:A::Actor, pub before:A::Actor, pub after:A::Actor,
        pub binding:Option<(A::Actor,Result<Option<FileIdentity>,A::Error>)>,
        pub checks:Checks<A::Error,A::Actor>,
        pub preparation:Option<Preparation<A::Error,A::Actor>>,
        pub retirement:Option<(A::Actor,A::Actor)>,
    }

    pub(super) open spec fn verdict<E>(status:Result<Directory,E>,owner:u32)->Result<Directory,ScratchFailure<E>> {
        match status {
            Err(e)=>Err(ScratchFailure::Io(e)),
            Ok(d) if permitted(&d,owner)=>Ok(d),
            Ok(_)=>Err(ScratchFailure::UnsafeDirectory),
        }
    }

    impl<A:Acquire> Examined<A> {
        pub(super) open spec fn verdict(self,owner:u32)->Result<Directory,ScratchFailure<A::Error>> {
            match self.checks {
                Checks::Initial(status) | Checks::AfterLock(_,_,_,status)=>verdict(status,owner),
                Checks::LockFailed(_,_,e)=>Err(ScratchFailure::Io(e)),
            }
        }

        pub(super) open spec fn checked(self)->A::Actor {
            match self.binding { Some((after,_))=>after, None=>self.after }
        }

        pub(super) open spec fn after_preparation(self)->A::Actor {
            match self.preparation { Some(p)=>p.after, None=>self.checked() }
        }

        pub(super) open spec fn end(self)->A::Actor {
            match self.retirement { Some((_,after))=>after, None=>self.after_preparation() }
        }

        pub(super) open spec fn matches_binding(self)->bool {
            self.binding matches Some((_,Ok(Some(binding)))) && binding == A::identity(self.handle)
        }

        pub(super) open spec fn displaced(self)->bool {
            self.binding matches Some((_,Ok(binding))) && binding != Some(A::identity(self.handle))
        }

        pub(super) open spec fn valid(self,owner:u32,spelling:Seq<u8>)->bool {
            let h=self.handle;
            &&& A::opened(spelling,h,&self.origin,&self.before)
            &&& native_commit::retains(&self.origin,&self.before) && native_commit::retains(&self.before,&self.after)
            &&& self.verdict(owner) matches Ok(d) ==> d.identity==A::identity(h)
            &&& self.retirement matches Some((before,after)) ==> A::retired(h,&before,&after)
                && native_commit::retains(&self.after_preparation(),&before) && native_commit::retains(&before,&after)
            &&& self.binding matches Some((after,binding)) ==> self.verdict(owner) is Ok
                && A::looked_up(spelling,h,binding,&self.after,&after)
                && native_commit::retains(&self.after,&after)
            &&& self.preparation matches Some(p) ==> self.matches_binding()
                && native_commit::retains(&self.checked(),&p.after)
                && A::listed(&self.checked(),h,p.initial) && A::listed(&p.after,h,p.listing)
            &&& match self.checks {
                Checks::Initial(status)=>A::sampled(h,status,&self.before,&self.after)
                    && verdict(status,owner) is Err,
                Checks::LockFailed(first,sampled,e)=>permitted(&first,owner)
                    && A::sampled(h,Ok(first),&self.before,&sampled)
                    && A::flocked(h,Err(e),&sampled,&self.after)
                    && native_commit::retains(&self.before,&sampled) && native_commit::retains(&sampled,&self.after),
                Checks::AfterLock(first,sampled,locked,last)=>permitted(&first,owner)
                    && A::sampled(h,Ok(first),&self.before,&sampled)
                    && A::flocked(h,Ok(()),&sampled,&locked)
                    && A::sampled(h,last,&locked,&self.after)
                    && native_commit::retains(&self.before,&sampled) && native_commit::retains(&sampled,&locked)
                    && native_commit::retains(&locked,&self.after),
            }
        }
    }

    pub(super) type Receipt<A> = Seq<Examined<A>>;

    pub(super) open spec fn empty<A:Acquire>()->Receipt<A> { Seq::empty() }

    pub(super) open spec fn scoped<A:Acquire>(
        before:A::Actor,after:A::Actor,owner:u32,spelling:Seq<u8>,observations:Seq<Examined<A>>,
    )->bool
        decreases observations.len(),
    {
        &&& native_commit::retains(&before,&after)
        &&& observations.len()>0 ==> {
            let seen=observations.last();
            let past=observations.drop_last();
            &&& seen.valid(owner,spelling)
            &&& native_commit::retains(&seen.origin,&seen.end())
            &&& native_commit::retains(&seen.end(),&after)
            &&& scoped::<A>(before,seen.origin,owner,spelling,past)
            &&& past.len()>0 ==> past.last().retirement is Some && past.last().displaced()
        }
    }

    proof fn keep<A:Acquire>(before:A::Actor,middle:A::Actor,after:A::Actor,owner:u32,spelling:Seq<u8>,history:Seq<Examined<A>>)
        requires scoped::<A>(before,middle,owner,spelling,history), native_commit::retains(&middle,&after),
        ensures scoped::<A>(before,after,owner,spelling,history),
    {}

    proof fn append<A:Acquire>(before:A::Actor,after:A::Actor,owner:u32,spelling:Seq<u8>,past:Receipt<A>,seen:Examined<A>)
        requires scoped::<A>(before,seen.origin,owner,spelling,past), seen.valid(owner,spelling),
            native_commit::retains(&seen.origin,&seen.end()), native_commit::retains(&seen.end(),&after),
            past.len()>0 ==> past.last().retirement is Some &&
                past.last().displaced(),
        ensures scoped::<A>(before,after,owner,spelling,past.push(seen)),
    {
        assert(past.push(seen).drop_last() =~= past);
    }

    pub(super) open spec fn acquired<A:Acquire>(
        before:A,after:A,owner:u32,marker:Seq<u8>,
        result:Result<A::Handle,ScratchFailure<A::Error>>,receipt:Receipt<A>,
    )->bool {
        let last=receipt.last();
        let check=last.verdict(owner);
        let prep=if receipt.len()>0 {last.preparation} else {None};
        &&& scoped::<A>(before.physical(),after.physical(),owner,after.place().spelling,receipt)
        &&& receipt.len()>0 ==> last.retirement.is_some()==result.is_err() && (check matches Err(e) ==> result==Err(e))
        &&& receipt.len()>0 ==> (last.binding matches Some((_,Err(e))) ==> result==Err(ScratchFailure::Io(e)))
        &&& after.consistent() && after.place().original==before.place().original
        &&& after.candidate()==match result {Ok(h)=>Some(h),Err(_)=>None}
        &&& after.listing_cursor() is None && retained::<A>(before.descriptors(),after.descriptors(),after.candidate())
        &&& result matches Ok(h) ==> receipt.len()>0 && last.handle==h && after.place().anchored && after.locked()==Some(h)
            && (check matches Ok(d) && last.matches_binding() && permitted(&d,owner)
                && (prep matches Some(p) && p.after==after.physical() && p.result is Ok && prepared(p,d.identity,marker)))
        &&& prep matches Some(p) ==> check matches Ok(d) && prepared(p,d.identity,marker)
            && p.listing.context.owner==owner && match result {Ok(_)=>p.result is Ok,Err(e)=>p.result==Err(e)}
        &&& (result==Err(ScratchFailure::InvalidMarkerName)) == !prepare::component(marker)
        &&& !prepare::component(marker) ==> after==before
        &&& !after.place().anchored ==> receipt.len()==0 && after.place().spelling==before.place().spelling && prep is None
            && (result matches Err(e) && (e is InvalidMarkerName || e is InvalidDirectoryPath || e is Io))
        &&& result==Err(ScratchFailure::InvalidDirectoryPath) ==> !after.place().anchored
        &&& result==Err(ScratchFailure::UnsafeDirectory) ==> receipt.len()>0 && check==Err(ScratchFailure::UnsafeDirectory)
        &&& result==Err(ScratchFailure::InvalidMarker) || result==Err(ScratchFailure::UnmarkedContents) ==> receipt.len()>0 && prep is Some
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(receipt)@ == empty::<A>(), old(io).candidate() is None, old(io).listing_cursor() is None,
        !old(io).place().anchored, old(io).fresh(), old(io).consistent(),
    ensures acquired(*old(io),*final(io),owner,marker@,result,final(receipt)@),
))]
pub(super) fn acquire<A: Acquire>(
    io: &mut A,
    owner: u32,
    marker: &[u8],
    #[cfg(verus_keep_ghost)] receipt: &mut Ghost<Receipt<A>>,
) -> Result<A::Handle, ScratchFailure<A::Error>> {
    if !prepare::marker_component(marker) {
        return Err(ScratchFailure::InvalidMarkerName);
    }
    io.anchor()?;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant scoped::<A>(old(io).physical(),io.physical(),owner,io.place().spelling,receipt@),
            receipt@.len()>0 ==> receipt@.last().retirement is Some && receipt@.last().displaced(),
            io.consistent(), io.place().original==old(io).place().original,
            io.listing_cursor() is None, io.descriptors()==old(io).descriptors(),
            io.place().anchored, prepare::component(marker@), io.candidate() is None,
        decreases A::rebindings(&io.physical(),io.place().spelling),
    ))]
    loop {
        proof_decl! { let ghost origin = io.physical(); }
        let opened = io.open();
        proof! { keep::<A>(old(io).physical(),origin,io.physical(),owner,io.place().spelling,receipt@); }
        let Some(dir) = opened? else {
            continue;
        };
        #[cfg(verus_keep_ghost)]
        let mut observed = verus_exec_expr!(Ghost(None));
        let attempt = prepare_candidate(
            io,
            &dir,
            owner,
            marker,
            #[cfg(verus_keep_ghost)]
            &mut observed,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(origin)),
        );
        proof_decl! { let ghost seen = observed@.unwrap(); }
        match attempt {
            Ok(true) => {
                proof! {
                    append::<A>(old(io).physical(),io.physical(),owner,io.place().spelling,receipt@,seen);
                    *receipt=Ghost(receipt@.push(seen));
                }
                return Ok(dir);
            }
            outcome => {
                proof_decl! { let ghost current = io.physical(); }
                proof! { native_commit::retain(&seen.origin,&seen.end(),&current); }
                io.discard(
                    dir,
                    #[cfg(verus_keep_ghost)]
                    verus_exec_expr!(Ghost(if outcome == Ok(false) {
                        Some((seen.origin,seen.before,seen.after,seen.binding.unwrap().1->Ok_0))
                    } else { None })),
                );
                proof! {
                    let retired=Examined{retirement:Some((current,io.physical())),..seen};
                    native_commit::retain(&seen.origin,&current,&io.physical());
                    append::<A>(old(io).physical(),io.physical(),owner,io.place().spelling,receipt@,retired);
                    *receipt=Ghost(receipt@.push(retired));
                    assert(io.descriptors() =~= old(io).descriptors());
                }
                outcome?;
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(io).consistent(), old(io).place().anchored, old(io).locked() is None,
        old(io).candidate()==Some(*dir), old(io).listing_cursor() is None,
        prepare::component(marker@),
        A::opened(old(io).place().spelling,*dir,&origin@,&old(io).physical()),
        native_commit::retains(&origin@,&old(io).physical()),
    ensures native_commit::retains(&old(io).physical(),&final(io).physical()),
        final(io).consistent(), final(io).place().original==old(io).place().original, final(io).place().anchored, final(io).place().spelling==old(io).place().spelling,
        final(io).candidate() == Some(*dir),
        final(observed)@ matches Some(seen) && seen.handle==*dir && seen.origin==origin@
            && seen.retirement is None && seen.valid(owner,old(io).place().spelling)
            && native_commit::retains(&origin@,&seen.end()) && native_commit::retains(&seen.end(),&final(io).physical())
            && (seen.binding matches Some((_,Err(e))) ==> r==Err(ScratchFailure::Io(e)))
            && (seen.verdict(owner) matches Err(e) ==> r==Err(e))
            && (r==Err(ScratchFailure::UnsafeDirectory) ==> seen.verdict(owner)==Err(ScratchFailure::UnsafeDirectory))
            && (r==Ok(true) ==> final(io).locked()==Some(*dir)
                && (seen.verdict(owner) matches Ok(d) && seen.matches_binding() && permitted(&d,owner)
                    && (seen.preparation matches Some(p) && p.result is Ok && prepared(p,d.identity,marker@))))
            && (r==Ok(false) ==> seen.displaced() && seen.checked()==final(io).physical())
            && (seen.preparation is Some ==> seen.end()==final(io).physical())
            && (seen.preparation matches Some(p) ==> seen.verdict(owner) matches Ok(d) &&
                p.listing.context.owner==owner && prepared(p,d.identity,marker@) &&
                match r { Ok(_) => p.result is Ok, Err(e) => p.result == Err(e) }),
        final(io).descriptors()==old(io).descriptors(), final(io).listing_cursor() is None,
        r != Err(ScratchFailure::InvalidMarkerName) && r != Err(ScratchFailure::InvalidDirectoryPath),
        r == Err(ScratchFailure::InvalidMarker) || r == Err(ScratchFailure::UnmarkedContents)
            ==> final(observed)@.unwrap().preparation is Some,
))]
fn prepare_candidate<A: Acquire>(
    io: &mut A,
    dir: &A::Handle,
    owner: u32,
    marker: &[u8],
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<Option<Examined<A>>>,
    #[cfg(verus_keep_ghost)] origin: Ghost<A::Actor>,
) -> Result<bool, ScratchFailure<A::Error>> {
    let first = io.metadata(dir);
    proof_decl! { let ghost sampled = io.physical(); }
    proof! {
        native_commit::retain(&origin@,&old(io).physical(),&sampled);
        *observed = Ghost(Some(Examined{handle:*dir,origin:origin@,
            before:old(io).physical(),after:sampled,binding:None,checks:Checks::Initial(first),preparation:None,retirement:None}));
    }
    let initial = first?;
    if !private(&initial, owner) {
        return Err(ScratchFailure::UnsafeDirectory);
    }
    let lock = io.lock(dir);
    proof_decl! { let ghost locked = io.physical(); }
    proof! {
        native_commit::retain(&origin@,&sampled,&locked);
        native_commit::retain(&old(io).physical(),&sampled,&locked);
        if let Err(e) = &lock {
            *observed = Ghost(Some(Examined{after:locked,checks:Checks::LockFailed(initial,sampled,*e),..observed@.unwrap()}));
        }
    }
    lock?;
    let last = io.metadata(dir);
    proof! {
        native_commit::retain(&origin@,&locked,&io.physical());
        native_commit::retain(&old(io).physical(),&sampled,&locked);
        native_commit::retain(&old(io).physical(),&locked,&io.physical());
        *observed = Ghost(Some(Examined{after:io.physical(),checks:Checks::AfterLock(initial,sampled,locked,last),..observed@.unwrap()}));
    }
    let metadata = last?;
    if !private(&metadata, owner) {
        return Err(ScratchFailure::UnsafeDirectory);
    }
    let binding = io.path_identity();
    proof! {
        native_commit::retain(&origin@,&observed@.unwrap().after,&io.physical());
        *observed = Ghost(Some(Examined{binding:Some((io.physical(),binding)),..observed@.unwrap()}));
    }
    let Some(binding) = binding? else {
        return Ok(false);
    };
    if !same_identity(metadata.identity, binding) {
        return Ok(false);
    }
    let mut entries = io.entries(
        slot_path(dir.raw_slot()),
        owner,
        marker,
        #[cfg(verus_keep_ghost)]
        dir,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost((observed@.unwrap().after,metadata))),
    )?;
    proof_decl! { let ghost initial = entries@; }
    let result = prepare::prepare(&mut entries, marker, owner);
    proof_decl! { let ghost listing = entries@; let ghost before_close = io.physical(); }
    io.finish_entries(entries);
    proof! {
        let after = io.physical();
        let seen = observed@.unwrap();
        native_commit::retain(&seen.checked(),&before_close,&after);
        native_commit::retain(&seen.origin,&seen.checked(),&after);
        native_commit::retain(&old(io).physical(),&seen.checked(),&after);
        *observed = Ghost(Some(Examined{preparation:Some(Preparation{initial,listing,result,after}),..seen}));
    }
    result?;
    Ok(true)
}
