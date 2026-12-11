//! Observable ownership, error and presentation contracts of the public scratch API.
use super::*;
use crate::{acquire, cleanup, prepare, stable_id};
use crate::{cleanup::ScratchRelease, prepare::ScratchFailure};

#[cfg(pinned_response)]
use crate::{
    diagnostic_exit::WriteResult, native_pipes::native_parent::StderrActor, scratch_diagnostic,
};

verus! {
    pub(super) type Reason<E>=prepare::ScratchFailure<E>;
    pub(crate) type Report<E>=cleanup::ScratchRelease<E>;
    pub(super) type Record<H,E>=Result<H,Reason<E>>;
    pub(crate) struct ScratchDirectory<H> {pub(super) path:Vec<u8>,pub(super) lease:Option<H>}
    pub(super) struct ScratchAcquireError<E> {pub(super) path:Vec<u8>,pub(super) reason:Reason<E>}
    pub(super) trait Location:acquire::Acquire {
        fn export(&self)->(path:Vec<u8>) ensures path@==self.spelling();
    }
    pub(super) const GETEUID: u32 = include!(concat!(env!("RUST_SCRATCH"),"/geteuid_opcode.rs"));
    pub(super) trait Credentials {
        spec fn effective(&self)->u32;
        fn raw_geteuid(&self,opcode:u32)->(word:u64)
            requires opcode == GETEUID,
            ensures word == self.effective(), word < u32::MAX;
    }

    fn effective_uid<C:Credentials>(uid:&C)->(r:u32)
        ensures r == uid.effective(),
    {include!(concat!(env!("RUST_SCRATCH"),"/geteuid.rs"))}

    pub(super) open spec fn acquisition<A:Location>(initial:A,after:A,uid:u32,marker:Seq<u8>,raw:Record<A::Handle,A::Error>,
        prep:Option<acquire::Preparation<A::Error>>,public:Result<ScratchDirectory<A::Handle>,ScratchAcquireError<A::Error>>)->bool {
        &&& after.consistent() && after.original()==initial.original() && after.listing_cursor() is None
        &&& after.candidate() == match raw {Ok(h)=>Some(h),Err(_)=>None}
        &&& acquire::retained::<A>(initial.descriptors(),after.descriptors(),after.candidate())
        &&& !after.anchored() ==> after.spelling()==initial.spelling()
        &&& match (public,raw) {
            (Ok(dir),Ok(h))=>dir.path@==after.spelling() && dir.lease==Some(h) && after.locked()==Some(h) &&
                after.binding()==Some(after.observed(h).identity) && after.observed(h).uid==uid && after.observed(h).mode & 0o777==0o700 &&
                (prep matches Some(p) && p.result is Ok && acquire::prepared(p,after.observed(h).identity,marker)),
            (Err(e),Err(reason))=>e.reason==reason && e.path@==after.spelling(),
            _=>false,
        }
        &&& !prepare::component(marker) ==> initial==after && raw==Err(Reason::InvalidMarkerName)
        &&& prep matches Some(p) ==> acquire::prepared(p,p.listing.context.directory,marker) &&
            (raw matches Err(reason) ==> p.result==Err(reason))
    }
    impl<H> ScratchDirectory<H> {
        pub(super) fn acquire_with_marker<A:Location<Handle=H>,C:Credentials>(location:&mut A,uid:&C,receipt:&mut Ghost<Option<acquire::Preparation<A::Error>>>,
            observed:&mut Ghost<Option<Record<H,A::Error>>>,marker:&[u8])->(r:Result<Self,ScratchAcquireError<A::Error>>)
            requires old(receipt)@ is None, old(location).candidate() is None, old(location).listing_cursor() is None, !old(location).anchored(), old(location).consistent(), old(location).fresh(),
            ensures final(observed)@ matches Some(raw) && acquisition(*old(location),*final(location),uid.effective(),marker@,raw,final(receipt)@,r),
        {
            let result=include!(concat!(env!("RUST_SCRATCH"),"/public_request.rs"));
            proof{*observed=Ghost(Some(result));}
            include!(concat!(env!("RUST_SCRATCH"),"/public_pack.rs"))
        }
        pub(super) fn acquire<A:Location<Handle=H>,C:Credentials>(location:&mut A,uid:&C,receipt:&mut Ghost<Option<acquire::Preparation<A::Error>>>,
            observed:&mut Ghost<Option<Record<H,A::Error>>>)->(r:Result<Self,ScratchAcquireError<A::Error>>)
            requires old(receipt)@ is None, old(location).candidate() is None, old(location).listing_cursor() is None, !old(location).anchored(), old(location).consistent(), old(location).fresh(),
            ensures final(observed)@ matches Some(raw) && acquisition(*old(location),*final(location),uid.effective(),b".tool-wrapper"@,raw,final(receipt)@,r),
        {include!(concat!(env!("RUST_SCRATCH"),"/public_default.rs"))}
        fn path(&self)->(r:&Vec<u8>) ensures *r==self.path,
        {include!(concat!(env!("RUST_SCRATCH"),"/public_path.rs"))}
        pub(crate) closed spec fn path_bytes(&self) -> Seq<u8> { self.path@ }
        pub(crate) closed spec fn held_lease(&self) -> Option<H> { self.lease }
        pub(crate) fn lease(&self)->(r:Option<&H>) ensures match (self.held_lease(),r) {(Some(h),Some(b))=>h==*b,(None,None)=>true,_=>false},
        {include!(concat!(env!("RUST_SCRATCH"),"/public_lease.rs"))}
    }

    impl ScratchDirectory<Owner> {
        pub(crate) closed spec fn held_file(&self) -> Option<Lease> {
            match self.held_lease() { Some(owner) => Some(owner.file), None => None }
        }

        pub(crate) fn file_lease(&self) -> (r:Option<&Lease>)
            ensures match (self.held_file(),r) {
                (Some(owner),Some(file)) => *file == owner,
                (None,None) => true,
                _ => false,
            },
        {
            match self.lease() { Some(owner) => Some(&owner.file), None => None }
        }
    }

    pub(crate) trait Sink {
        spec fn lines(&self)->Seq<(Seq<char>,Seq<u8>,i32,Result<(),i32>)>;
        fn line(&mut self,format:&str,path:&[u8],error:i32)->(r:Result<(),i32>)
            ensures final(self).lines()==old(self).lines().push((format@,path@,error,r));
    }

    fn destructor<H,R:Release<Handle=H,Error=i32>,W:Sink>(path:&[u8],lease:&mut Option<H>,io:R,sink:&mut W)
        -> (r:(R,Option<Report<i32>>))
        requires *old(lease) matches Some(h) ==> io.ready() && io.owns(h) &&
            io.phase() is Held && io.coordinate()==path@,
        ensures *final(lease) is None, native_commit::retains(&io.native(),&r.0.native()),
            match *old(lease) {
                Some(h)=>r.1 matches Some(report) && cleanup::consumed(r.0,h,report) &&
                    r.0.coordinate()==path@ && r.0.slots()==io.slots().remove(R::slot(h)),
                None=>r.1 is None && r.0==io,
            },
            match r.1 {
                Some(Report::RemovalFailed(e))=>final(sink).lines()==old(sink).lines().push(
                    (("tool wrapper: cannot remove {}: {error}")@,path@,e,final(sink).lines().last().3)),
                _=>*final(sink)==*old(sink),
            },
    {include!(concat!(env!("RUST_SCRATCH"),"/public_drop.rs"))}

    fn missing()->i32 {0} // Unreachable for a value returned by acquisition.
    impl<H> ScratchDirectory<H> {
        fn explicit<R:Release<Handle=H,Error=i32>>(&mut self,io:R)->(r:(R,Report<i32>))
            requires old(self).lease matches Some(h) && io.ready() && io.owns(h) &&
                io.phase() is Held && io.coordinate()==old(self).path@,
            ensures final(self).lease is None,final(self).path==old(self).path,
                native_commit::retains(&io.native(),&r.0.native()),
                r.0.coordinate()==old(self).path@, cleanup::consumed(r.0,old(self).lease.unwrap(),r.1),
                r.0.slots()==io.slots().remove(R::slot(old(self).lease.unwrap())),
        {include!(concat!(env!("RUST_SCRATCH"),"/public_release.rs"))}

        fn explicit_then_drop<R:Release<Handle=H,Error=i32>,W:Sink>(mut self,io:R,sink:&mut W)->(r:(R,Report<i32>))
            requires self.lease matches Some(h) && io.ready() && io.owns(h) &&
                io.phase() is Held && io.coordinate()==self.path@,
            ensures cleanup::consumed(r.0,self.lease.unwrap(),r.1), *final(sink)==*old(sink),
                native_commit::retains(&io.native(),&r.0.native()),
                r.0.slots()==io.slots().remove(R::slot(self.lease.unwrap())),
        {
            let (io,report)=self.explicit(io);
            let (io,_)=destructor(self.path.as_slice(),&mut self.lease,io,sink);
            (io,report)
        }
    }
}

verus! {
    fn release_owner<K:ReleaseKernel,W:Sink>(directory:ScratchDirectory<Owner>,kernel:K,target:Target,sink:&mut W)
        ->(r:(K,Report<i32>))
        requires directory.lease matches Some(h) && live(descriptor_view(&kernel),h), native_ready(&kernel,directory.path@),
        ensures native_commit::retains(&kernel,&r.0),
            descriptor_view(&r.0)==descriptor_view(&kernel).remove(directory.lease.unwrap().slot()),
            !live(descriptor_view(&r.0),directory.lease.unwrap()),*final(sink)==*old(sink),
    {
        let path=directory.path().clone();
        let io=ScratchLease{kernel,path:path.as_slice(),target,stage:Ghost(LeasePhase::Held)};
        let (io,report)=directory.explicit_then_drop(io,sink);
        (io.kernel,report)
    }
    pub(crate) type ProducerScratch = Option<ScratchDirectory<Owner>>;

    pub(crate) closed spec fn holds_owner<K:ReleaseKernel>(kernel:&K,scratch:ProducerScratch) -> bool {
        scratch matches Some(directory) && directory.held_lease() matches Some(owner) ==>
            live(descriptor_view(kernel),owner)
    }

    pub(crate) closed spec fn release_ready<K:ReleaseKernel>(kernel:&K,scratch:ProducerScratch) -> bool {
        &&& holds_owner(kernel,scratch)
        &&& match scratch {
            Some(directory) => (directory.held_lease() is Some) ==> native_ready(kernel,directory.path@),
            None => true,
        }
    }

    #[cfg(pinned_response)]
    pub(crate) struct ReleaseCut<K> {
        pub(crate) before:K,
        pub(crate) after:K,
        pub(crate) phase:LeasePhase<Owner,i32>,
        pub(crate) report:Option<Report<i32>>,
        pub(crate) warning:Option<(K,WriteResult)>,
    }

    #[cfg(pinned_response)]
    pub(crate) closed spec fn used_owner<K:ReleaseKernel+StderrActor>(scratch:ProducerScratch,cut:ReleaseCut<K>) -> bool
        where K::Stderr: scratch_diagnostic::Formatter,
    {
        &&& release_ready(&cut.before,scratch)
        &&& native_commit::retains(&cut.before,&cut.after)
        &&& match scratch {
            Some(directory) if directory.held_lease() is Some => {
                let owner=directory.held_lease().unwrap();
                let (cleaned,warning)=match cut.warning { Some((actor,reply))=>(actor,Some(reply)), None=>(cut.after,None) };
                &&& scratch_diagnostic::warned(&cleaned,&cut.after,directory.path@,cut.report,warning)
                &&& native_commit::retains(&cut.before,&cleaned)
                &&& descriptor_view(&cut.after)==descriptor_view(&cut.before).remove(owner.slot())
                &&& cut.report matches Some(report) &&
                    cleanup::finished::<ScratchLease<K>>(descriptor_view(&cleaned),cut.phase,owner,report)
            },
            _=>cut.before==cut.after && cut.report is None && cut.phase is Held && cut.warning is None,
        }
    }

    #[cfg(pinned_response)]
    pub(crate) proof fn owner_history<K:ReleaseKernel+StderrActor>(scratch:ProducerScratch, cut:ReleaseCut<K>)
        where K::Stderr: scratch_diagnostic::Formatter,
        requires used_owner(scratch,cut),
        ensures native_commit::retains(&cut.before,&cut.after),
    {}

    #[cfg(pinned_response)]
    pub(crate) fn drop_owner<K:ReleaseKernel+StderrActor>(scratch:ProducerScratch,kernel:K,target:Target)
        ->(r:(K,Ghost<ReleaseCut<K>>))
        where K::Stderr: scratch_diagnostic::Formatter,
        requires release_ready(&kernel,scratch),
        ensures used_owner(scratch,r.1@), r.1@.before==kernel, r.1@.after==r.0,
            native_commit::retains(&kernel,&r.0),
    {
        let ghost before=kernel;
        match scratch {
            Some(ScratchDirectory{path,mut lease})=>{
                let io=ScratchLease{kernel,path:path.as_slice(),target,stage:Ghost(LeasePhase::Held)};
                let (mut io,report)=cleanup::release_owned(io,&mut lease);
                let ghost cleaned=io.kernel;
                let reply=scratch_diagnostic::after_cleanup(&mut io.kernel,path.as_slice(),&report);
                let ghost warning=match reply {Some(written)=>Some((cleaned,written)),None=>None};
                proof {
                    assert(native_commit::unchanged_history(&cleaned,&io.kernel));
                    assert(native_commit::retains(&cleaned,&io.kernel));
                    native_commit::retain(&before,&cleaned,&io.kernel);
                    cleaned.slots_at_current_cut();
                    io.kernel.slots_at_current_cut();
                    assert(io.kernel.slots_at(cleaned.history().len() as int)==native_commit::current_slots(&cleaned));
                }
                (io.kernel,Ghost(ReleaseCut {before,after:io.kernel,phase:io.stage@,report,warning}))
            },
            None=>{
                let cut=Ghost(ReleaseCut {before,after:kernel,phase:LeasePhase::Held,report:None,warning:None});
                (kernel,cut)
            },
        }
    }

}

use crate::path_coordinates as coordinates;
verus! {
    pub(super) struct ScratchPath<K>(pub(super) Vec<u8>,pub(super) K);
    pub(super) open spec fn anchored<E>(input:Seq<u8>,reads:Seq<Result<Seq<u8>,E>>,after:Vec<u8>,r:Result<(),Reason<E>>)->bool {
        if r==Err(Reason::InvalidDirectoryPath) {
            &&& after@==input && reads.len()==0
            &&& forall|s:int,e:int| #[trigger] acquire::cuts(input,s,e) ==> !prepare::component(input.subrange(s,e))
        } else {
            exists|s:int,e:int| #[trigger] acquire::cuts(input,s,e) && prepare::component(input.subrange(s,e)) &&
                match r {
                    Ok(())=>coordinates::resolution(input.take(e),reads,Ok(after)) && coordinates::final_name(after@,input.subrange(s,e)),
                    Err(Reason::Io(errno))=>after@==input && coordinates::resolution(input.take(e),reads,Err(coordinates::ResolveError::CurrentDirectory(errno))),
                    _=>false,
                }
        }
    }
    impl<K> ScratchPath<K> {
        pub(super) fn anchor<I:coordinates::WorkingDirectory>(&mut self,io:&mut I)->(r:Result<(),Reason<I::Error>>)
            requires old(io).observations().len()==0,
            ensures anchored(old(self).0@,final(io).observations(),final(self).0,r), final(self).1==old(self).1,
                coordinates::cwd_effect(*old(io),*final(io)),
        {
            let entry=include!(concat!(env!("RUST_SCRATCH"),"/public_entry.rs"))?;
            let ghost path=self.0@;
            let ghost (at,end)=choose|s:int,e:int| #[trigger] acquire::cuts(path,s,e) && entry@==path.take(e) && prepare::component(path.subrange(s,e));
            proof {
                assert(entry@.skip(at) =~= path.subrange(at,end));
                if at>0 { assert(entry@[at-1]==path[at-1]); }
            }
            let coordinate=Ghost(at);
            include!(concat!(env!("RUST_SCRATCH"),"/public_anchor.rs"))
        }
    }
}

verus! {
    enum Part<E> { Prefix(Seq<char>,Seq<u8>), Words(Seq<char>), Os(E) }
    spec fn message<E>(reason:Reason<E>)->Part<E> {
        match reason {
            Reason::InvalidMarkerName=>Part::Words("invalid marker name"@),
            Reason::InvalidDirectoryPath=>Part::Words("scratch path must name a directory entry"@),
            Reason::UnsafeDirectory=>Part::Words("not a private directory owned by the caller"@),
            Reason::InvalidMarker=>Part::Words("invalid scratch marker"@),
            Reason::UnmarkedContents=>Part::Words("contains files but has no scratch marker"@),
            Reason::Io(e)=>Part::Os(e),
        }
    }
    trait Formatter<E> {
        spec fn writes(&self)->Seq<(Part<E>,Result<(),u8>)>;
        fn prefix(&mut self,format:&str,path:&[u8])->(r:Result<(),u8>)
            ensures final(self).writes()==old(self).writes().push((Part::Prefix(format@,path@),r));
        fn write_str(&mut self,text:&str)->(r:Result<(),u8>)
            ensures final(self).writes()==old(self).writes().push((Part::Words(text@),r));
        fn os(&mut self,error:&E)->(r:Result<(),u8>)
            ensures final(self).writes()==old(self).writes().push((Part::Os(*error),r));
    }
    impl<E> ScratchAcquireError<E> {
        fn source(&self)->(r:Option<&E>)
            ensures match self.reason {Reason::Io(e)=>r matches Some(cause) && *cause==e,_=>r is None},
        {include!(concat!(env!("RUST_SCRATCH"),"/public_source.rs"))}
        fn fmt<W:Formatter<E>>(&self,f:&mut W)->(r:Result<(),u8>)
            ensures ({
                let begin=old(f).writes().len() as int;
                let out=final(f).writes();
                &&& out.len()>begin && out.take(begin)==old(f).writes()
                &&& out[begin].0==Part::Prefix("scratch directory {}: "@,self.path@)
                &&& if out[begin].1 is Err {out.len()==begin+1 && r==out[begin].1}
                    else {out.len()==begin+2 && out.last()==(message(self.reason),r)}
            }),
        {include!(concat!(env!("RUST_SCRATCH"),"/public_fmt.rs"))}
    }

    spec fn framed(prefix:Seq<u8>,fields:Seq<Vec<u8>>)->Seq<u8>
        decreases fields.len(),
    {if fields.len()==0 {prefix.push(0)} else {framed(prefix,fields.drop_last())+fields.last()@.push(0)}}

    proof fn concat_fnv(h:u64,x:Seq<u8>,y:Seq<u8>)
        ensures stable_id::fnv(h,x+y)==stable_id::fnv(stable_id::fnv(h,x),y),
        decreases y.len(),
    {
        if y.len()>0 {
            assert((x+y).drop_last() =~= x+y.drop_last());
            concat_fnv(h,x,y.drop_last());
            assert((x+y).last()==y.last());
        } else {assert(x+y =~= x);}
    }

    // A client of the actual public methods, for arbitrary field count and
    // arbitrary bytes including empty fields and embedded zero bytes.
    fn identifier(prefix:&[u8],fields:&[Vec<u8>])->(r:String)
        ensures r@.len()==16 && forall|i:int| 0<=i<16 ==> #[trigger] r@[i]==stable_id::hex_at(
            stable_id::fnv(14_695_981_039_346_656_037,framed(prefix@,fields@)),i),
    {
        let mut id=stable_id::StableId::new(prefix);
        let mut i=0usize;
        while i<fields.len()
            invariant i<=fields.len(),id.value()==stable_id::fnv(14_695_981_039_346_656_037,framed(prefix@,fields@.take(i as int))),
            decreases fields.len()-i,
        {
            let bytes=&fields[i];
            proof {
                assert(fields@.take(i as int+1).drop_last() =~= fields@.take(i as int));
                assert(fields@.take(i as int+1).last()==*bytes);
                concat_fnv(14_695_981_039_346_656_037,framed(prefix@,fields@.take(i as int)),bytes@.push(0));
            }
            id.push(bytes);
            i+=1;
        }
        proof{assert(fields@.take(i as int) =~= fields@);}
        id.finish()
    }
}
