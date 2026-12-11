//! Observable ownership, error and presentation contracts of the public scratch API.
use super::*;
use crate::{acquire, cleanup, prepare, stable_id};
use crate::{cleanup::ScratchRelease, prepare::ScratchFailure};

verus! {
    pub(super) type Reason<E>=prepare::ScratchFailure<E>;
    type Report<E>=cleanup::ScratchRelease<E>;
    pub(super) type Record<H,E>=Result<H,Reason<E>>;
    pub(super) struct ScratchDirectory<H> {pub(super) path:Vec<u8>,pub(super) lease:Option<H>}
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
        fn lease(&self)->(r:Option<&H>) ensures match (self.lease,r) {(Some(h),Some(b))=>h==*b,(None,None)=>true,_=>false},
        {include!(concat!(env!("RUST_SCRATCH"),"/public_lease.rs"))}
    }

    type Attempt<E>=(Seq<u8>,Option<Report<E>>);
    trait Named:Reopen { spec fn coordinate(&self)->Seq<u8>; }
    impl<K:Linux> Named for ScratchLease<'_,K> {
        closed spec fn coordinate(&self)->Seq<u8> {self.path@}
    }
    fn invoke<R:Named>(io:&mut R,path:&[u8],slot:&mut Option<R::Lease>,attempt:&mut Ghost<Option<Attempt<<R::Directory as Cleanup>::Error>>>)
        ->(r:Option<Report<<R::Directory as Cleanup>::Error>>)
        requires *old(slot) matches Some(h) ==> old(io).phase() is Held && old(io).owns(h) && old(io).coordinate()==path@,
        ensures final(attempt)@==Some((path@,r)), *final(slot) is None, match *old(slot) {
            Some(h)=>r matches Some(report) && cleanup::consumed(*final(io),h,report),
            None=>r is None && *final(io)==*old(io),
        },
    {
        let r=cleanup::release_owned(io,slot);
        proof{*attempt=Ghost(Some((path@,r)));}
        r
    }
    trait Sink {
        spec fn lines(&self)->Seq<(Seq<char>,Seq<u8>,i32,Result<(),i32>)>;
        fn line(&mut self,format:&str,path:&[u8],error:i32)->(r:Result<(),i32>)
            ensures final(self).lines()==old(self).lines().push((format@,path@,error,r));
    }
    fn missing()->i32 {0} // Unreachable for a value returned by acquisition.
    impl<H> ScratchDirectory<H> {
        fn explicit<R:Named<Lease=H,Directory=D>,D:Cleanup<Error=i32>>(&mut self,io:&mut R,attempt:&mut Ghost<Option<Attempt<i32>>>)->(r:Report<i32>)
            requires old(self).lease matches Some(h) && old(io).owns(h) && old(io).phase() is Held && old(io).coordinate()==old(self).path@,
            ensures final(self).lease is None,final(self).path==old(self).path,
                final(attempt)@==Some((old(self).path@,Some(r))) && cleanup::consumed(*final(io),old(self).lease.unwrap(),r),
        {include!(concat!(env!("RUST_SCRATCH"),"/public_release.rs"))}

        fn destructor<R:Named<Lease=H,Directory=D>,D:Cleanup<Error=i32>,W:Sink>(&mut self,io:&mut R,
            sink:&mut W,attempt:&mut Ghost<Option<Attempt<i32>>>)
            requires old(self).lease matches Some(h) ==> old(io).owns(h) && old(io).phase() is Held && old(io).coordinate()==old(self).path@,
            ensures final(self).lease is None,final(self).path==old(self).path,
                final(attempt)@ matches Some((name,result)) && name==old(self).path@ && (
                    match old(self).lease {
                        Some(h)=>result matches Some(report) && cleanup::consumed(*final(io),h,report),
                        None=>result is None && *old(io)==*final(io),
                    }) && (
                    match result {
                        Some(Report::RemovalFailed(e))=>final(sink).lines()==old(sink).lines().push(
                            (("tool wrapper: cannot remove {}: {error}")@,name,e,final(sink).lines().last().3)),
                        _=>*final(sink)==*old(sink),
                    }),
        {include!(concat!(env!("RUST_SCRATCH"),"/public_drop.rs"))}

        fn explicit_then_drop<R:Named<Lease=H,Directory=D>,D:Cleanup<Error=i32>,W:Sink>(mut self,io:&mut R,sink:&mut W)->(r:Report<i32>)
            requires self.lease matches Some(h) && old(io).owns(h) && old(io).phase() is Held && old(io).coordinate()==self.path@,
            ensures cleanup::consumed(*final(io),self.lease.unwrap(),r), *final(sink)==*old(sink),
        {
            let mut first: Ghost<Option<Attempt<i32>>> = Ghost(None);
            let r=self.explicit(io,&mut first);
            self.destructor(io,sink,&mut first);
            r
        }
    }
}

// Instantiate the constructor's resulting coordinates and live handle with
// the Linux release port. All scratch-specific descriptor and pathname
// obligations in the generic explicit-then-Drop theorem are supplied here.
verus! {
    fn release_owner<K:Linux,W:Sink>(directory:ScratchDirectory<Owner>,kernel:K,sink:&mut W)->(r:(K,Report<i32>))
        requires directory.lease matches Some(h) && live(kernel.table(),h),
        ensures !live(r.0.table(),directory.lease.unwrap()),*final(sink)==*old(sink),
    {
        let path=directory.path().clone();
        let mut io=ScratchLease{kernel,path:path.as_slice(),stage:Ghost(LeasePhase::Held)};
        let report=directory.explicit_then_drop(&mut io,sink);
        (io.kernel,report)
    }
    fn drop_owner<K:Linux,W:Sink>(mut directory:ScratchDirectory<Owner>,kernel:K,sink:&mut W)
        ->(r:(K,Ghost<Option<Attempt<i32>>>))
        requires directory.lease matches Some(h) ==> live(kernel.table(),h),
        ensures r.1@ matches Some((path,report)) && path==directory.path@ &&
            (match directory.lease {Some(h)=>!live(r.0.table(),h) && report is Some,None=>r.0==kernel && report is None}) &&
            (match report {
                Some(Report::RemovalFailed(e))=>final(sink).lines()==old(sink).lines().push(
                    (("tool wrapper: cannot remove {}: {error}")@,path,e,final(sink).lines().last().3)),
                _=>*final(sink)==*old(sink),
            }),
    {
        let path=directory.path().clone();
        let mut io=ScratchLease{kernel,path:path.as_slice(),stage:Ghost(LeasePhase::Held)};
        let mut record=Ghost(None);
        directory.destructor(&mut io,sink,&mut record);
        (io.kernel,record)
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
