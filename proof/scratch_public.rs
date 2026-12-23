//! Observable ownership, error and presentation contracts of the public scratch API.
use super::*;
use crate::cleanup::ScratchRelease;
use crate::{cleanup, prepare, stable_id};
use crate::{diagnostic_exit::WriteResult, native_diagnostic::Actor, scratch_diagnostic};

verus! {
    pub(super) type Reason<E>=prepare::ScratchFailure<E>;
    pub(crate) type Report<E>=cleanup::ScratchRelease<E>;
    pub(crate) struct ScratchDirectory {pub(super) path:Vec<u8>,pub(super) lease:Option<Owner>}
    pub(super) struct ScratchAcquireError<E> {pub(super) path:Vec<u8>,pub(super) reason:Reason<E>}
    impl ScratchDirectory {
        fn path(&self)->(r:&Vec<u8>) ensures *r==self.path,
        { &self.path }
        pub(crate) closed spec fn path_bytes(&self) -> Seq<u8> { self.path@ }
        pub(crate) closed spec fn held_lease(&self) -> Option<Owner> { self.lease }
        pub(crate) fn lease(&self)->(r:Option<&Owner>) ensures match (self.held_lease(),r) {(Some(h),Some(b))=>h==*b,(None,None)=>true,_=>false},
        { self.lease.as_ref() }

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

    fn missing()->i32 {0} // Unreachable for a value returned by acquisition.
    // The explicit result belongs to the completed cleanup. Dropping the
    // consumed directory afterwards has no lease and emits no diagnostic.
    fn release_owner<K:ReleaseKernel+Actor>(directory:ScratchDirectory,kernel:K,target:Target)
        ->(r:(K,Report<i32>))
        requires directory.lease matches Some(h) && live(descriptor_view(&kernel),h), native_ready(&kernel,directory.path@),
        ensures before_warning(&kernel,&r.0,target,directory.path@,directory.lease,Some(r.1)),
            !live(descriptor_view(&r.0),directory.lease.unwrap()),
    {
        let ScratchDirectory{path,mut lease}=directory;
        let mut kernel=kernel;
        let report=cleanup::release_owned(&mut kernel,target,path.as_slice(),&mut lease)
            .unwrap_or_else(|| ScratchRelease::Unexamined(missing()));
        let ghost released=kernel;
        let (after,cut)=drop_owner(Some(ScratchDirectory{path,lease}),kernel,target);
        assert(cut@.before==released && cut@.after==released);
        assert(cut@.report is None && cut@.warning is None);
        (after,report)
    }
    pub(crate) type ProducerScratch = Option<ScratchDirectory>;

    pub(crate) closed spec fn holds_owner<K:Physical>(kernel:&K,scratch:ProducerScratch) -> bool {
        match scratch {
            Some(directory) => directory.held_lease() matches Some(owner) ==> live(descriptor_view(kernel),owner),
            None => true,
        }
    }

    pub(super) proof fn handoff<K:Physical>(kernel:&K,dir:ScratchDirectory)
        requires !dir.path@.contains(0u8), dir.lease matches Some(owner) && live(descriptor_view(kernel),owner),
        ensures holds_owner(kernel,Some(dir)), release_spelling(Some(dir)),
    {}

    pub(crate) proof fn no_scratch<K:ReleaseKernel>(kernel:&K)
        ensures release_ready(kernel,None),
    {}

    pub(crate) open spec fn owner_slot_live<K:ReleaseKernel>(kernel:&K,scratch:ProducerScratch) -> bool {
        match scratch {
            Some(dir) => dir.held_file() matches Some(file) ==> owns_lease(
                native_directory::descriptors(native_commit::current_slots(kernel)),file.slot(),file.description()),
            None => true,
        }
    }

    pub(crate) proof fn owner_slot<K:ReleaseKernel>(kernel:&K,scratch:ProducerScratch)
        requires holds_owner(kernel,scratch),
        ensures owner_slot_live(kernel,scratch),
    { kernel.slots_at_current_cut(); }

    pub(crate) proof fn owner_retained<K:ReleaseKernel>(before:&K,after:&K,scratch:ProducerScratch)
        requires holds_owner(before,scratch), owner_slot_live(after,scratch),
        ensures holds_owner(after,scratch),
    { after.slots_at_current_cut(); }

    pub(crate) open spec fn release_spelling(scratch:ProducerScratch) -> bool {
        scratch matches Some(dir) ==> dir.held_lease() is Some ==> !dir.path_bytes().contains(0u8)
    }

    pub(crate) open spec fn release_ready<K:ReleaseKernel>(kernel:&K,scratch:ProducerScratch) -> bool {
        holds_owner(kernel,scratch) && release_spelling(scratch)
    }
    pub(crate) struct ReleaseCut<K> {
        pub(crate) before:K,
        pub(crate) namespace:K,
        pub(crate) after:K,
        pub(crate) target:Target,
        pub(crate) report:Option<Report<i32>>,
        pub(crate) warning:Option<(K,WriteResult)>,
    }
    spec fn before_warning<K:ReleaseKernel>(before:&K,cleaned:&K,target:Target,path:Seq<u8>,
        lease:Option<Owner>,report:Option<Report<i32>>) -> bool
    {
        match (lease,report) {
            (Some(owner),Some(report)) => cleanup::released(before,cleaned,target,path,owner,report),
            (None,None) => *before==*cleaned,
            _ => false,
        }
    }
    pub(crate) closed spec fn used_owner<K:ReleaseKernel+Actor>(scratch:ProducerScratch,cut:ReleaseCut<K>) -> bool
    {
        &&& release_ready(&cut.before,scratch)
        &&& native_commit::retains(&cut.before,&cut.after)
        &&& match scratch {
            Some(directory) => {
                let (cleaned,warning)=match cut.warning { Some((actor,reply))=>(actor,Some(reply)), None=>(cut.after,None) };
                &&& native_commit::unchanged_history(&cut.before,&cut.namespace)
                &&& if directory.held_lease() is Some {
                    native_ready(&cut.namespace,directory.path@) && holds_owner(&cut.namespace,scratch)
                } else { cut.namespace == cut.before }
                &&& before_warning(&cut.namespace,&cleaned,cut.target,directory.path@,directory.held_lease(),cut.report)
                &&& scratch_diagnostic::warned(&cleaned,&cut.after,directory.path@,cut.report,warning)
                &&& descriptor_view(&cut.after)==descriptor_view(&cleaned)
            },
            None=>cut.namespace==cut.before && cut.before==cut.after && cut.report is None && cut.warning is None,
        }
    }
    pub(crate) proof fn no_scratch_cut<K:ReleaseKernel+Actor>(cut:ReleaseCut<K>)
        requires used_owner(None,cut),
        ensures cut.before == cut.after,
    {}
    pub(crate) proof fn owner_history<K:ReleaseKernel+Actor>(scratch:ProducerScratch, cut:ReleaseCut<K>)
        requires used_owner(scratch,cut),
        ensures native_commit::retains(&cut.before,&cut.after),
    {}
    pub(crate) fn drop_owner<K:ReleaseKernel+Actor>(scratch:ProducerScratch,mut kernel:K,target:Target)
        ->(r:(K,Ghost<ReleaseCut<K>>))
        requires release_ready(&kernel,scratch),
        ensures used_owner(scratch,r.1@), r.1@.target==target, r.1@.before==kernel, r.1@.after==r.0,
            native_commit::retains(&kernel,&r.0),
    {
        let ghost before=kernel;
        match scratch {
            Some(ScratchDirectory{path,mut lease})=>{
                if let Some(owner) = &lease {
                    kernel.cleanup_view(path.as_slice(),owner);
                    proof {
                        before.slots_at_current_cut();
                        kernel.slots_at_current_cut();
                        assert(native_commit::current_slots(&before)==native_commit::current_slots(&kernel));
                    }
                }
                let ghost namespace=kernel;
                let ghost owner=lease;
                let report=cleanup::release_owned(&mut kernel,target,path.as_slice(),&mut lease);
                let ghost cleaned=kernel;
                assert(before_warning(&namespace,&cleaned,target,path@,owner,report));
                proof { native_commit::retain(&before,&namespace,&cleaned); }
                let reply=scratch_diagnostic::after_cleanup(&mut kernel,path.as_slice(),&report);
                let ghost warning=match reply {Some(written)=>Some((cleaned,written)),None=>None};
                proof {
                    assert(native_commit::unchanged_history(&cleaned,&kernel));
                    assert(native_commit::retains(&cleaned,&kernel));
                    native_commit::retain(&before,&cleaned,&kernel);
                    cleaned.slots_at_current_cut();
                    kernel.slots_at_current_cut();
                    assert(kernel.slots_at(cleaned.history().len() as int)==native_commit::current_slots(&cleaned));
                }
                (kernel,Ghost(ReleaseCut {target,before,namespace,after:kernel,report,warning}))
            },
            None=>{
                let cut=Ghost(ReleaseCut {target,before,namespace:before,after:kernel,report:None,warning:None});
                (kernel,cut)
            },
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
        { self.reason.presentation().err() }
        fn fmt<W:Formatter<E>>(&self,f:&mut W)->(r:Result<(),u8>)
            ensures ({
                let begin=old(f).writes().len() as int;
                let out=final(f).writes();
                &&& out.len()>begin && out.take(begin)==old(f).writes()
                &&& out[begin].0==Part::Prefix("scratch directory {}: "@,self.path@)
                &&& if out[begin].1 is Err {out.len()==begin+1 && r==out[begin].1}
                    else {out.len()==begin+2 && out.last()==(message(self.reason),r)}
            }),
        {
            f.prefix("scratch directory {}: ", &self.path)?;
            match self.reason.presentation() {
                Ok(text) => f.write_str(text),
                Err(error) => f.os(error),
            }
        }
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
