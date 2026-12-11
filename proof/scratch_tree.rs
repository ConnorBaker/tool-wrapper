//! Compose the synchronous child calls of the native traversal. Each receipt
//! records one invocation. Child indices decrease in completion order.
use super::*;
use crate::cleanup::Observation;
use crate::native_unlink::{self, Target};
use crate::scratch_lease::named_cleanup::NamedRemoval;

verus! {
    pub(in crate::scratch_lease) type Path=Seq<Seq<u8>>;
    pub(in crate::scratch_lease) struct Level { pub(in crate::scratch_lease) parent:Option<i32>, pub(in crate::scratch_lease) name:Seq<u8>, pub(in crate::scratch_lease) slot:Option<i32>, pub(in crate::scratch_lease) calls:Seq<Call>, pub(in crate::scratch_lease) reply:Reply }
    spec fn self_target(f:Level,c:Call)->bool {
        f.slot is None || c.op==Operation::Unlink(AT_REMOVEDIR) || c.op==Operation::UnlinkPath
    }
    spec fn legal(f:Level,c:Call)->bool {
        if self_target(f,c) {
            c.base==f.parent.unwrap_or(AT_FDCWD) && c.name==f.name &&
              (c.op==Operation::Unlink(0) || c.op==Operation::Unlink(AT_REMOVEDIR) || c.op==Operation::UnlinkPath)
        } else {
            c.base==f.slot.unwrap() && prepare::component(c.name) &&
              (c.op==Operation::Recurse || c.op==Operation::Unlink(0))
        }
    }
    spec fn shape(f:Level)->bool {
        &&& forall|i:int| 0<=i<f.calls.len() ==> legal(f,#[trigger] f.calls[i])
        &&& f.reply is Ok ==> f.calls.len()>0 && self_target(f,f.calls.last()) &&
            (f.calls.last().reply is Ok || f.calls.last().reply==Err(ENOENT))
    }

    proof fn from_stream(reads:Seq<Option<Result<Key,i32>>>,all:Seq<Call>,i:int,j:int,fd:i32,parent:Option<i32>,name:Seq<u8>,r:Reply)
        requires 0<=i<reads.len(),0<=j<=all.len(),stopped(reads,all,i,j,fd,parent,name,r),
        ensures shape(Level{parent,name,slot:Some(fd),calls:all.skip(j),reply:r}),
    {
        let f=Level{parent,name,slot:Some(fd),calls:all.skip(j),reply:r};
        let n=reads.len()-i-1;
        assert forall|p:int| 0<=p<f.calls.len() implies legal(f,#[trigger] f.calls[p]) by {
            assert(f.calls[p]==all[j+p]);
            if p<n {assert(completed(reads[i+p],all[j+p],fd));}
            else {assert(f.calls[p]==all.last());}
        }
        if r is Ok {assert(f.calls.last()==all.last());}
    }

    spec fn opened(fd:Result<i32,i32>)->Option<i32> { match fd { Ok(s)=>Some(s),Err(_)=>None } }
    proof fn from_walk<B:Branch,K:Open<B>,S:Children,A:Actions>(before:K,after:K,from:S,to:S,prior:A,next:A,parent:Option<i32>,name:Seq<u8>,r:Reply)
        requires walked(before,after,from,to,prior,next,parent,name,r),
        ensures shape(Level{parent,name,slot:opened(after.request().3),calls:next.calls().skip(prior.calls().len() as int),reply:r}),
    {
        let j=prior.calls().len() as int;
        let calls=next.calls().skip(j);
        match after.request().3 {
            Ok(fd) if after.streams().last().1 is Ok => {
                from_stream(to.reads(),next.calls(),from.reads().len() as int,j,fd,parent,name,r);
            },
            _ => {
                if next.calls()==prior.calls() {assert(calls =~= Seq::empty());}
                else {assert(calls =~= seq![next.calls().last()]);}
            },
        }
    }

    pub(in crate::scratch_lease) struct Frame { pub(in crate::scratch_lease) level:Level, pub(in crate::scratch_lease) nested:Map<int,nat> }
    spec fn routed(frames:Seq<Frame>,limit:int,calls:Seq<Call>,edges:Map<int,nat>)->bool {
        forall|p:int| 0<=p<calls.len() && #[trigger] calls[p].op==Operation::Recurse ==> {
            let n=edges[p] as int;
            &&& edges.contains_key(p) && n<limit
            &&& frames[n].level.parent==Some(calls[p].base)
            &&& frames[n].level.name==calls[p].name && frames[n].level.reply==calls[p].reply
        }
    }
    pub(in crate::scratch_lease) closed spec fn linked(frames:Seq<Frame>,index:int)->bool {
        let f=frames[index];
        shape(f.level) && routed(frames,index,f.level.calls,f.nested)
    }
    pub(in crate::scratch_lease) closed spec fn pending(frames:Seq<Frame>,calls:Seq<Call>,edges:Map<int,nat>)->bool {
        routed(frames,frames.len() as int,calls,edges)
    }

    // Record a physical unlink immediately. For a recursive call append its
    // already-completed return under the ordinal of the suspended parent.
    proof fn record_direct(frames:Seq<Frame>,calls:Seq<Call>,edges:Map<int,nat>,c:Call)
        requires pending(frames,calls,edges),c.op!=Operation::Recurse,
        ensures pending(frames,calls.push(c),edges),
    {}
    proof fn record_return(frames:Seq<Frame>,calls:Seq<Call>,edges:Map<int,nat>,fd:i32,name:Seq<u8>,reply:Reply)
        requires frames.len()>0,pending(frames,calls,edges),frames.last().level.parent==Some(fd),
            frames.last().level.name==name,frames.last().level.reply==reply,
        ensures pending(frames,calls.push(Call{base:fd,name,op:Operation::Recurse,reply}),edges.insert(calls.len() as int,(frames.len()-1) as nat)),
    {}
    proof fn finish_frame(frames:Seq<Frame>,f:Frame)
        requires shape(f.level),pending(frames,f.level.calls,f.nested),
            forall|i:int| 0<=i<frames.len() ==> #[trigger] linked(frames,i),
        ensures forall|i:int| 0<=i<=frames.len() ==> #[trigger] linked(frames.push(f),i),
    {
        let next=frames.push(f);
        assert forall|i:int| 0<=i<=frames.len() implies #[trigger] linked(next,i) by {
            let here=next[i];
            if i<frames.len() {assert(linked(frames,i));}
            assert forall|p:int| 0<=p<here.level.calls.len() && #[trigger] here.level.calls[p].op==Operation::Recurse implies {
                let c=here.level.calls[p]; let n=here.nested[p] as int;
                &&& here.nested.contains_key(p) && n<i
                &&& next[n].level.parent==Some(c.base) && next[n].level.name==c.name && next[n].level.reply==c.reply
            } by {
                let n=here.nested[p] as int;
                assert(next[n]==frames[n]);
            }
        }
    }
    pub(super) struct PendingFrame { start:nat, calls:Seq<Call>, children:Map<int,nat> }

    pub(in crate::scratch_lease) trait Branch: Sized + Journal {
        type Open: Open<Self>;
        type Stream: Children;

        // The native call enters a fresh stack frame. No namespace operation
        // occurs until the driver issues its first request from that frame.
        fn enter(&mut self, depth:Ghost<nat>) -> (r:(Self::Open,Self::Stream))
            ensures *final(self)==*old(self), r.1.depth()==depth@;
    }

    pub(in crate::scratch_lease) open spec fn storage_frame<B:Journal>(before:&B,after:&B)->bool {
        &&& after.entries()==before.entries()
        &&& after.unlinks()==before.unlinks()
        &&& after.stable_local()==before.stable_local()
        &&& after.coordinates()==before.coordinates()
        &&& after.root_lookup()==before.root_lookup()
    }

    spec fn at_cut(original:native_unlink::Entries, log:Seq<native_unlink::UnlinkObservation>, i:int)->native_unlink::Entries {
        if i==0 {original} else {log[i-1].after}
    }

    spec fn physical(original:native_unlink::Entries, log:Seq<native_unlink::UnlinkObservation>, end:native_unlink::Entries)->bool {
        &&& end==at_cut(original,log,log.len() as int)
        &&& forall|i:int| 0<=i<log.len() ==> (#[trigger] log[i]).authoritative() && log[i].before==at_cut(original,log,i)
    }

    proof fn append_physical(original:native_unlink::Entries, log:Seq<native_unlink::UnlinkObservation>, step:native_unlink::UnlinkObservation)
        requires physical(original,log,step.before),step.authoritative(),
        ensures physical(original,log.push(step),step.after),
    {
        let after=log.push(step);
        assert forall|i:int| 0<=i<after.len() implies (#[trigger] after[i]).authoritative() && after[i].before==at_cut(original,after,i) by {
            if i<log.len() {assert(after[i]==log[i]);} else {assert(after[i]==step);}
            if i>0 {assert(after[i-1]==log[i-1]);}
        }
    }

    // The current frame has not returned, so its parent and result are
    // irrelevant to the raw syscall projection. Its start is the actual cut
    // in the shared kernel trace when the frame was entered.
    spec fn pending_level(frame:PendingFrame)->Frame {
        let level=Level {parent:None,name:Seq::empty(),slot:None,calls:frame.calls,reply:Ok(())};
        Frame {level,nested:frame.children}
    }

    spec fn pending_native(frames:Seq<Frame>,frame:PendingFrame,abi:Target)->Seq<NativeReply> {
        native_trace(expanded(frames.push(pending_level(frame)),
            frames.len(),frame.calls.len(),Seq::empty()),abi)
    }

    proof fn native_direct(frames:Seq<Frame>,before:PendingFrame,after:PendingFrame,call:Call,target:Target)
        requires after.calls==before.calls.push(call),after.children==before.children,call.op!=Operation::Recurse,
        ensures pending_native(frames,after,target)==pending_native(frames,before,target).push(native_call(target,call)),
    {
        let i=frames.len(); let n=before.calls.len(); let path=Seq::<Seq<u8>>::empty();
        let a=frames.push(pending_level(before)); let b=frames.push(pending_level(after));
        assert(a.take(i as int) =~= b.take(i as int));
        assert(after.calls.take(n as int) =~= before.calls);
        assert(before.calls.take(n as int) =~= before.calls);
        native_agree(a,b,i,i,n,path,path,target);
        native_append(expanded(b,i,n,path),seq![Effect{path,call}],target);
        assert(pending_native(frames,after,target) =~= pending_native(frames,before,target).push(native_call(target,call)));
    }

    impl<B:Branch> Recursive<B> {
        pub(super) proof fn binding_view(&self)
            ensures self.bindings()==self.kernel.descriptors(),
        {}

        pub(super) proof fn same_storage(before:&Self,after:&Self)
            requires storage_frame(&before.kernel,&after.kernel), before.pending==after.pending,
                before.finished==after.finished,before.target==after.target,before.origin==after.origin,
            ensures before.accounted()==after.accounted(), uninterrupted(before,after),
                before.calls()==after.calls(),
        {}

        spec fn raw_accounted(&self)->bool {
            &&& self.pending@.start<=self.kernel.unlinks().len()
            &&& unlink_reports(&self.kernel).skip(self.pending@.start as int)==pending_native(self.finished@,self.pending@,self.target)
        }

        fn recorded(&mut self, before:Ghost<Self>, call:Ghost<Call>)
            requires before@.accounted(), call@.op!=Operation::Recurse,
                old(self).pending==before@.pending, old(self).finished==before@.finished,
                old(self).target==before@.target, old(self).origin==before@.origin,
                native_unlink::observed(&before@.kernel,&old(self).kernel,
                       native_call(before@.target,call@).0,call@.reply),
            ensures final(self).accounted(), final(self).completions()==before@.completions(),
                final(self).calls()==before@.calls().push(call@), final(self).span()==before@.span(),
                final(self).raw_ops()==old(self).raw_ops(), final(self).bindings()==before@.bindings(),
        {
            proof {
                let preceding=self.pending@;
                let frames=self.finished@;
                let next=PendingFrame {start:preceding.start,calls:preceding.calls.push(call@),children:preceding.children};
                record_direct(frames,preceding.calls,preceding.children,call@);
                native_direct(frames,preceding,next,call@,self.target);
                append_physical(self.origin@,before@.kernel.unlinks(),self.kernel.unlinks().last());
                assert(self.kernel.unlinks() =~= before@.kernel.unlinks().push(self.kernel.unlinks().last()));
                let raw=self.kernel.unlinks().last();
                let report=native_call(self.target,call@);
                assert((raw.request,native_unlink::result(raw.raw))==report);
                assert(unlink_reports(&self.kernel) =~= unlink_reports(&before@.kernel).push(report));
                assert(unlink_reports(&self.kernel).skip(preceding.start as int) =~=
                    unlink_reports(&before@.kernel).skip(preceding.start as int).push(native_call(self.target,call@)));
                self.pending=Ghost(next);
            }
        }
    }

    impl<B:Branch> Actions for Recursive<B> {
        closed spec fn calls(&self)->Seq<Call> {self.pending@.calls}
        closed spec fn completions(&self)->Seq<Frame> {self.finished@}
        closed spec fn raw_ops(&self)->Seq<NativeReply> {unlink_reports(&self.kernel)}
        closed spec fn bindings(&self)->crate::native_dirstream::Bindings {self.kernel.descriptors()}
        closed spec fn span(&self)->(nat,Target,native_unlink::Entries) {(self.pending@.start,self.target,self.origin@)}
        closed spec fn accounted(&self)->bool {
            &&& self.raw_accounted()
            &&& self.kernel.stable_local()
            &&& physical(self.origin@,self.kernel.unlinks(),self.kernel.entries())
            &&& pending(self.finished@,self.pending@.calls,self.pending@.children)
            &&& forall|i:int| 0<=i<self.finished@.len() ==> #[trigger] linked(self.finished@,i)
        }

        fn unlink(&mut self,path:&[u8])->(r:Reply) {
            let ghost before=*self;
            let r = native_unlink::unlink(&mut self.kernel,self.target,path);
            self.recorded(Ghost(before),Ghost(Call{base:AT_FDCWD,name:path@,op:Operation::UnlinkPath,reply:r}));
            r
        }

        fn unlinkat(&mut self,base:i32,name:&[u8],flags:u32)->(r:Reply) {
            let ghost before=*self;
            let r = native_unlink::unlinkat(&mut self.kernel,self.target,base,name,flags);
            self.recorded(Ghost(before),Ghost(Call{base,name:name@,op:Operation::Unlink(flags),reply:r}));
            r
        }

    }

    impl<B:Branch> Recursive<B> {
        pub(super) fn recurse(&mut self,base:i32,name:&[u8],depth:Ghost<nat>)->(r:Reply)
            requires old(self).accounted(), prepare::component(name@), depth@>0, base>=0,
            ensures final(self).accounted(), uninterrupted(old(self),final(self)),
                final(self).bindings()==old(self).bindings(),
                final(self).calls()==old(self).calls().push(Call{base,name:name@,op:Operation::Recurse,reply:r}),
            decreases depth@, 0nat,
        {
            let ghost parent = self.pending@;
            let (mut open,mut stream) = self.kernel.enter(Ghost((depth@-1) as nat));
            proof {
                self.pending=Ghost(PendingFrame {start:self.kernel.unlinks().len(),calls:Seq::empty(),children:Map::empty()});
                assert(unlink_reports(&self.kernel).skip(self.pending@.start as int) =~= Seq::empty());
                assert(pending_native(self.finished@,self.pending@,self.target) =~= Seq::empty());
                assert(self.accounted());
            }
            let ghost prior = (*self,open,stream);
            let r = walk(&mut open,&mut stream,self,Some(base),name,Ghost((depth@-1) as nat));
            proof {
                let level = Level {parent:Some(base),name:name@,slot:opened(open.request().3),calls:self.calls(),reply:r};
                let child = Frame {level,nested:self.pending@.children};
                let observed=self.pending@;
                let nested=self.finished@;
                let older=old(self).finished@;
                assert(prior.0.pending@.calls =~= Seq::empty());
                assert(self.calls().skip(prior.0.calls().len() as int) =~= self.calls());
                from_walk(prior.1,open,prior.2,stream,prior.0,*self,Some(base),name@,r);
                assert(shape(level));
                finish_frame(self.finished@,child);
                let slot=self.finished@.len();
                self.finished=Ghost(self.finished@.push(child));
                assert(self.completions().take(old(self).completions().len() as int) =~= old(self).completions());
                assert forall|p:int| 0<=p<parent.calls.len() && #[trigger] parent.calls[p].op==Operation::Recurse implies {
                    let n=parent.children[p] as int;
                    &&& parent.children.contains_key(p) && n<self.finished@.len()
                    &&& self.finished@[n].level.parent==Some(parent.calls[p].base)
                    &&& self.finished@[n].level.name==parent.calls[p].name
                    &&& self.finished@[n].level.reply==parent.calls[p].reply
                } by { assert(self.finished@[parent.children[p] as int] == old(self).finished@[parent.children[p] as int]); }
                record_return(self.finished@,parent.calls,parent.children,base,name@,r);
                let resumed=PendingFrame {
                    start:parent.start,
                    calls:parent.calls.push(Call{base,name:name@,op:Operation::Recurse,reply:r}),
                    children:parent.children.insert(parent.calls.len() as int,slot),
                };
                let before=older.push(pending_level(parent));
                let after=self.finished@.push(pending_level(resumed));
                let child_view=nested.push(pending_level(observed));
                let n=parent.calls.len();
                let path=Seq::<Seq<u8>>::empty();
                let parent_index=self.finished@.len();
                assert(before.take(older.len() as int) =~= after.take(older.len() as int));
                assert(resumed.calls.take(n as int) =~= parent.calls);
                assert(parent.calls.take(n as int) =~= parent.calls);
                native_agree(before,after,older.len(),parent_index,n,path,path,self.target);
                assert(child_view.take(slot as int) =~= after.take(slot as int));
                let child_count=observed.calls.len();
                let at=path;
                native_agree(child_view,after,slot,slot,child_count,path,at,self.target);
                native_append(expanded(after,parent_index,n,path),expanded(after,slot,child_count,at),self.target);
                assert(self.raw_ops().skip(parent.start as int) =~=
                    old(self).raw_ops().skip(parent.start as int)+self.raw_ops().skip(observed.start as int));
                self.pending=Ghost(resumed);
            }
            r
        }
    }
    pub(in crate::scratch_lease) struct Effect { pub(in crate::scratch_lease) path:Path, pub(in crate::scratch_lease) call:Call }
    pub(in crate::scratch_lease) type NativeReply = (native_unlink::Call,Reply);

    pub(in crate::scratch_lease) closed spec fn unlink_reports<K:native_unlink::Kernel + ?Sized>(kernel:&K)->Seq<NativeReply> {
        kernel.unlinks().map_values(|e:native_unlink::UnlinkObservation| (e.request,native_unlink::result(e.raw)))
    }

    spec fn native_call(target:Target, call:Call)->NativeReply {
        let number = match call.op {
            Operation::UnlinkPath => native_unlink::unlink_call(target.abi(),call.name),
            Operation::Unlink(flags) => native_unlink::at_call(target.abi(),call.base,call.name,flags),
            Operation::Recurse => arbitrary(),
        };
        (number,call.reply)
    }

    pub(in crate::scratch_lease) closed spec fn native_trace(trace:Seq<Effect>,target:Target)->Seq<NativeReply> {
        trace.map_values(|event:Effect| native_call(target,event.call))
    }
    pub(in crate::scratch_lease) closed spec fn expanded(frames:Seq<Frame>,index:nat,count:nat,target:Path)->Seq<Effect>
        decreases index,count
    {
        if index>=frames.len() || count==0 || count>frames[index as int].level.calls.len() {Seq::empty()}
        else {
            let frame=frames[index as int];
            let p=(count-1) as int;
            let c=frame.level.calls[p];
            let path=if self_target(frame.level,c) {target} else {target.push(c.name)};
            expanded(frames,index,p as nat,target) +
              if c.op==Operation::Recurse {
                  let n=frame.nested[p];
                  if n<index {expanded(frames,n,frames[n as int].level.calls.len(),path)} else {Seq::empty()}
              } else {seq![Effect{path,call:c}]}
        }
    }
    proof fn native_append(first:Seq<Effect>,next:Seq<Effect>,target:Target)
        ensures native_trace(first+next,target) == native_trace(first,target)+native_trace(next,target),
    {
        assert(native_trace(first+next,target) =~= native_trace(first,target)+native_trace(next,target));
    }

    // Resolving a namespace coordinate never changes the native request.
    proof fn native_agree(a:Seq<Frame>,b:Seq<Frame>,i:nat,j:nat,n:nat,x:Path,y:Path,target:Target)
        requires i<a.len(), i<=j<b.len(), a.take(i as int)==b.take(i as int),
            n<=a[i as int].level.calls.len(), n<=b[j as int].level.calls.len(),
            a[i as int].level.calls.take(n as int)==b[j as int].level.calls.take(n as int),
            forall|p:int| 0<=p<n && #[trigger] a[i as int].level.calls[p].op==Operation::Recurse ==>
                a[i as int].nested[p]==b[j as int].nested[p] && (a[i as int].nested[p]<i)==(b[j as int].nested[p]<j),
        ensures native_trace(expanded(a,i,n,x),target)==native_trace(expanded(b,j,n,y),target),
        decreases i,n,
    {
        if n==0 { return; }
        let p=(n-1) as nat;
        let left=a[i as int]; let right=b[j as int];
        assert(left.level.calls.take(p as int) =~= right.level.calls.take(p as int));
        assert(left.level.calls.take(n as int)[p as int]==left.level.calls[p as int]);
        assert(right.level.calls.take(n as int)[p as int]==right.level.calls[p as int]);
        assert(left.level.calls[p as int]==right.level.calls[p as int]);
        native_agree(a,b,i,j,p,x,y,target);
        let call=left.level.calls[p as int];
        let x1=if self_target(left.level,call) {x} else {x.push(call.name)};
        let y1=if self_target(right.level,call) {y} else {y.push(call.name)};
        if call.op==Operation::Recurse {
            let k=left.nested[p as int];
            assert(k==right.nested[p as int]);
            if k<i {
                assert(a.take(i as int)[k as int]==a[k as int]);
                assert(b.take(i as int)[k as int]==b[k as int]);
                assert(a.take(k as int) =~= b.take(k as int));
                let n1=a[k as int].level.calls.len();
                native_agree(a,b,k,k,n1,x1,y1,target);
                native_append(expanded(a,i,p,x),expanded(a,k,n1,x1),target);
                native_append(expanded(b,j,p,y),expanded(b,k,n1,y1),target);
            }
        } else {
            native_append(expanded(a,i,p,x),seq![Effect{path:x1,call}],target);
            native_append(expanded(b,j,p,y),seq![Effect{path:y1,call}],target);
        }
    }

    pub(in crate::scratch_lease) closed spec fn under(target:Path,path:Path)->bool {
        path.len()>=target.len() && path.take(target.len() as int)==target
    }
    pub(in crate::scratch_lease) closed spec fn confined(trace:Seq<Effect>,target:Path)->bool {
        forall|i:int| 0<=i<trace.len() ==> under(target,#[trigger] trace[i].path) && trace[i].call.op!=Operation::Recurse
    }

    proof fn all_levels(frames:Seq<Frame>,index:nat,count:nat,target:Path)
        requires index<frames.len(),count<=frames[index as int].level.calls.len(),
            forall|i:int| 0<=i<=index ==> #[trigger] linked(frames,i),
        ensures confined(expanded(frames,index,count,target),target),
            count==frames[index as int].level.calls.len() && frames[index as int].level.reply is Ok ==> {
                let effects=expanded(frames,index,count,target);
                &&& effects.len()>0 && effects.last().path==target
                &&& effects.last().call.reply is Ok || effects.last().call.reply==Err(ENOENT)
            },
        decreases index,count,
    {
        let frame=frames[index as int];
        assert(linked(frames,index as int));
        if count>0 {
            let p=(count-1) as int;
            let call=frame.level.calls[p];
            let prefix=expanded(frames,index,p as nat,target);
            all_levels(frames,index,p as nat,target);
            let trace=expanded(frames,index,count,target);
            assert(legal(frame.level,call));
            if call.op==Operation::Recurse {
                let n=frame.nested[p];
                let child=target.push(call.name);
                let subtree=expanded(frames,n,frames[n as int].level.calls.len(),child);
                all_levels(frames,n,frames[n as int].level.calls.len(),child);
                assert(trace =~= prefix+subtree);
                assert(confined(prefix,target));
                assert(confined(subtree,child));
                assert forall|k:int| 0<=k<trace.len() implies under(target,#[trigger] trace[k].path) && trace[k].call.op!=Operation::Recurse by {
                    if k<prefix.len() {assert(trace[k]==prefix[k]);}
                    else {
                        let q=k-prefix.len();
                        assert(trace[k]==subtree[q]);
                        assert(under(child,subtree[q].path));
                        assert(subtree[q].path.take(child.len() as int)==child);
                        assert(subtree[q].path.take(target.len() as int) =~= target);
                    }
                }
            } else {
                assert forall|k:int| 0<=k<trace.len() implies under(target,#[trigger] trace[k].path) && trace[k].call.op!=Operation::Recurse by {
                    if k<prefix.len() {assert(trace[k]==prefix[k]);}
                    else {
                        let path=if self_target(frame.level,call) {target} else {target.push(call.name)};
                        assert(trace[k]==(seq![Effect{path,call}])[0]);
                        assert(path.take(target.len() as int) =~= target);
                    }
                }
            }
        }
    }

    // A capture from the public named operation also covers a failed first
    // lstat or a root symlink, neither of which enters the directory walker.
    proof fn from_root<B:Branch,K:Open<B>,S:Children,A:Actions>(sample:(Location,Result<Stat,i32>),before:K,after:K,from:S,to:S,prior:A,next:A,name:Seq<u8>,r:Reply)
        requires root_result(sample,before,after,from,to,prior,next,name,r),
        ensures shape(Level{parent:None,name,slot:match sample.1 {
                    Ok(s) if s.mode & 0o170000 != 0o120000 => opened(after.request().3),_=>None
                },calls:next.calls().skip(prior.calls().len() as int),reply:r}),
    {
        match sample.1 {
            Ok(s) if s.mode & 0o170000 != 0o120000 => from_walk(before,after,from,to,prior,next,None,name,r),
            _=>{
                let calls=next.calls().skip(prior.calls().len() as int);
                if sample.1 is Err {assert(calls =~= Seq::empty());}
                else {assert(calls =~= seq![next.calls().last()]);}
            }
        }
    }

    pub(in crate::scratch_lease) type Namespace=Set<Path>;
    pub(in crate::scratch_lease) closed spec fn subtree(entries:Namespace,target:Path)->Option<crate::cleanup::Tree> {
        if entries.contains(target) {Some(entries.filter(|p:Path| under(target,p) && p.len()>target.len()))} else {None}
    }
    // Each unlink can remove just its own directory entry. A successful
    // removal, or ENOENT for that target, observes the entry absent afterwards.
    // An error can still leave that one entry gone. Bindings and the namespace
    // outside the deletion stay stable between the sampled primitive effects.
    spec fn primitive(before:Namespace,after:Namespace,e:Effect)->bool {
        &&& after==before || after==before.remove(e.path)
        &&& (e.call.reply is Ok || e.call.reply==Err(ENOENT)) ==> !after.contains(e.path)
    }

    // The binding table names entries by directory object and component.
    // Ordered tree coordinates are its view under a stable resolved scope.
    spec fn reached(universe:Namespace,entries:native_unlink::Entries,coordinates:Map<native_unlink::Name,Path>)->Namespace {
        universe.filter(|path:Path| exists|key:native_unlink::Name| #[trigger] entries.contains_key(key)
            && coordinates.contains_key(key) && coordinates[key]==path)
    }

    proof fn namespace_step(before:native_unlink::Entries, after:native_unlink::Entries,
        coordinates:Map<native_unlink::Name,Path>, universe:Namespace, key:native_unlink::Name, effect:Effect)
        requires
            coordinates.contains_key(key), coordinates[key]==effect.path,
            forall|other:native_unlink::Name| #[trigger] coordinates.contains_key(other) && coordinates[other]==effect.path ==> other==key,
            native_unlink::name_effect(before,after,Some(key),effect.call.reply),
            effect.call.reply==Err(ENOENT) ==> !after.contains_key(key),
        ensures primitive(reached(universe,before,coordinates),reached(universe,after,coordinates),effect),
    {
        let current=reached(universe,after,coordinates);
        let earlier=reached(universe,before,coordinates);
        if effect.call.reply is Ok {
            assert(current =~= earlier.remove(effect.path)) by {
                assert forall|p:Path| current.contains(p) implies earlier.contains(p) && p!=effect.path by {
                    let witness=choose|n:native_unlink::Name| #[trigger] after.contains_key(n) &&
                        coordinates.contains_key(n) && coordinates[n]==p;
                    assert(before.contains_key(witness) && witness!=key);
                }
                assert forall|p:Path| earlier.contains(p) && p!=effect.path implies current.contains(p) by {
                    let witness=choose|n:native_unlink::Name| #[trigger] before.contains_key(n) &&
                        coordinates.contains_key(n) && coordinates[n]==p;
                    assert(after.contains_key(witness));
                }
            }
        } else if effect.call.reply==Err(ENOENT) {
            assert(!current.contains(effect.path)) by {
                if current.contains(effect.path) {
                    let witness=choose|n:native_unlink::Name| #[trigger] after.contains_key(n) &&
                        coordinates.contains_key(n) && coordinates[n]==effect.path;
                    assert(witness==key);
                }
            }
        }
    }
    pub(in crate::scratch_lease) closed spec fn samples(trace:Seq<Effect>,states:Seq<Namespace>)->bool {
        states.len()==trace.len()+1 && forall|i:int| 0<=i<trace.len() ==>
            primitive(states[i],states[i+1],#[trigger] trace[i])
    }
    proof fn prefix_state(trace:Seq<Effect>,states:Seq<Namespace>,target:Path,n:nat)
        requires n<=trace.len(),confined(trace,target),samples(trace,states),
        ensures states[n as int].subset_of(states[0]),
            forall|p:Path| !under(target,p) ==> (#[trigger] states[n as int].contains(p))==states[0].contains(p),
        decreases n,
    {
        if n>0 {
            let i=(n-1) as int;
            prefix_state(trace,states,target,i as nat);
            assert(primitive(states[i],states[n as int],trace[i]));
            assert(under(target,trace[i].path));
            assert forall|p:Path| !under(target,p) implies (#[trigger] states[n as int].contains(p))==states[0].contains(p) by {
                assert(p!=trace[i].path);
            }
        }
    }

    pub(in crate::scratch_lease) closed spec fn reachable_children(entries:Namespace,target:Path)->bool {
        forall|p:Path| (#[trigger] entries.contains(p)) && under(target,p) ==> entries.contains(target)
    }
    proof fn released_tree(frames:Seq<Frame>,last:nat,target:Path,states:Seq<Namespace>)
        requires last<frames.len(), forall|i:int| 0<=i<=last ==> #[trigger] linked(frames,i),
            states.len()>0,states[0].contains(target),reachable_children(states.last(),target),
            samples(expanded(frames,last,frames[last as int].level.calls.len(),target),states),
        ensures ({
            let after=states.last();
            let before=states[0];
            &&& crate::cleanup::pruned(subtree(before,target).unwrap(),subtree(after,target),frames[last as int].level.reply)
            &&& frames[last as int].level.reply is Ok ==> forall|p:Path| under(target,p) ==> !#[trigger] after.contains(p)
            &&& forall|p:Path| !under(target,p) ==> (#[trigger] after.contains(p))==before.contains(p)
        }),
    {
        let frame=frames[last as int].level;
        let trace=expanded(frames,last,frame.calls.len(),target);
        all_levels(frames,last,frame.calls.len(),target);
        prefix_state(trace,states,target,trace.len());
        let at=trace.len() as int;
        assert(states[at]==states.last());
        if frame.reply is Ok {
            let i=at-1;
            assert(trace[i]==trace.last());
            assert(primitive(states[i],states[at],trace[i]));
        }
    }

    spec fn root_frame(sample:(Location,Result<Stat,i32>),probe:Result<i32,i32>,name:Seq<u8>,r:Reply,calls:Seq<Call>,edges:Map<int,nat>)->Frame {
        let slot=match sample.1 {Ok(s) if s.mode & 0o170000 != 0o120000=>opened(probe),_=>None};
        Frame{level:Level{parent:None,name,slot,calls,reply:r},nested:edges}
    }
    pub(in crate::scratch_lease) struct CoordinateScope {
        pub(in crate::scratch_lease) paths:Namespace,
        pub(in crate::scratch_lease) names:Map<native_unlink::Name,Path>,
    }

    pub(in crate::scratch_lease) closed spec fn namespace_at(scope:CoordinateScope, entries:native_unlink::Entries)->Namespace {
        reached(scope.paths,entries,scope.names)
    }

    pub(in crate::scratch_lease) closed spec fn matches_selection(scope:CoordinateScope, event:native_unlink::UnlinkObservation, path:Path)->bool {
        &&& event.selection matches Some(key)
        &&& scope.names.contains_key(key) && scope.names[key]==path
        &&& forall|other:native_unlink::Name| #[trigger] scope.names.contains_key(other) && scope.names[other]==path ==> other==key
    }

    proof fn sampled_scope(scope:CoordinateScope, initial:native_unlink::Entries,
            log:Seq<native_unlink::UnlinkObservation>, end:native_unlink::Entries,
            trace:Seq<Effect>, abi:Target) -> (states:Seq<Namespace>)
        requires physical(initial,log,end), log.len()==trace.len(),
            log.map_values(|e:native_unlink::UnlinkObservation| (e.request,native_unlink::result(e.raw)))==native_trace(trace,abi),
            forall|i:int| 0<=i<trace.len() ==> matches_selection(scope,log[i],(#[trigger] trace[i]).path),
        ensures states.len()>0,states[0]==namespace_at(scope,initial),states.last()==namespace_at(scope,end),samples(trace,states),
    {
        let states=Seq::new(log.len()+1,|i:int| namespace_at(scope,at_cut(initial,log,i)));
        assert forall|i:int| 0<=i<trace.len() implies primitive(states[i],states[i+1],#[trigger] trace[i]) by {
            let event=log[i];
            let effect=trace[i];
            assert(event.authoritative() && event.before==at_cut(initial,log,i));
            let reports=log.map_values(|e:native_unlink::UnlinkObservation| (e.request,native_unlink::result(e.raw)));
            assert(reports[i]==(event.request,native_unlink::result(event.raw)));
            assert(native_trace(trace,abi)[i]==native_call(abi,effect.call));
            assert(native_unlink::result(event.raw)==effect.call.reply);
            let key=event.selection.unwrap();
            assert(matches_selection(scope,event,effect.path));
            namespace_step(event.before,event.after,scope.names,scope.paths,key,effect);
        }
        states
    }

    // The scope supplies coordinates for native directory entries. Its
    // lookup obligation is separate from chronology and state-change laws.
    pub(in crate::scratch_lease) trait Journal:native_unlink::Kernel {
        spec fn coordinates(&self) -> CoordinateScope;
        spec fn root_lookup(&self) -> crate::native_dirstream::RootLookup;
        spec fn stable_scope(&self, target:Path) -> bool;

        proof fn located(&self, prior:&Self, target:Path, trace:Seq<Effect>, abi:Target)
            requires prior.stable_scope(target), confined(trace,target),
                prior.unlinks().len()==0, unlink_reports(self)==native_trace(trace,abi),
            ensures self.coordinates()==prior.coordinates(),
                reachable_children(namespace_at(self.coordinates(),self.entries()),target),
                forall|i:int| 0<=i<trace.len() ==> matches_selection(self.coordinates(),self.unlinks()[i],(#[trigger] trace[i]).path);
    }

    impl<B:Branch> Recursive<B> {
        pub(in crate::scratch_lease) closed spec fn namespace(&self)->Namespace {namespace_at(self.kernel.coordinates(),self.kernel.entries())}
        pub(in crate::scratch_lease) closed spec fn stable_scope(&self,target:Path)->bool {self.kernel.stable_scope(target)}
    }

    fn remove_named<T:PathStatus,B:Branch,K:Open<B>,S:Children>(
        status:&mut T,kernel:&mut K,streams:&mut S,actions:&mut Recursive<B>,
        path:&[u8],target:Ghost<Path>,
    ) -> (r:Reply)
        requires old(actions).accounted(), !path@.contains(0u8), old(actions).calls().len()==0,
            old(actions).span().0==0, old(actions).raw_ops().len()==0, old(actions).stable_scope(target@),
            old(actions).namespace().contains(target@),
        ensures crate::cleanup::pruned(subtree(old(actions).namespace(),target@).unwrap(),
                subtree(final(actions).namespace(),target@),r),
            final(status).sampled().0==Location::Path(path@),
            r is Ok ==> forall|p:Path| under(target@,p) ==> !#[trigger] final(actions).namespace().contains(p),
            forall|p:Path| !under(target@,p) ==>
                (#[trigger] final(actions).namespace().contains(p)) == old(actions).namespace().contains(p),
    {
        let r = Named {path}.remove(status,kernel,streams,actions);
        proof {
            let sample = status.sampled();
            let frame = root_frame(sample,kernel.request().3,path@,r,
                actions.calls().skip(old(actions).calls().len() as int),actions.pending@.children);
            let frames=actions.finished@;
            assert(frame.level.calls =~= actions.calls());
            let tree=frames.push(frame);
            let count=frame.level.calls.len();
            let trace=expanded(tree,frames.len(),count,target@);
            let pending_view=frames.push(pending_level(actions.pending@));
            assert(tree.take(frames.len() as int) =~= pending_view.take(frames.len() as int));
            native_agree(pending_view,tree,frames.len(),frames.len(),count,Seq::empty(),target@,actions.target);
            from_root(sample,*old(kernel),*kernel,*old(streams),*streams,*old(actions),*actions,path@,r);
            finish_frame(frames,frame);
            all_levels(tree,frames.len(),count,target@);
            let log=actions.kernel.unlinks();
            assert(unlink_reports(&actions.kernel) =~= native_trace(trace,actions.target));
            actions.kernel.located(&old(actions).kernel,target@,trace,actions.target);
            assert(old(actions).kernel.unlinks().len()==0);
            assert(old(actions).origin@==old(actions).kernel.entries());
            assert(actions.origin@==old(actions).origin@);
            let states=sampled_scope(actions.kernel.coordinates(),actions.origin@,log,actions.kernel.entries(),trace,actions.target);
            released_tree(tree,frames.len(),target@,states);
        }
        r
    }

    pub(in crate::scratch_lease) struct Removal<T,K,S,B> {
        pub(in crate::scratch_lease) status:T,
        pub(in crate::scratch_lease) kernel:K,
        pub(in crate::scratch_lease) stream:S,
        pub(in crate::scratch_lease) actions:Recursive<B>,
        pub(in crate::scratch_lease) target:Ghost<Path>,
    }

    impl<T:PathStatus,B:Branch,K:Open<B>,S:Children> NamedRemoval for Removal<T,K,S,B> {
        closed spec fn stable_binding(&self,path:Seq<u8>)->bool {
            &&& self.actions.kernel.root_lookup() matches Some((spelling,_)) && spelling==path
            &&& self.actions.accounted() && self.actions.calls().len()==0
            &&& self.actions.span().0==0 && self.actions.raw_ops().len()==0
            &&& self.actions.stable_scope(self.target@)
        }
        closed spec fn tree(&self)->Option<crate::cleanup::Tree> {subtree(self.actions.namespace(),self.target@)}
        closed spec fn outside(&self)->crate::cleanup::Tree {
            self.actions.namespace().filter(|p:Path| !under(self.target@,p))
        }
        closed spec fn sampled(&self)->Option<Seq<u8>> {
            match self.status.sampled().0 {Location::Path(path)=>Some(path),_=>None}
        }

        fn remove_dir_all(&mut self,path:&[u8])->(r:Reply) {
            let r=remove_named(&mut self.status,&mut self.kernel,&mut self.stream,&mut self.actions,path,self.target);
            assert(self.outside() =~= old(self).outside());
            r
        }
    }

    pub(in crate::scratch_lease) trait RemovalOwner: Sized + crate::cleanup::Cleanup<Error=i32> {
        type Status:PathStatus;
        type Open:Open<Self::Branch>;
        type Stream:Children;
        type Branch:Branch;

        spec fn requested_path(&self) -> Seq<u8>;
        spec fn target(&self) -> Path;

        // Borrow the physical observations for the already locked name.
        fn removal(&mut self, name:&[u8]) -> (io:Removal<Self::Status,Self::Open,Self::Stream,Self::Branch>)
            requires old(self).locked(), old(self).requested_path()==name@,
                old(self).observation() matches Observation::Path(Ok(Some(id)),Some(_)) && id == old(self).identity(),
            ensures *final(self) == *old(self), io.target@==old(self).target(), io.stable_binding(name@),
                io.tree()==old(self).observation()->Path_1;

        // Commit the result of the checked tree operation to the lease phase.
        fn completed_removal(&mut self, io:Removal<Self::Status,Self::Open,Self::Stream,Self::Branch>,
            effect:Ghost<(Seq<u8>,Reply,crate::cleanup::Tree,Option<crate::cleanup::Tree>)>)
            requires old(self).locked(), old(self).requested_path()==effect@.0,
                old(self).observation() == Observation::Path(Ok(Some(old(self).identity())),Some(effect@.2)),
                io.sampled()==Some(effect@.0), effect@.3 == io.tree(),
                crate::cleanup::pruned(effect@.2,effect@.3,effect@.1),
            ensures final(self).identity()==old(self).identity(), final(self).description()==old(self).description(), final(self).locked(),
                final(self).requested_path() == effect@.0,
                final(self).observation() == Observation::Remove(old(self).identity(),effect@.1,effect@.2,effect@.3);
    }

    pub(in crate::scratch_lease) fn remove<F:RemovalOwner>(owner:&mut F,path:&[u8]) -> (r:Reply)
        requires old(owner).locked(), old(owner).requested_path()==path@, !path@.contains(0u8),
            old(owner).observation() matches Observation::Path(Ok(Some(id)),Some(_)) && id == old(owner).identity(),
        ensures final(owner).identity()==old(owner).identity(), final(owner).description()==old(owner).description(), final(owner).locked(),
            final(owner).requested_path()==path@,
            final(owner).observation() matches Observation::Remove(target,reply,before,after) &&
                target==old(owner).identity() && reply==r && before==old(owner).observation()->Path_1->Some_0 &&
                crate::cleanup::pruned(before,after,r),
    {
        let mut scope = owner.removal(path);
        let ghost before = scope.tree().unwrap();
        let r = scope.remove_dir_all(path);
        let ghost after = scope.tree();
        owner.completed_removal(scope,Ghost((path@,r,before,after)));
        r
    }

    // Observe an arbitrary child of a completed frame. Its position in the
    // flattened history is determined by all previously completed siblings.
    proof fn chronological(frames:Seq<Frame>,index:nat,p:nat,count:nat,target:Path)
        requires index<frames.len(),p<count<=frames[index as int].level.calls.len(),linked(frames,index as int),
        ensures ({
            let frame=frames[index as int];
            let c=frame.level.calls[p as int];
            let prefix=expanded(frames,index,p,target);
            let full=expanded(frames,index,count,target);
            let path=if self_target(frame.level,c) {target} else {target.push(c.name)};
            &&& prefix.len()<=full.len() && full.take(prefix.len() as int)==prefix
            &&& if c.op==Operation::Recurse {
                let n=frame.nested[p as int];
                let nested=expanded(frames,n,frames[n as int].level.calls.len(),target.push(c.name));
                &&& frames[n as int].level.parent==Some(c.base) && frames[n as int].level.name==c.name
                &&& frames[n as int].level.reply==c.reply
                &&& prefix.len()+nested.len()<=full.len()
                &&& full.subrange(prefix.len() as int,(prefix.len()+nested.len()) as int)==nested
            } else {
                prefix.len()<full.len() && full[prefix.len() as int]==Effect{path,call:c}
            }
        }),
        decreases count,
    {
        let frame=frames[index as int];
        let full=expanded(frames,index,count,target);
        let prefix=expanded(frames,index,p,target);
        let c=frame.level.calls[p as int];
        assert(legal(frame.level,c));
        if count>p+1 {
            let prev=expanded(frames,index,(count-1) as nat,target);
            chronological(frames,index,p,(count-1) as nat,target);
            assert(full.take(prev.len() as int) =~= prev);
            assert(full.take(prefix.len() as int) =~= prefix);
            if c.op==Operation::Recurse {
                let n=frame.nested[p as int];
                let part=expanded(frames,n,frames[n as int].level.calls.len(),target.push(c.name));
                assert(full.subrange(prefix.len() as int,(prefix.len()+part.len()) as int) =~= part);
            }
        } else {
            assert(full.take(prefix.len() as int) =~= prefix);
            if c.op==Operation::Recurse {
                let n=frame.nested[p as int];
                let part=expanded(frames,n,frames[n as int].level.calls.len(),target.push(c.name));
                assert(full.subrange(prefix.len() as int,(prefix.len()+part.len()) as int) =~= part);
            }
        }
    }

    // A child loses its first file and then its iterator fails. The parent's
    // recursive call returns that error. Neither directory reached its rmdir.
    proof fn partial_child_example(k:Key,d:Key)
        requires k.name@==seq![b'f'],k.dtype==DT_REG,d.name@==seq![b'd'],d.dtype==DT_DIR,
    {
        reveal_with_fuel(expanded, 4);
        let root=seq![b'r']; let dir=seq![b'd']; let file=seq![b'f'];
        let target=seq![root]; let child_path=target.push(dir); let reply:Reply=Err(5);
        let removed=Call{base:8,name:file,op:Operation::Unlink(0),reply:Ok(())};
        let recurse=Call{base:7,name:dir,op:Operation::Recurse,reply};
        let child=Frame{level:Level{parent:Some(7),name:dir,slot:Some(8),calls:seq![removed],reply},nested:Map::empty()};
        let parent=Frame{level:Level{parent:None,name:root,slot:Some(7),calls:seq![recurse],reply},nested:Map::empty().insert(0,0)};
        let frames=seq![child,parent];
        assert(prepare::component(file) && prepare::component(dir)) by {
            assert(!file.contains(0u8) && !file.contains(b'/') && !dir.contains(0u8) && !dir.contains(b'/'));
        }
        assert(stopped(seq![Some(Ok(k)),Some(Err(5))],child.level.calls,0,0,8,Some(7),dir,reply));
        assert(stopped(seq![Some(Ok(d))],parent.level.calls,0,0,7,None,root,reply));
        assert(linked(frames,0) && linked(frames,1));
        let trace=expanded(frames,1,1,target);
        assert(expanded(frames,0,1,child_path) =~= seq![Effect{path:child_path.push(file),call:removed}]);
        assert(trace =~= seq![Effect{path:child_path.push(file),call:removed}]);
        let old=Set::empty().insert(target).insert(child_path).insert(child_path.push(file));
        let after=old.remove(child_path.push(file));
        assert(target.len()==1 && child_path.len()==2 && child_path.push(file).len()==3);
        assert(samples(trace,seq![old,after]));
        assert(after.contains(target) && after.contains(child_path) && !after.contains(child_path.push(file)));
    }
}
