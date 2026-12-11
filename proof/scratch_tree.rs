//! Compose the synchronous child calls of the native traversal. Each receipt
//! records one invocation. Child indices decrease in completion order.
use super::*;
use crate::cleanup::Observation;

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
    proof fn from_walk<K:Open,S:Children,A:Actions>(before:K,after:K,from:S,to:S,prior:A,next:A,parent:Option<i32>,name:Seq<u8>,r:Reply)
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
    // The child completion carries its own syscall observations. Its frame is
    // closed before its call is appended to the suspended parent's journal.
    proof fn returned_walk<K:Open,S:Children,A:Actions>(before:K,after:K,from:S,to:S,prior:A,next:A,fd:i32,name:Seq<u8>,r:Reply,
        frames:Seq<Frame>,children:Map<int,nat>,parent_calls:Seq<Call>,parent_edges:Map<int,nat>)
        requires walked(before,after,from,to,prior,next,Some(fd),name,r),
            pending(frames,next.calls().skip(prior.calls().len() as int),children),
            pending(frames,parent_calls,parent_edges),
            forall|i:int| 0<=i<frames.len() ==> #[trigger] linked(frames,i),
        ensures ({
            let level=Level{parent:Some(fd),name,slot:opened(after.request().3),calls:next.calls().skip(prior.calls().len() as int),reply:r};
            let log=frames.push(Frame{level,nested:children});
            &&& forall|i:int| 0<=i<log.len() ==> #[trigger] linked(log,i)
            &&& pending(log,parent_calls.push(Call{base:fd,name,op:Operation::Recurse,reply:r}),parent_edges.insert(parent_calls.len() as int,frames.len()))
        }),
    {
        from_walk(before,after,from,to,prior,next,Some(fd),name,r);
        let f=Frame{level:Level{parent:Some(fd),name,slot:opened(after.request().3),calls:next.calls().skip(prior.calls().len() as int),reply:r},nested:children};
        finish_frame(frames,f);
        let log=frames.push(f);
        assert forall|p:int| 0<=p<parent_calls.len() && #[trigger] parent_calls[p].op==Operation::Recurse implies {
            let c=parent_calls[p]; let n=parent_edges[p] as int;
            &&& parent_edges.contains_key(p) && n<log.len()
            &&& log[n].level.parent==Some(c.base) && log[n].level.name==c.name && log[n].level.reply==c.reply
        } by {let n=parent_edges[p] as int;assert(log[n]==frames[n]);}
        record_return(log,parent_calls,parent_edges,fd,name,r);
    }
    pub(in crate::scratch_lease) struct Effect { path:Path, fd:i32, name:Seq<u8>, flags:Operation, reply:Reply }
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
              } else {seq![Effect{path,fd:c.base,name:c.name,flags:c.op,reply:c.reply}]}
        }
    }
    pub(in crate::scratch_lease) closed spec fn under(target:Path,path:Path)->bool {
        path.len()>=target.len() && path.take(target.len() as int)==target
    }
    spec fn confined(trace:Seq<Effect>,target:Path)->bool {
        forall|i:int| 0<=i<trace.len() ==> under(target,#[trigger] trace[i].path) && trace[i].flags!=Operation::Recurse
    }

    proof fn all_levels(frames:Seq<Frame>,index:nat,count:nat,target:Path)
        requires index<frames.len(),count<=frames[index as int].level.calls.len(),
            forall|i:int| 0<=i<=index ==> #[trigger] linked(frames,i),
        ensures confined(expanded(frames,index,count,target),target),
            count==frames[index as int].level.calls.len() && frames[index as int].level.reply is Ok ==> {
                let effects=expanded(frames,index,count,target);
                &&& effects.len()>0 && effects.last().path==target
                &&& effects.last().reply is Ok || effects.last().reply==Err(ENOENT)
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
                assert forall|k:int| 0<=k<trace.len() implies under(target,#[trigger] trace[k].path) && trace[k].flags!=Operation::Recurse by {
                    if k<prefix.len() {assert(trace[k]==prefix[k]);}
                    else {
                        let q=k-prefix.len();
                        assert(trace[k]==subtree[q]);
                        assert(subtree[q].path.take(child.len() as int)==child);
                        assert(subtree[q].path.take(target.len() as int) =~= target);
                    }
                }
            } else {
                assert forall|k:int| 0<=k<trace.len() implies under(target,#[trigger] trace[k].path) && trace[k].flags!=Operation::Recurse by {
                    if k<prefix.len() {assert(trace[k]==prefix[k]);}
                    else {
                        let path=if self_target(frame.level,call) {target} else {target.push(call.name)};
                        assert(trace[k]==(seq![Effect{path,fd:call.base,name:call.name,flags:call.op,reply:call.reply}])[0]);
                        assert(path.take(target.len() as int) =~= target);
                    }
                }
            }
        }
    }

    // A capture from the public named operation also covers a failed first
    // lstat or a root symlink, neither of which enters the directory walker.
    proof fn from_root<K:Open,S:Children,A:Actions>(sample:(Location,Result<Stat,i32>),before:K,after:K,from:S,to:S,prior:A,next:A,name:Seq<u8>,r:Reply)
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
        &&& (e.reply is Ok || e.reply==Err(ENOENT)) ==> !after.contains(e.path)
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
    // Close the named call just as a recursive return closes a child. The
    // supplied state samples describe individual primitive replies only.
    proof fn named_release<K:Open,S:Children,A:Actions>(sample:(Location,Result<Stat,i32>),before:K,after:K,from:S,to:S,prior:A,next:A,name:Seq<u8>,r:Reply,
        frames:Seq<Frame>,children:Map<int,nat>,target:Path,states:Seq<Namespace>)
        requires root_result(sample,before,after,from,to,prior,next,name,r),
            pending(frames,next.calls().skip(prior.calls().len() as int),children),
            forall|i:int| 0<=i<frames.len() ==> #[trigger] linked(frames,i),
            states.len()>0,states[0].contains(target),reachable_children(states.last(),target),
            ({
                let f=root_frame(sample,after.request().3,name,r,next.calls().skip(prior.calls().len() as int),children);
                samples(expanded(frames.push(f),frames.len(),f.level.calls.len(),target),states)
            }),
        ensures crate::cleanup::pruned(subtree(states[0],target).unwrap(),subtree(states.last(),target),r),
            r is Ok ==> forall|p:Path| under(target,p) ==> !#[trigger] states.last().contains(p),
            forall|p:Path| !under(target,p) ==> (#[trigger] states.last().contains(p))==states[0].contains(p),
    {
        let f=root_frame(sample,after.request().3,name,r,next.calls().skip(prior.calls().len() as int),children);
        from_root(sample,before,after,from,to,prior,next,name,r);
        finish_frame(frames,f);
        released_tree(frames.push(f),frames.len(),target,states);
    }

    // The port describes physical unlink replies and their namespace samples.
    // The named syscall driver supplies the outer frame and its reply.
    pub(in crate::scratch_lease) trait Journal:Actions {
        spec fn namespace(&self) -> Namespace;
        spec fn frames(&self) -> Seq<Frame>;
        spec fn edges(&self) -> Map<int,nat>;
        spec fn states(&self) -> Seq<Namespace>;

        proof fn observed(&self, prior:&Self, target:Path, level:Level)
            requires level.parent is None,
                level.calls == self.calls().skip(prior.calls().len() as int),
            ensures pending(self.frames(),level.calls,self.edges()),
                forall|i:int| 0 <= i < self.frames().len() ==> #[trigger] linked(self.frames(),i),
                self.states().len() > 0, self.states()[0] == prior.namespace(),
                self.states().last() == self.namespace(), reachable_children(self.namespace(),target),
                ({
                    let f = Frame {level,nested:self.edges()};
                    samples(expanded(self.frames().push(f),self.frames().len(),level.calls.len(),target),self.states())
                });
    }

    fn remove_named<T:PathStatus,K:Open,S:Children,A:Journal>(
        status:&mut T,kernel:&mut K,streams:&mut S,actions:&mut A,
        path:&[u8],target:Ghost<Path>,
    ) -> (r:Reply)
        requires old(actions).namespace().contains(target@),
        ensures crate::cleanup::pruned(subtree(old(actions).namespace(),target@).unwrap(),
                subtree(final(actions).namespace(),target@),r),
            r is Ok ==> forall|p:Path| under(target@,p) ==> !#[trigger] final(actions).namespace().contains(p),
            forall|p:Path| !under(target@,p) ==>
                (#[trigger] final(actions).namespace().contains(p)) == old(actions).namespace().contains(p),
    {
        let r = Named {path}.remove(status,kernel,streams,actions);
        proof {
            let sample = status.sampled();
            let frame = root_frame(sample,kernel.request().3,path@,r,
                actions.calls().skip(old(actions).calls().len() as int),actions.edges());
            actions.observed(old(actions),target@,frame.level);
            named_release(sample,*old(kernel),*kernel,*old(streams),*streams,*old(actions),*actions,
                path@,r,actions.frames(),actions.edges(),target@,actions.states());
        }
        r
    }

    pub(in crate::scratch_lease) struct Removal<T,K,S,A> {
        pub(in crate::scratch_lease) status:T,
        pub(in crate::scratch_lease) kernel:K,
        pub(in crate::scratch_lease) stream:S,
        pub(in crate::scratch_lease) actions:A,
    }

    pub(in crate::scratch_lease) trait RemovalOwner: Sized + crate::cleanup::Cleanup<Error=i32> {
        type Status:PathStatus;
        type Open:Open;
        type Stream:Children;
        type Actions:Journal;

        spec fn requested_path(&self) -> Seq<u8>;
        spec fn target(&self) -> Path;

        // Borrow the physical observations for the already locked name.
        fn removal(&mut self, name:&[u8]) -> (io:Removal<Self::Status,Self::Open,Self::Stream,Self::Actions>)
            requires old(self).locked(), old(self).requested_path()==name@,
                old(self).observation() matches Observation::Path(Ok(Some(id)),Some(_)) && id == old(self).identity(),
            ensures *final(self) == *old(self), io.actions.namespace().contains(old(self).target()),
                subtree(io.actions.namespace(),old(self).target()) == old(self).observation()->Path_1;

        // Commit the result of the checked tree operation to the lease phase.
        fn completed_removal(&mut self, io:Removal<Self::Status,Self::Open,Self::Stream,Self::Actions>,
            effect:Ghost<(Seq<u8>,Reply,crate::cleanup::Tree,Option<crate::cleanup::Tree>)>)
            requires old(self).locked(), old(self).requested_path()==effect@.0,
                old(self).observation() == Observation::Path(Ok(Some(old(self).identity())),Some(effect@.2)),
                effect@.3 == subtree(io.actions.namespace(),old(self).target()),
                crate::cleanup::pruned(effect@.2,effect@.3,effect@.1),
            ensures final(self).identity()==old(self).identity(), final(self).description()==old(self).description(), final(self).locked(),
                final(self).requested_path() == effect@.0,
                final(self).observation() == Observation::Remove(old(self).identity(),effect@.1,effect@.2,effect@.3);
    }

    pub(in crate::scratch_lease) fn remove<F:RemovalOwner>(owner:&mut F,path:&[u8]) -> (r:Reply)
        requires old(owner).locked(), old(owner).requested_path()==path@,
            old(owner).observation() matches Observation::Path(Ok(Some(id)),Some(_)) && id == old(owner).identity(),
        ensures final(owner).identity()==old(owner).identity(), final(owner).description()==old(owner).description(), final(owner).locked(),
            final(owner).requested_path()==path@,
            final(owner).observation() matches Observation::Remove(target,reply,before,after) &&
                target==old(owner).identity() && reply==r && before==old(owner).observation()->Path_1->Some_0 &&
                crate::cleanup::pruned(before,after,r),
    {
        let mut scope = owner.removal(path);
        let ghost target = owner.target();
        let ghost before = subtree(scope.actions.namespace(),target).unwrap();
        let r = remove_named(&mut scope.status,&mut scope.kernel,&mut scope.stream,&mut scope.actions,path,Ghost(target));
        let ghost after = subtree(scope.actions.namespace(),target);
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
                prefix.len()<full.len() && full[prefix.len() as int]==Effect{path,fd:c.base,name:c.name,flags:c.op,reply:c.reply}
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
        assert(expanded(frames,0,1,child_path) =~= seq![Effect{path:child_path.push(file),fd:8,name:file,flags:Operation::Unlink(0),reply:Ok(())}]);
        assert(trace =~= seq![Effect{path:child_path.push(file),fd:8,name:file,flags:Operation::Unlink(0),reply:Ok(())}]);
        let old=Set::empty().insert(target).insert(child_path).insert(child_path.push(file));
        let after=old.remove(child_path.push(file));
        assert(target.len()==1 && child_path.len()==2 && child_path.push(file).len()==3);
        assert(samples(trace,seq![old,after]));
        assert(after.contains(target) && after.contains(child_path) && !after.contains(child_path.push(file)));
    }
}
