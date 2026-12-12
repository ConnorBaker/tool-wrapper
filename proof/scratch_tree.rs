//! Compose the synchronous child calls of the native traversal. Each receipt
//! records one invocation. Child indices decrease in completion order.
use super::*;
use crate::native_unlink::{self, Target};

verus! {
    pub(crate) type Path=Seq<Seq<u8>>;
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
    proof fn from_walk<S:Finite,A:Actions>(from:DirectoryFrame<S>,to:DirectoryFrame<S>,prior:A,next:A,parent:Option<i32>,name:Seq<u8>,r:Reply)
        requires walked(from,to,prior,next,parent,name,r),
        ensures shape(Level{parent,name,slot:opened(to.request().unwrap().2),calls:next.calls().skip(prior.calls().len() as int),reply:r}),
    {
        let j=prior.calls().len() as int;
        let calls=next.calls().skip(j);
        assert(to.request() is Some);
        let request=to.request().unwrap().2;
        match request {
            Ok(fd) => {
                match to.admission() {
                    Some(Ok(())) => {
                        from_stream(to.reads(),next.calls(),from.reads().len() as int,j,fd,parent,name,r);
                    },
                    Some(Err(e)) => {
                        assert(next.calls()==prior.calls() && r==Err(e));
                        assert(calls =~= Seq::empty());
                    },
                    None => assert(false),
                }
            },
            Err(e) => {
                if (e==ENOTDIR || e==ELOOP) && parent is Some {
                    let call=Call{base:parent.unwrap(),name,op:Operation::Unlink(0),reply:r};
                    assert(next.calls()==prior.calls().push(call));
                    assert(calls =~= seq![call]);
                } else {
                    assert(next.calls()==prior.calls() && r==Err(e));
                    assert(calls =~= Seq::empty());
                }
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

    pub(crate) trait Branch: Sized + Journal
        + crate::native_dirstream::DirectoryOpen
        + crate::native_fdopendir::Directory<Stream=Self::Cursor>
        + crate::native_dirstream::release::Streams
    {
        type Cursor: Finite;

        // Within a normally returning traversal, close of an owned DIR
        // reports success or EINTR. Other reports take the Rust panic path.
        proof fn returning_close(&self,after:&Self,target:Target,handle:usize,fd:i32,raw:i64)
            requires self.returning_context(),
                after.events()==self.events()+native_dirstream::release::release_order(target,handle,fd,raw),
            ensures raw==0 || raw==-(native_dirstream::EINTR as i64);

        // A buffered record can outlive the named entry it observed.
        proof fn enumerated(&self, before:Self::Cursor, after:Self::Cursor,
            row:crate::native_readdir::Record, directory:&NativeDirectory<Self::Cursor>,
            target:Target, start:nat, initial:native_unlink::Entries)
            requires native_directory::sample(before,after,Some(row)),
                directory.cursor()==after, directory.live(self.slots(),self.allocations(),target),
                self.frame().stable, start<=self.frame().unlinks.len(),
                physical(initial,self.frame().unlinks.skip(start as int),self.frame().entries),
                prepare::component(row.name@),
            ensures initial.contains_key((directory.object(),row.name@));
    }

    pub(in crate::scratch_lease) open spec fn storage_frame<B:Journal>(before:&B,after:&B)->bool {
        after.frame()==before.frame() && after.returning_context()==before.returning_context()
    }

    pub(super) open spec fn same_resources<B:Journal>(before:&B,after:&B)->bool {
        before.slots()==after.slots() && before.allocations()==after.allocations() && before.frame().listing==after.frame().listing
    }

    spec fn at_cut(original:native_unlink::Entries, log:Seq<native_unlink::UnlinkObservation>, i:int)->native_unlink::Entries {
        if i==0 {original} else {log[i-1].after}
    }

    pub(crate) closed spec fn physical(original:native_unlink::Entries, log:Seq<native_unlink::UnlinkObservation>, end:native_unlink::Entries)->bool {
        &&& end==at_cut(original,log,log.len() as int)
        &&& end.submap_of(original)
        &&& forall|i:int| 0<=i<log.len() ==> (#[trigger] log[i]).authoritative() && log[i].before==at_cut(original,log,i)
    }

    proof fn append_physical(original:native_unlink::Entries, log:Seq<native_unlink::UnlinkObservation>, step:native_unlink::UnlinkObservation)
        requires physical(original,log,step.before),step.authoritative(),
        ensures physical(original,log.push(step),step.after),
    {
        let after=log.push(step);
        assert(step.after.submap_of(step.before));
        vstd::map_lib::lemma_submap_of_trans(step.after,step.before,original);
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
        pub(super) proof fn returning(&self)
            requires self.accounted(),
            ensures self.kernel.returning_context(),
        {}

        pub(super) proof fn scanned(&self,directory:&NativeDirectory<B::Cursor>, before:B::Cursor,
            row:crate::native_readdir::Record)
            requires self.accounted(),
                native_directory::sample(before,directory.cursor(),Some(row)),
                directory.live(self.kernel.slots(),self.kernel.allocations(),self.target),prepare::component(row.name@),
            ensures self.origin@.contains_key((directory.object(),row.name@)),
        {
            self.kernel.enumerated(before,directory.cursor(),row,directory,self.target,self.scope_start@,self.origin@);
        }

        pub(super) proof fn binding_view(&self)
            ensures self.bindings()==crate::native_unlink::bindings(&self.kernel),
                self.accounted() ==> root(&self.kernel)==Some(self.span().3.root),
        {}

        pub(super) proof fn storage_view(&self)
            ensures self.resources()==(self.kernel.slots(),self.kernel.allocations(),self.kernel.frame().listing),
                self.span().1==self.target,
        {}

        pub(super) proof fn same_storage(before:&Self,after:&Self)
            requires storage_frame(&before.kernel,&after.kernel),
                native_commit::retains(&before.kernel,&after.kernel), before.pending==after.pending,
                before.finished==after.finished,before.target==after.target,before.origin==after.origin,
                before.scope_start==after.scope_start,
            ensures before.accounted()==after.accounted(), uninterrupted(before,after),
                before.calls()==after.calls(),
        {}

        spec fn raw_accounted(&self)->bool {
            &&& self.scope_start@<=self.pending@.start<=self.kernel.frame().unlinks.len()
            &&& unlink_reports(&self.kernel).skip(self.pending@.start as int)==pending_native(self.finished@,self.pending@,self.target)
        }

        spec fn scoped_log(&self)->Seq<native_unlink::UnlinkObservation> {
            self.kernel.frame().unlinks.skip(self.scope_start@ as int)
        }

        fn recorded(&mut self, before:Ghost<Self>, call:Ghost<Call>)
            requires before@.accounted(), call@.op!=Operation::Recurse,
                old(self).pending==before@.pending, old(self).finished==before@.finished,
                old(self).target==before@.target, old(self).origin==before@.origin,
                old(self).scope_start==before@.scope_start,
                native_unlink::observed(&before@.kernel,&old(self).kernel,
                       native_call(before@.target,call@).0,call@.reply),
                before@.permits(if call@.base==AT_FDCWD {None} else {Some(call@.base)},call@.name),
                call@.op==Operation::UnlinkPath ==> call@.base==AT_FDCWD,
            ensures final(self).accounted(), final(self).completions()==before@.completions(),
                final(self).calls()==before@.calls().push(call@), final(self).span()==before@.span(),
                final(self).raw_ops()==old(self).raw_ops(), final(self).bindings()==before@.bindings(),
                same_resources(&before@.kernel,&final(self).kernel),
                native_commit::unchanged_history(&before@.kernel,&final(self).kernel),
        {
            proof {
                let preceding=self.pending@;
                let frames=self.finished@;
                let next=PendingFrame {start:preceding.start,calls:preceding.calls.push(call@),children:preceding.children};
                record_direct(frames,preceding.calls,preceding.children,call@);
                native_direct(frames,preceding,next,call@,self.target);
                let raw=self.kernel.frame().unlinks.last();
                append_physical(self.origin@,before@.scoped_log(),raw);
                assert(self.scoped_log() =~= before@.scoped_log().push(raw));
                let report=native_call(self.target,call@);
                self.kernel.local_lookup(&before@.kernel,report.0,call@.reply);
                assert(coordinate_sample(self.kernel.frame().scope,raw));
                let updated=self.scoped_log();
                assert forall|i:int| 0<=i<updated.len() implies coordinate_sample(self.kernel.frame().scope,#[trigger] updated[i]) by {
                    if i<before@.scoped_log().len() {assert(updated[i]==before@.scoped_log()[i]);}
                    else {assert(updated[i]==raw);}
                }
                assert((raw.request,native_unlink::result(raw.raw))==report);
                assert(unlink_reports(&self.kernel) =~= unlink_reports(&before@.kernel).push(report));
                assert(unlink_reports(&self.kernel).skip(preceding.start as int) =~=
                    unlink_reports(&before@.kernel).skip(preceding.start as int).push(native_call(self.target,call@)));
                self.pending=Ghost(next);
            }
        }
    }

    impl<B:Branch> Observations for Recursive<B> {
        closed spec fn inode(description:int)->crate::file_identity::FileIdentity { B::inode(description) }
        closed spec fn history(&self)->Seq<(native_commit::Call,native_commit::Reply)> { self.kernel.history() }
        closed spec fn slots_at(&self,cut:int)->native_directory::Slots { self.kernel.slots_at(cut) }
        closed spec fn interruptions_left(&self,call:native_commit::Call)->nat { self.kernel.interruptions_left(call) }
    }

    impl<B:Branch> Actions for Recursive<B> {
        closed spec fn resources(&self)->(native_directory::Slots,native_directory::Allocations,crate::native_listing::ListingContext) {
            (self.kernel.slots(),self.kernel.allocations(),self.kernel.frame().listing)
        }
        closed spec fn calls(&self)->Seq<Call> {self.pending@.calls}
        closed spec fn completions(&self)->Seq<Frame> {self.finished@}
        closed spec fn raw_ops(&self)->Seq<native_unlink::UnlinkObservation> {self.kernel.frame().unlinks}
        closed spec fn bindings(&self)->crate::native_dirstream::Bindings {crate::native_unlink::bindings(&self.kernel)}
        closed spec fn permits(&self,parent:Option<i32>,path:Seq<u8>)->bool {
            available(self.kernel.frame().scope,crate::native_unlink::bindings(&self.kernel),parent,path)
        }
        closed spec fn span(&self)->(nat,Target,native_unlink::Entries,CoordinateScope,nat) {
            (self.pending@.start,self.target,self.origin@,self.kernel.frame().scope,self.scope_start@)
        }
        closed spec fn accounted(&self)->bool {
            &&& self.raw_accounted()
            &&& self.kernel.frame().stable
            &&& self.kernel.returning_context()
            &&& layout(self.kernel.frame().scope,self.origin@)
            &&& root(&self.kernel)==Some(self.kernel.frame().scope.root)
            &&& forall|i:int| 0<=i<self.scoped_log().len() ==>
                coordinate_sample(self.kernel.frame().scope,#[trigger] self.scoped_log()[i])
            &&& physical(self.origin@,self.scoped_log(),self.kernel.frame().entries)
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
        pub(super) proof fn permitted_root(&self,path:Seq<u8>)
            requires self.permits(None,path),
            ensures path==self.kernel.frame().scope.root.0,
        {}

        pub(super) proof fn keep_level(before:&Self,after:&Self,parent:Option<i32>,name:Seq<u8>,depth:nat)
            requires before.at_level(parent,name,depth),before.span()==after.span(),
                native_dirstream::addressed(before.bindings(),parent,name,Some(before.span().3.root))==
                    native_dirstream::addressed(after.bindings(),parent,name,Some(after.span().3.root)),
            ensures after.at_level(parent,name,depth),
        {}

        pub(super) fn recurse(&mut self,base:i32,name:&[u8],depth:Ghost<nat>)->(r:Reply)
            requires old(self).accounted(), prepare::component(name@), depth@>0, base>=0,
                old(self).permits(Some(base),name@), old(self).at_level(Some(base),name@,(depth@-1) as nat),
            ensures final(self).accounted(), uninterrupted(old(self),final(self)),
                final(self).bindings()==old(self).bindings(),
                final(self).resources()==old(self).resources(),
                same_resources(&old(self).kernel,&final(self).kernel),
                final(self).calls()==old(self).calls().push(Call{base,name:name@,op:Operation::Recurse,reply:r}),
            decreases depth@, 0nat,
        {
            let ghost parent = self.pending@;
            let mut stream = Directory::<B>::new(Ghost((depth@-1) as nat));
            proof {
                self.pending=Ghost(PendingFrame {start:self.kernel.frame().unlinks.len(),calls:Seq::empty(),children:Map::empty()});
                assert(unlink_reports(&self.kernel).skip(self.pending@.start as int) =~= Seq::empty());
                assert(pending_native(self.finished@,self.pending@,self.target) =~= Seq::empty());
                assert(self.accounted());
            }
            let ghost prior = (*self,stream);
            let r = walk(&mut stream,self,Some(base),name,Ghost((depth@-1) as nat));
            let ghost after_walk = *self;
            proof {
                let level = Level {parent:Some(base),name:name@,slot:opened(stream.request().unwrap().2),calls:self.calls(),reply:r};
                let child = Frame {level,nested:self.pending@.children};
                let observed=self.pending@;
                let nested=self.finished@;
                let older=old(self).finished@;
                assert(prior.0.pending@.calls =~= Seq::empty());
                assert(self.calls().skip(prior.0.calls().len() as int) =~= self.calls());
                from_walk(prior.1,stream,prior.0,*self,Some(base),name@,r);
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
                let old_reports = unlink_reports(&old(self).kernel);
                let reports = unlink_reports(&self.kernel);
                assert(reports.take(old_reports.len() as int) =~= old_reports);
                assert(reports.skip(parent.start as int) =~=
                    old_reports.skip(parent.start as int)+reports.skip(observed.start as int));
                self.pending=Ghost(resumed);
                assert(old(self).kernel == prior.0.kernel);
                assert(after_walk.kernel == self.kernel);
                assert(native_commit::retains(old(self),&prior.0));
                assert(native_commit::retains(&prior.0,&after_walk));
                assert(native_commit::retains(&after_walk,self));
                native_commit::retain(old(self),&prior.0,&after_walk);
                native_commit::retain(old(self),&after_walk,self);
            }
            r
        }
    }
    pub(in crate::scratch_lease) struct Effect { pub(in crate::scratch_lease) path:Path, pub(in crate::scratch_lease) call:Call }
    pub(in crate::scratch_lease) type NativeReply = (native_unlink::Call,Reply);

    pub(in crate::scratch_lease) closed spec fn unlink_reports<K:native_unlink::Kernel + ?Sized>(kernel:&K)->Seq<NativeReply> {
        kernel.frame().unlinks.map_values(|e:native_unlink::UnlinkObservation| (e.request,native_unlink::result(e.raw)))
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
    pub(in crate::scratch_lease) proof fn prefix(target:Path,path:Path)
        ensures under(target,path) == (path.len()>=target.len() && path.take(target.len() as int)==target),
    {}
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
                let path=if self_target(frame.level,call) {target} else {target.push(call.name)};
                let effect=Effect{path,call};
                assert(trace =~= prefix.push(effect));
                assert(confined(prefix,target));
                assert(under(target,path)) by { assert(path.take(target.len() as int) =~= target); }
                assert forall|k:int| 0<=k<trace.len() implies under(target,#[trigger] trace[k].path) && trace[k].call.op!=Operation::Recurse by {
                    if k<prefix.len() {
                        assert(trace[k]==prefix[k]);
                        assert(under(target,prefix[k].path));
                    } else {
                        assert(trace[k]==effect);
                    }
                }
            }
        }
    }

    // A capture from the public named operation also covers a failed first
    // lstat or a root symlink, neither of which enters the directory walker.
    proof fn from_root<S:Finite,A:Actions>(sample:(Location,Result<Stat,i32>),from:DirectoryFrame<S>,to:DirectoryFrame<S>,prior:A,next:A,name:Seq<u8>,r:Reply)
        requires root_result(sample,from,to,prior,next,name,r),
        ensures shape(Level{parent:None,name,slot:match sample.1 {
                    Ok(s) if s.mode & 0o170000 != 0o120000 => opened(to.request().unwrap().2),_=>None
                },calls:next.calls().skip(prior.calls().len() as int),reply:r}),
    {
        match sample.1 {
            Ok(s) if s.mode & 0o170000 != 0o120000 => from_walk(from,to,prior,next,None,name,r),
            _=>{
                let calls=next.calls().skip(prior.calls().len() as int);
                if sample.1 is Err {assert(calls =~= Seq::empty());}
                else {assert(calls =~= seq![next.calls().last()]);}
            }
        }
    }

    pub(crate) type Namespace=Set<Path>;
    pub(in crate::scratch_lease) closed spec fn subtree(entries:Namespace,target:Path)->Option<crate::cleanup::Tree> {
        if entries.contains(target) {Some(entries.filter(|p:Path| under(target,p) && p.len()>target.len()))} else {None}
    }
    pub(in crate::scratch_lease) proof fn subtree_members(entries:Namespace,target:Path)
        ensures subtree(entries,target) == if entries.contains(target) {
            Some(entries.filter(|p:Path| under(target,p) && p.len()>target.len()))
        } else {None},
    {}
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

    pub(crate) closed spec fn reachable_children(entries:Namespace,target:Path)->bool {
        forall|p:Path| (#[trigger] entries.contains(p)) && under(target,p) ==> entries.contains(target)
    }
    proof fn released_tree(trace:Seq<Effect>,target:Path,states:Seq<Namespace>,reply:Reply)
        requires states.len()>0,states[0].contains(target),reachable_children(states.last(),target),
            confined(trace,target),samples(trace,states),
            reply is Ok ==> trace.len()>0 && trace.last().path==target &&
                (trace.last().call.reply is Ok || trace.last().call.reply==Err(ENOENT)),
        ensures ({
            let after=states.last();
            let before=states[0];
            &&& crate::cleanup::pruned(subtree(before,target).unwrap(),subtree(after,target),reply)
            &&& reply is Ok ==> forall|p:Path| under(target,p) ==> !#[trigger] after.contains(p)
            &&& forall|p:Path| !under(target,p) ==> (#[trigger] after.contains(p))==before.contains(p)
        }),
    {
        prefix_state(trace,states,target,trace.len());
        let at=trace.len() as int;
        assert(states[at]==states.last());
        if reply is Ok {
            let i=at-1;
            assert(trace[i]==trace.last());
            assert(primitive(states[i],states[at],trace[i]));
        }
    }

    spec fn root_frame(sample:(Location,Result<Stat,i32>),probe:Result<i32,i32>,name:Seq<u8>,r:Reply,calls:Seq<Call>,edges:Map<int,nat>)->Frame {
        let slot=match sample.1 {Ok(s) if s.mode & 0o170000 != 0o120000=>opened(probe),_=>None};
        Frame{level:Level{parent:None,name,slot,calls,reply:r},nested:edges}
    }
    pub(crate) struct CoordinateScope {
        pub(crate) paths:Namespace,
        pub(crate) names:Map<native_unlink::Name,Path>,
        pub(crate) directories:Set<nat>,
        pub(crate) root:(Seq<u8>,native_unlink::Name),
        pub(crate) target:Path,
        pub(crate) height:nat,
    }

    impl crate::native_dirstream::DirectoryScope for CoordinateScope {
        closed spec fn root(self,path:Seq<u8>)->crate::native_dirstream::RootLookup {
            if self.root.0 == path { Some(self.root) } else { None }
        }
        closed spec fn directories(self)->Set<nat> { self.directories }
    }

    pub(in crate::scratch_lease) closed spec fn in_scope(scope:CoordinateScope,key:native_unlink::Name)->bool {
        scope.names.contains_key(key) && under(scope.target,scope.names[key])
    }

    closed spec fn layout(scope:CoordinateScope,origin:native_unlink::Entries)->bool {
        &&& scope.names.contains_key(scope.root.1) && scope.names[scope.root.1]==scope.target
        &&& scope.target.len()<=scope.height
        &&& forall|key:native_unlink::Name| #[trigger] origin.contains_key(key) && in_scope(scope,key)
            ==> scope.names[key].len()<=scope.height
        &&& forall|key:native_unlink::Name, other:native_unlink::Name|
            #[trigger] scope.names.contains_key(key) && #[trigger] scope.names.contains_key(other) &&
            scope.names[key]==scope.names[other] ==> key==other
        &&& forall|key:native_unlink::Name,name:Seq<u8>| {
            in_scope(scope,key) && origin.contains_key(key) && scope.directories.contains(origin[key]) && prepare::component(name) ==>
            (#[trigger] scope.names.contains_key((origin[key],name))) && scope.names[(origin[key],name)]==scope.names[key].push(name)
        }
    }

    pub(in crate::scratch_lease) closed spec fn available(scope:CoordinateScope,bindings:crate::native_dirstream::Bindings,
            parent:Option<i32>,path:Seq<u8>)->bool {
        crate::native_dirstream::addressed(bindings,parent,path,Some(scope.root)) matches Some(key) && in_scope(scope,key)
    }

    pub(in crate::scratch_lease) open spec fn opens_directory<B:Journal>(io:&B,parent:Option<i32>,path:Seq<u8>)->bool {
        crate::native_dirstream::addressed(crate::native_unlink::bindings(io),parent,path,root(io)) matches Some(k) &&
        io.frame().entries.contains_key(k) && io.frame().scope.directories.contains(io.frame().entries[k])
    }

    pub(super) proof fn opens_within_scope<B:Branch>(before:&B,after:&B,parent:Option<i32>,path:Seq<u8>,reply:Result<i32,i32>)
        requires native_dirstream::binds_open(before,after,parent,path,reply),
            parent is None ==> path==before.frame().scope.root.0,
            root(before)==Some(before.frame().scope.root),
        ensures native_dirstream::open_effect(native_unlink::bindings(before),native_unlink::bindings(after),
            before.frame().entries,parent,path,root(before),reply),
            reply is Ok ==> opens_directory(before,parent,path),
    {
        use native_dirstream::DirectoryScope;
        crate::native_directory::project_open(before.slots(),after.slots(),before.frame().entries,
            parent,path,before.frame().scope.root(path),reply);
    }

    proof fn named_child(scope:CoordinateScope,origin:native_unlink::Entries,bindings:crate::native_dirstream::Bindings,
            stream:crate::native_dirstream::LiveDirectory,name:Seq<u8>)
        requires layout(scope,origin),stream.live(bindings),stream.fd>=0,
            in_scope(scope,stream.entry@),origin.contains_key(stream.entry@),origin[stream.entry@]==stream.object@,
            scope.directories.contains(stream.object@),prepare::component(name),
        ensures available(scope,bindings,Some(stream.fd),name),
    {
        let child=(stream.object@,name);
        assert(scope.names.contains_key(child));
        let path=scope.names[stream.entry@];
        assert(scope.names[child]==path.push(name));
        assert(scope.names[child].take(scope.target.len() as int) =~= scope.target);
    }

    pub(crate) closed spec fn namespace_at(scope:CoordinateScope, entries:native_unlink::Entries)->Namespace {
        reached(scope.paths,entries,scope.names)
    }

    pub(in crate::scratch_lease) open spec fn coordinates(scope:CoordinateScope) -> (Namespace,Map<native_unlink::Name,Path>,Set<nat>,nat) {
        (scope.paths,scope.names,scope.directories,scope.height)
    }

    pub(in crate::scratch_lease) proof fn same_coordinates(a:CoordinateScope,b:CoordinateScope,entries:native_unlink::Entries)
        requires coordinates(a)==coordinates(b),
        ensures namespace_at(a,entries)==namespace_at(b,entries),
            directories_at(a,entries)==directories_at(b,entries),
    {}

    pub(in crate::scratch_lease) open spec fn focused(scope:CoordinateScope,spelling:Seq<u8>,key:native_unlink::Name) -> CoordinateScope {
        CoordinateScope{root:(spelling,key),target:scope.names[key],..scope}
    }

    pub(in crate::scratch_lease) open spec fn root_object<B:Branch>(io:&B)->nat {
        io.frame().entries[io.frame().scope.root.1]
    }

    pub(in crate::scratch_lease) open spec fn bound_directory<B:Branch>(io:&B,path:Seq<u8>,slot:u32)->bool {
        &&& named_admitted(io,path)
        &&& io.frame().scope.root.0==path
        &&& io.frame().entries.contains_key(io.frame().scope.root.1)
        &&& io.frame().scope.directories.contains(root_object(io))
        &&& io.slots().contains_key(slot) && io.slots()[slot].directory==Some(root_object(io))
    }

    pub(in crate::scratch_lease) proof fn unchanged_directory<B:Branch>(before:&B,after:&B,path:Seq<u8>,slot:u32)
        requires bound_directory(before,path,slot),
            before.frame().scope==after.frame().scope,before.frame().entries==after.frame().entries,
            before.frame().stable==after.frame().stable,before.returning_context()==after.returning_context(),
            after.slots().contains_key(slot),after.slots()[slot].directory==before.slots()[slot].directory,
        ensures bound_directory(after,path,slot),
    {}

    pub(in crate::scratch_lease) closed spec fn directories_at(scope:CoordinateScope,entries:native_unlink::Entries)->Set<Path> {
        namespace_at(scope,entries).filter(|p:Path| exists|key:native_unlink::Name| #[trigger] entries.contains_key(key) &&
            scope.names.contains_key(key) && scope.names[key]==p && scope.directories.contains(entries[key]))
    }

    pub(in crate::scratch_lease) proof fn stable_types<B:Branch>(io:&B,after:native_unlink::Entries)
        requires named_admitted(io,io.frame().scope.root.0), after.submap_of(io.frame().entries),
        ensures forall|p:Path| #[trigger] namespace_at(io.frame().scope,after).contains(p) ==>
            directories_at(io.frame().scope,io.frame().entries).contains(p)==directories_at(io.frame().scope,after).contains(p),
    {
        let scope=io.frame().scope;
        let before=io.frame().entries;
        assert forall|p:Path| #[trigger] namespace_at(scope,after).contains(p) implies
            directories_at(scope,before).contains(p)==directories_at(scope,after).contains(p) by {
            let key=choose|k:native_unlink::Name| #[trigger] after.contains_key(k) &&
                scope.names.contains_key(k) && scope.names[k]==p;
            assert(after.contains_key(key));
            assert(after.dom().contains(key));
            assert(before.contains_key(key) && before[key]==after[key]);
            if directories_at(scope,before).contains(p) {
                let other=choose|k:native_unlink::Name| #[trigger] before.contains_key(k) &&
                    scope.names.contains_key(k) && scope.names[k]==p && scope.directories.contains(before[k]);
                assert(other==key);
            }
            if directories_at(scope,after).contains(p) {
                let other=choose|k:native_unlink::Name| #[trigger] after.contains_key(k) &&
                    scope.names.contains_key(k) && scope.names[k]==p && scope.directories.contains(after[k]);
                assert(other==key);
            }
        }
    }

    pub(in crate::scratch_lease) proof fn focus_child<B:Branch>(before:&B,after:&B,path:Seq<u8>,slot:u32,name:Seq<u8>)
        requires
            bound_directory(before,before.frame().scope.root.0,slot),
            prepare::component(name),
            namespace_at(before.frame().scope,before.frame().entries).contains(before.frame().scope.target.push(name)),
            after.frame().scope==focused(before.frame().scope,path,(root_object(before),name)),
            after.frame().entries==before.frame().entries,after.frame().stable==before.frame().stable,
            after.returning_context()==before.returning_context(),
        ensures named_admitted(after,path),named_tree(after) is Some, after.frame().scope.target==before.frame().scope.target.push(name),
    {
        let base=before.frame().scope;
        let entries=before.frame().entries;
        let child=(root_object(before),name);
        let scope=after.frame().scope;
        let p=base.target.push(name);
        assert(in_scope(base,base.root.1)) by { assert(base.target.take(base.target.len() as int) =~= base.target); }
        assert(layout(base,entries));
        assert(base.directories.contains(entries[base.root.1]) && entries.contains_key(base.root.1));
        assert(base.names.contains_key((entries[base.root.1],name)));
        assert(base.names.contains_key(child) && base.names[child]==p);
        let witness=choose|k:native_unlink::Name| #[trigger] entries.contains_key(k) &&
            base.names.contains_key(k) && base.names[k]==p;
        assert(witness==child);
        assert(in_scope(base,child)) by { assert(p.take(base.target.len() as int) =~= base.target); }
        assert forall|k:native_unlink::Name| in_scope(scope,k) implies in_scope(base,k) by {
            let coordinate=scope.names[k];
            assert(p.take(base.target.len() as int) =~= base.target);
            assert(coordinate.take(p.len() as int).take(base.target.len() as int) =~= coordinate.take(base.target.len() as int));
        }
        assert(layout(scope,entries));
    }

    pub(in crate::scratch_lease) proof fn keep_parent<B:Branch>(before:&B,after:&B,path:Seq<u8>,slot:u32,child:Path)
        requires bound_directory(before,path,slot),after.frame().scope==before.frame().scope,
            after.frame().entries.submap_of(before.frame().entries),after.slots()==before.slots(),
            before.returning_context()==after.returning_context(),before.frame().stable==after.frame().stable,
            forall|p:Path| !under(child,p) ==> #[trigger] namespace_at(after.frame().scope,after.frame().entries).contains(p)
                ==namespace_at(before.frame().scope,before.frame().entries).contains(p),
            child.len()>before.frame().scope.target.len(),
        ensures bound_directory(after,path,slot),
    {
        let scope=before.frame().scope;
        let before_entries=before.frame().entries;
        let after_entries=after.frame().entries;
        assert(layout(scope,before_entries));
        assert forall|k:native_unlink::Name| #[trigger] after_entries.contains_key(k) implies
            before_entries.contains_key(k) && before_entries[k]==after_entries[k] by {
            assert(after_entries.contains_key(k));
            assert(after_entries.dom().contains(k));
        }
        assert forall|k:native_unlink::Name| #[trigger] after_entries.contains_key(k) && in_scope(scope,k)
            implies scope.names[k].len()<=scope.height by {
            assert(before_entries.contains_key(k));
        }
        assert forall|k:native_unlink::Name,n:Seq<u8>| in_scope(scope,k) && after_entries.contains_key(k) &&
            scope.directories.contains(after_entries[k]) && prepare::component(n) implies
            (#[trigger] scope.names.contains_key((after_entries[k],n))) && scope.names[(after_entries[k],n)]==scope.names[k].push(n) by {
            assert(before_entries.contains_key(k));
            assert(before_entries[k]==after_entries[k]);
            assert(scope.names.contains_key((before_entries[k],n)));
        }
        assert(layout(scope,after_entries));
        assert(!under(child,scope.target));
        assert(namespace_at(scope,after_entries).contains(scope.target));
        let key=choose|k:native_unlink::Name| #[trigger] after_entries.contains_key(k) &&
            scope.names.contains_key(k) && scope.names[k]==scope.target;
        assert(key==scope.root.1);
    }

    pub(in crate::scratch_lease) closed spec fn matches_selection(scope:CoordinateScope, event:native_unlink::UnlinkObservation, path:Path)->bool {
        &&& event.selection matches Some(key)
        &&& scope.names.contains_key(key) && scope.names[key]==path
        &&& forall|other:native_unlink::Name| #[trigger] scope.names.contains_key(other) && scope.names[other]==path ==> other==key
    }

    spec fn decoded(event:native_unlink::UnlinkObservation)->Call {
        let reply=native_unlink::result(event.raw);
        match event.request {
            native_unlink::Call::UnlinkPath(_,name)=>Call{base:AT_FDCWD,name,op:Operation::UnlinkPath,reply},
            native_unlink::Call::Unlink(_,base,name,flags)=>Call{base,name,op:Operation::Unlink(flags),reply},
            _=>arbitrary(),
        }
    }

    spec fn effects(scope:CoordinateScope,log:Seq<native_unlink::UnlinkObservation>)->Seq<Effect> {
        log.map_values(|event:native_unlink::UnlinkObservation| Effect {
            path:scope.names[event.selection.unwrap()],call:decoded(event),
        })
    }

    proof fn sampled_scope(scope:CoordinateScope, initial:native_unlink::Entries,
            log:Seq<native_unlink::UnlinkObservation>, end:native_unlink::Entries) -> (states:Seq<Namespace>)
        requires physical(initial,log,end),layout(scope,initial),
            forall|i:int| 0<=i<log.len() ==> coordinate_sample(scope,#[trigger] log[i]),
        ensures states.len()>0,states[0]==namespace_at(scope,initial),states.last()==namespace_at(scope,end),
            samples(effects(scope,log),states),confined(effects(scope,log),scope.target),
    {
        let states=Seq::new(log.len()+1,|i:int| namespace_at(scope,at_cut(initial,log,i)));
        let trace=effects(scope,log);
        assert forall|i:int| 0<=i<trace.len() implies {
            &&& primitive(states[i],states[i+1],#[trigger] trace[i])
            &&& under(scope.target,trace[i].path) && trace[i].call.op!=Operation::Recurse
        } by {
            let event=log[i];
            let effect=trace[i];
            assert(event.authoritative() && event.before==at_cut(initial,log,i));
            assert(coordinate_sample(scope,event));
            let key=event.selection.unwrap();
            assert(effect.call.reply==native_unlink::result(event.raw));
            assert(in_scope(scope,key) && effect.path==scope.names[key]);
            namespace_step(event.before,event.after,scope.names,scope.paths,key,effect);
        }
        states
    }

    // The scope supplies coordinates for native directory entries. Its
    // lookup obligation is separate from chronology and state-change laws.
    pub(crate) open spec fn root<K:native_unlink::Kernel<Scope=CoordinateScope> + ?Sized>(io:&K)
        ->crate::native_dirstream::RootLookup { Some(io.frame().scope.root) }

    pub(crate) trait Journal:native_unlink::Kernel<Scope=CoordinateScope> {
        // The primitive Linux lookup resolves the final component from the
        // live containing directory. The fixed root lookup was admitted
        // under the scoped stable-path assumption before this syscall.
        proof fn local_lookup(&self, before:&Self, call:native_unlink::Call, reply:Reply)
            requires native_unlink::observed(before,self,call,reply), before.frame().stable,
                root(before)==Some(before.frame().scope.root),
            ensures self.frame().scope==before.frame().scope, root(self)==root(before),
                before.resolves(call)==native_selection(crate::native_unlink::bindings(before),root(before),call);

        // Reachability is the physical namespace in this stable scope.
        // In particular a successful rmdir cannot leave linked descendants.
        proof fn reachable(&self)
            requires self.frame().stable,
            ensures reachable_children(namespace_at(self.frame().scope,self.frame().entries),self.frame().scope.target);
    }

    pub(crate) closed spec fn native_selection(bindings:crate::native_dirstream::Bindings,
            root:crate::native_dirstream::RootLookup,call:native_unlink::Call)->Option<native_unlink::Name> {
        match call {
            native_unlink::Call::UnlinkPath(_,path)=>crate::native_dirstream::addressed(bindings,None,path,root),
            native_unlink::Call::Unlink(_,base,path,_)=>crate::native_dirstream::addressed(bindings,
                if base==AT_FDCWD {None} else {Some(base)},path,root),
            _=>None,
        }
    }

    spec fn asks_root(call:native_unlink::Call,path:Seq<u8>)->bool {
        match call {
            native_unlink::Call::UnlinkPath(_,p)=>p==path,
            native_unlink::Call::Unlink(_,base,p,_)=>base==AT_FDCWD && p==path,
            _=>false,
        }
    }

    proof fn root_request(frames:Seq<Frame>,last:nat,target:Path,abi:Target,path:Seq<u8>)
        requires last<frames.len(),linked(frames,last as int),
            frames[last as int].level.parent is None,frames[last as int].level.name==path,
            frames[last as int].level.reply is Ok,
        ensures ({
            let report=native_trace(expanded(frames,last,frames[last as int].level.calls.len(),target),abi);
            report.len()>0 && asks_root(report.last().0,path) &&
                (report.last().1 is Ok || report.last().1==Err(ENOENT))
        }),
    {
        let level=frames[last as int].level;
        let call=level.calls.last();
        assert(legal(level,call) && self_target(level,call));
        assert(call.base==AT_FDCWD && call.name==path && call.op!=Operation::Recurse);
        let prefix=expanded(frames,last,(level.calls.len()-1) as nat,target);
        native_append(prefix,seq![Effect{path:target,call}],abi);
        assert(asks_root(native_call(abi,call).0,path));
    }

    spec fn coordinate_sample(scope:CoordinateScope,event:native_unlink::UnlinkObservation)->bool {
        &&& event.request is Unlink || event.request is UnlinkPath
        &&& event.selection matches Some(key) && in_scope(scope,key)
        &&& asks_root(event.request,scope.root.0) ==> event.selection==Some(scope.root.1)
    }

    impl<B:Branch> Recursive<B> {
        pub(super) closed spec fn at_level(&self,parent:Option<i32>,name:Seq<u8>,depth:nat)->bool {
            let scope=self.kernel.frame().scope;
            native_dirstream::addressed(self.bindings(),parent,name,Some(scope.root)) matches Some(key) &&
                scope.names.contains_key(key) && scope.names[key].len()+depth==scope.height
        }

        pub(super) proof fn resolved_level(&self,stream:LiveDirectory,depth:nat)
            requires stream.anchored(self.bindings(),root(&self.kernel)), self.at_level(stream.parent,stream.path@,depth),
            ensures self.kernel.frame().scope.names[stream.entry@].len()+depth==self.kernel.frame().scope.height,
        {}

        pub(super) proof fn returned_level(&self,stream:LiveDirectory,name:Seq<u8>,depth:nat)
            requires self.accounted(),self.owns(stream), stream.live(self.bindings()),
                stream.fd>=0,prepare::component(name),self.origin@.contains_key((stream.object@,name)),
                self.kernel.frame().scope.names[stream.entry@].len()+depth==self.kernel.frame().scope.height,
            ensures depth>0, self.permits(Some(stream.fd),name),
                self.at_level(Some(stream.fd),name,(depth-1) as nat),
        {
            self.from_child(stream,name);
            let scope=self.kernel.frame().scope;
            let key=(stream.object@,name);
            assert(in_scope(scope,key));
            assert(scope.names[key]==scope.names[stream.entry@].push(name));
            assert(scope.names[key].len()<=scope.height);
        }

        pub(super) closed spec fn owns(&self,stream:crate::native_dirstream::LiveDirectory)->bool {
            &&& in_scope(self.kernel.frame().scope,stream.entry@)
            &&& self.origin@.contains_key(stream.entry@) && self.origin@[stream.entry@]==stream.object@
            &&& self.kernel.frame().scope.directories.contains(stream.object@)
        }

        pub(super) proof fn opened_in_scope(&self, prior:&Self,stream:crate::native_dirstream::LiveDirectory)
            requires prior.accounted(), self.accounted(),storage_frame(&prior.kernel,&self.kernel),
                self.origin==prior.origin, prior.permits(stream.parent,stream.path@),
                crate::native_dirstream::addressed(prior.bindings(),stream.parent,stream.path@,root(&prior.kernel))==Some(stream.entry@),
                prior.kernel.frame().entries.contains_key(stream.entry@),
                stream.object@==prior.kernel.frame().entries[stream.entry@],
                prior.kernel.frame().scope.directories.contains(stream.object@),
            ensures self.owns(stream),
        {}

        pub(super) proof fn from_child(&self,stream:crate::native_dirstream::LiveDirectory,name:Seq<u8>)
            requires self.accounted(),self.owns(stream),stream.live(self.bindings()),stream.fd>=0,prepare::component(name),
            ensures self.permits(Some(stream.fd),name),
        {
            named_child(self.kernel.frame().scope,self.origin@,self.bindings(),stream,name);
        }

        pub(super) proof fn retained_scope(before:&Self,after:&Self,stream:crate::native_dirstream::LiveDirectory)
            requires before.owns(stream), before.span()==after.span(),
            ensures after.owns(stream),
        {}

        pub(super) proof fn permit_retained(before:&Self,after:&Self,parent:Option<i32>,path:Seq<u8>)
            requires before.permits(parent,path), before.span()==after.span(),
                crate::native_dirstream::addressed(before.bindings(),parent,path,Some(before.span().3.root))==
                    crate::native_dirstream::addressed(after.bindings(),parent,path,Some(after.span().3.root)),
                before.accounted(),after.accounted(),
            ensures after.permits(parent,path),
        {}
    }

    impl<B:Branch> Recursive<B> {
        pub(in crate::scratch_lease) closed spec fn namespace(&self)->Namespace {namespace_at(self.kernel.frame().scope,self.kernel.frame().entries)}
    }

    fn continue_removal<B:Branch>(
        observed:Result<Stat,i32>,streams:&mut Directory<B>,actions:&mut Recursive<B>,
        path:&[u8],target:Ghost<Path>,
    ) -> (r:Reply)
        requires old(actions).accounted(), old(streams).empty(), !path@.contains(0u8), old(actions).calls().len()==0,
            old(actions).span().4==old(actions).raw_ops().len(),
            old(actions).namespace().contains(target@),old(actions).permits(None,path@),
            old(actions).at_level(None,path@,old(streams).depth()),
            old(actions).kernel.frame().scope.target==target@,
        ensures crate::cleanup::pruned(subtree(old(actions).namespace(),target@).unwrap(),
                subtree(final(actions).namespace(),target@),r),
            final(actions).accounted(), uninterrupted(old(actions),final(actions)),
            extends(old(actions).raw_ops(),final(actions).raw_ops()),
            old(actions).resources()==final(actions).resources(),
            r is Ok ==> forall|p:Path| under(target@,p) ==> !#[trigger] final(actions).namespace().contains(p),
            forall|p:Path| !under(target@,p) ==>
                (#[trigger] final(actions).namespace().contains(p)) == old(actions).namespace().contains(p),
    {
        let r = root_remove(observed,streams,actions,path);
        proof {
            let sample = (Location::Path(path@),observed);
            let frame = root_frame(sample,match streams.request() {Some((_,_,status)) => status, None => Err(ENOENT)},path@,r,
                actions.calls().skip(old(actions).calls().len() as int),actions.pending@.children);
            let frames=actions.finished@;
            assert(frame.level.calls =~= actions.calls());
            let tree=frames.push(frame);
            let count=frame.level.calls.len();
            let trace=expanded(tree,frames.len(),count,target@);
            let pending_view=frames.push(pending_level(actions.pending@));
            assert(tree.take(frames.len() as int) =~= pending_view.take(frames.len() as int));
            native_agree(pending_view,tree,frames.len(),frames.len(),count,Seq::empty(),target@,actions.target);
            from_root(sample,*old(streams),*streams,*old(actions),*actions,path@,r);
            finish_frame(frames,frame);
            all_levels(tree,frames.len(),count,target@);
            let log=actions.scoped_log();
            assert(actions.scope_start@==old(actions).scope_start@);
            assert(actions.pending@.start==actions.scope_start@) by {
                assert(old(actions).pending@.start==old(actions).scope_start@);
            }
            assert(unlink_reports(&actions.kernel).skip(actions.scope_start@ as int) =~= native_trace(trace,actions.target));
            actions.kernel.reachable();
            assert(old(actions).scoped_log() =~= Seq::empty());
            assert(old(actions).origin@==old(actions).kernel.frame().entries);
            assert(actions.origin@==old(actions).origin@);
            let scope=actions.kernel.frame().scope;
            assert(scope==old(actions).kernel.frame().scope);
            let states=sampled_scope(scope,actions.origin@,log,actions.kernel.frame().entries);
            let physical=effects(scope,log);
            if r is Ok {
                assert(scope.root.0==path@) by {
                    assert(old(actions).permits(None,path@));
                }
                root_request(tree,frames.len(),target@,actions.target,path@);
                assert(asks_root(log.last().request,scope.root.0));
                assert(physical.last().path==target@);
                assert(physical.last().call.reply==native_unlink::result(log.last().raw));
            }
            released_tree(physical,target@,states,r);
        }
        r
    }

    pub(crate) closed spec fn named_tree<B:Branch>(io:&B)->Option<crate::cleanup::Tree> {
        let scope=io.frame().scope;
        subtree(namespace_at(scope,io.frame().entries),scope.target)
    }

    pub(crate) closed spec fn named_outside<B:Branch>(io:&B)->crate::cleanup::Tree {
        let scope=io.frame().scope;
        namespace_at(scope,io.frame().entries).filter(|p:Path| !under(scope.target,p))
    }

    pub(crate) closed spec fn named_admitted<B:Branch>(io:&B,path:Seq<u8>)->bool {
        let scope=io.frame().scope;
        &&& io.returning_context() && io.frame().stable
        &&& layout(scope,io.frame().entries) && scope.root.0==path
        &&& named_tree(io) is Some
    }

    pub(crate) closed spec fn traversal_scope<B:Branch>(io:&B) -> bool {
        let scope = io.frame().scope;
        &&& io.returning_context() && io.frame().stable
        &&& layout(scope,io.frame().entries)
        &&& scope.paths.contains(scope.target)
    }

    pub(crate) proof fn admit_named_root<B:Branch>(io:&B,path:Seq<u8>,binding:native_unlink::Name)
        requires traversal_scope(io),
            crate::native_dirstream::DirectoryScope::root(io.frame().scope,path) == Some((path,binding)),
            io.frame().entries.contains_key(binding),
        ensures named_admitted(io,path),
    {
        let scope = io.frame().scope;
        let entries = io.frame().entries;
        assert(exists|key:native_unlink::Name| #[trigger] entries.contains_key(key)
            && scope.names.contains_key(key) && scope.names[key] == scope.target) by {
            assert(binding == scope.root.1);
            assert(entries.contains_key(binding) && scope.names.contains_key(binding)
                && scope.names[binding] == scope.target);
        }
        assert(namespace_at(scope,entries).contains(scope.target));
    }

    pub(crate) proof fn same_named_scope<B:Branch>(before:&B,after:&B,path:Seq<u8>)
        requires before.frame()==after.frame(), before.returning_context()==after.returning_context(),
            named_admitted(before,path),
        ensures named_admitted(after,path), named_tree(before)==named_tree(after), named_tree(after) is Some,
            named_outside(before)==named_outside(after),
    {
        reveal(named_admitted);
        reveal(named_tree);
        reveal(named_outside);
    }

    pub(in crate::scratch_lease) proof fn named_projection<B:Branch>(before:&B,after:&B,r:Reply)
        requires before.frame().scope==after.frame().scope,named_tree(before) is Some,
            named_outside(before)==named_outside(after),
            crate::cleanup::pruned(named_tree(before).unwrap(),named_tree(after),r),
        ensures
            subtree(namespace_at(before.frame().scope,before.frame().entries),before.frame().scope.target) is Some,
            crate::cleanup::pruned(subtree(namespace_at(before.frame().scope,before.frame().entries),before.frame().scope.target).unwrap(),
                subtree(namespace_at(after.frame().scope,after.frame().entries),before.frame().scope.target),r),
            forall|p:Path| !under(before.frame().scope.target,p) ==>
                #[trigger] namespace_at(after.frame().scope,after.frame().entries).contains(p)==namespace_at(before.frame().scope,before.frame().entries).contains(p),
    {
        let scope=before.frame().scope;
        assert forall|p:Path| !under(scope.target,p) implies
            #[trigger] namespace_at(scope,after.frame().entries).contains(p)==namespace_at(scope,before.frame().entries).contains(p) by {
            assert(named_outside(after).contains(p)==namespace_at(scope,after.frame().entries).contains(p));
            assert(named_outside(before).contains(p)==namespace_at(scope,before.frame().entries).contains(p));
        }
    }

    pub(in crate::scratch_lease) proof fn named_unlink<B:Branch>(before:&B,after:&B,target:Target,path:Seq<u8>,reply:Reply)
        requires named_admitted(before,path),native_unlink::observed(before,after,native_unlink::unlink_call(target.abi(),path),reply),
        ensures named_outside(before)==named_outside(after),
            crate::cleanup::pruned(named_tree(before).unwrap(),named_tree(after),reply),
            after.frame().entries.submap_of(before.frame().entries),
    {
        let scope=before.frame().scope;
        let call=native_unlink::unlink_call(target.abi(),path);
        after.local_lookup(before,call,reply);
        let event=after.frame().unlinks.last();
        assert(event.selection==Some(scope.root.1));
        assert(event.authoritative());
        let effect=Effect{path:scope.target,call:decoded(event)};
        assert(effect.call.reply==reply);
        namespace_step(event.before,event.after,scope.names,scope.paths,scope.root.1,effect);
        assert(scope.target.take(scope.target.len() as int) =~= scope.target);
        let prior=namespace_at(scope,event.before);
        let now=namespace_at(scope,event.after);
        assert(named_outside(before) =~= named_outside(after)) by {
            assert forall|p:Path| #[trigger] named_outside(after).contains(p)==named_outside(before).contains(p) by {
                if !under(scope.target,p) {
                    assert(p!=scope.target);
                    assert(prior.contains(p)==now.contains(p));
                }
            }
        }
        assert(prior.contains(scope.target));
        subtree_members(prior,scope.target);
        subtree_members(now,scope.target);
        if reply is Ok {
            assert(!now.contains(scope.target));
        }
    }

    pub(crate) fn run_named<B:Branch>(kernel:B,libc:Target,path:&[u8],observed:Result<Stat,i32>)->(r:(B,Reply))
        requires !path@.contains(0u8), named_admitted(&kernel,path@),
        ensures native_commit::retains(&kernel,&r.0),
            r.0.slots()==kernel.slots(), r.0.allocations()==kernel.allocations(),
            r.0.frame().scope==kernel.frame().scope, r.0.frame().listing==kernel.frame().listing,
            r.0.frame().stable==kernel.frame().stable,
            r.0.returning_context()==kernel.returning_context(),
            r.0.frame().entries.submap_of(kernel.frame().entries),
            r.0.frame().unlinks.len()>=kernel.frame().unlinks.len(),
            r.0.frame().unlinks.take(kernel.frame().unlinks.len() as int)==kernel.frame().unlinks,
            named_outside(&r.0)==named_outside(&kernel),
            crate::cleanup::pruned(named_tree(&kernel).unwrap(),named_tree(&r.0),r.1),
    {
        let ghost scope=kernel.frame().scope;
        let ghost saved=kernel;
        let ghost cut=kernel.frame().unlinks.len();
        let ghost origin=kernel.frame().entries;
        let depth=Ghost((scope.height-scope.target.len()) as nat);
        let mut dir=Directory::<B>::new(depth);
        let mut io=Recursive {
            kernel,target:libc,scope_start:Ghost(cut),origin:Ghost(origin),
            pending:Ghost(PendingFrame{start:cut,calls:Seq::empty(),children:Map::empty()}),
            finished:Ghost(Seq::empty()),
        };
        proof {
            assert(io.scoped_log() =~= Seq::empty());
            assert(unlink_reports(&io.kernel).skip(cut as int) =~= Seq::empty());
            assert(pending_native(io.finished@,io.pending@,libc) =~= Seq::empty());
            assert(io.accounted());
            assert(dir.empty());
            assert(scope.target.take(scope.target.len() as int) =~= scope.target);
            assert(in_scope(scope,scope.root.1));
            assert(io.permits(None,path@));
        }
        let ghost before=io;
        let reply=continue_removal(observed,&mut dir,&mut io,path,Ghost(scope.target));
        proof {
            io.storage_view();
            assert(before.kernel==saved);
            assert(native_commit::retains(&before,&io));
            assert(saved.history().is_prefix_of(io.kernel.history()));
            assert forall|i:int| 0<=i<=saved.history().len() implies
                #[trigger] io.kernel.slots_at(i)==saved.slots_at(i) by {
                assert(io.slots_at(i)==before.slots_at(i));
            }
            assert(io.kernel.frame().unlinks.take(cut as int) =~= saved.frame().unlinks);
            assert(io.kernel.frame().scope==scope);
            assert(io.accounted());
            assert(named_outside(&io.kernel) =~= named_outside(&saved)) by {
                assert forall|p:Path| #[trigger] named_outside(&io.kernel).contains(p) ==
                    named_outside(&saved).contains(p) by {
                    if !under(scope.target,p) {
                        assert(io.namespace().contains(p)==namespace_at(scope,saved.frame().entries).contains(p));
                    }
                }
            }
        }
        (io.kernel,reply)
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
