//! The public direct producer carries one parent through preflight, launch and edit.

use super::{Signals, coordinate};
use crate::direct::{self, DirectEditCause, DirectEditOutcome, Event, Output, observe};
use crate::file_identity::{Entry, Version};
use crate::generated_file::{
    Error as DirectEditError, Tracked as GeneratedFile, inner, public_result,
};
use crate::inheritance::{HookTarget as _, captured_bindings};
use crate::installed_open::{self as installed, description, slot};
use crate::native_artifact::Kernel as _;
use crate::native_artifact::{Artifact, Error as FileError};
use crate::native_commit::Reply;
use crate::native_commit::{
    self, Abi, File, borrowed, carrying_close, current_slots, retain, retains, unchanged_slots,
};
use crate::native_delivery::{self as delivery, ProcessId};
use crate::native_direct_output::{self as files, PathIo, direct_lookup};
use crate::native_directory::has_slot;
use crate::native_fcntl::Target;
use crate::native_metadata::describes;
use crate::native_pipes::Command as NativeCommand;
use crate::native_pipes::native_parent::{self, ParentRelease, StderrActor};
use crate::native_publication_io::{
    self, Editor, admitted, checked_edit, edit_observed,
    installed_files::{close_installed, retire_installed, unlink_installed},
    key, os, os_result,
};
use crate::native_wait::Error as WaitError;
use crate::signals::SignalIo as _;
use crate::{
    artifact_admission as admission,
    artifact_storage::Positioned as _,
    native_artifact,
    rewrite::{self, RetireEditor as _},
};
use crate::{command_drop, launch, native_child, signals};
use std::{fs::File as Owner, os::fd::AsRawFd};
use vstd::prelude::*;

verus! {

type Seen = Result<Option<Entry>,i32>;
type Public = Result<DirectEditOutcome<Report>,DirectEditError<Vec<u8>,FileError>>;
type Report = launch::Report<WaitError>;

type Observation<C> = Event<Vec<u8>,Owner,C,FileError>;

type EditResult = Result<Result<(),FileError>,FileError>;

// Only Linux's stable-file view crosses from descriptor to byte operations.
// Positioned calls record physical effects. Neither borrowing the
// file nor returning it consumes or replaces a descriptor.
pub(crate) trait EditIo:PathIo {
    type Kernel:native_artifact::Kernel;
    type Allocator:crate::elf_exact_read::Allocator;
    spec fn image(&self,fd:i32) -> Seq<u8>;
    fn borrow(&self,file:&File,size:u64,verified:Ghost<(Abi,Self)>) -> (b:Buffer<Self>)
        requires admitted(&verified@.1,self,verified@.0,*file,size,Ok(size)),
        ensures stable_view(self,*file,size,self.image(file.descriptor),&b);
    // Rejoin after a returning byte callback, whose other descriptor effects
    // remain external. The active open description must still be borrowed.
    fn resume(&mut self,file:&File,output:&Buffer<Self>)
        requires binding(old(self),*file,output.descriptor()),
        ensures retains(old(self),final(self)), native_publication_io::retains(old(self),final(self),file.descriptor),
            final(self).image(file.descriptor) == output.image();

    spec fn retired<F>(&self,capture:F,after:&Self,borrowed:Option<File>) -> bool;

    fn after_edit(&mut self,file:&File,reply:&Result<(),FileError>)
        ensures retains(old(self),final(self)),
            native_publication_io::retains(old(self),final(self),file.descriptor);

    // Rust destroys this capture. Its returning effects extend the history and
    // let the wrapper keep borrowing its own file description.
    fn drop_capture<F>(&mut self,capture:F,borrowed:Option<&File>)
        ensures retains(old(self),final(self)),
            old(self).retired(capture,final(self),match borrowed { Some(file) => Some(*file), None => None }),
            borrowed matches Some(file) ==> native_publication_io::retains(old(self),final(self),file.descriptor);
}

type Buffer<K> = native_artifact::Backing<<K as EditIo>::Kernel,<K as EditIo>::Allocator>;

pub(crate) closed spec fn binding<K:PathIo>(io:&K,file:File,descriptor:Option<(u32,int,int,bool)>) -> bool {
    let slots = current_slots(io);
    has_slot(slots,file.descriptor) ==> (descriptor matches Some((fd,description,_,close))
        && fd == file.descriptor && description == slots[fd].descriptor.description
        && close == slots[fd].descriptor.close_on_exec)
}

pub(crate) closed spec fn stable_view<I:PathIo,K:native_artifact::Kernel,A:crate::elf_exact_read::Allocator>(
    io:&I,file:File,size:u64,image:Seq<u8>,b:&native_artifact::Backing<K,A>,
) -> bool {
    &&& b.ready() && b.image().len() == size && b.image() == image
    &&& b.descriptor() matches Some((slot,_,_,_)) && slot == file.descriptor as u32
    &&& binding(io,file,b.descriptor())
    &&& io.history().last().1 matches Reply::Flags(bits) ==> b.kernel.flags()==bits
}

spec fn view<K:EditIo>(io:&K,file:File,size:u64,b:&Buffer<K>) -> bool {
    &&& stable_view(io,file,size,io.image(file.descriptor),b)
    &&& io.history().len()>=2
    &&& io.history()[io.history().len()-2].1 matches Reply::Metadata(s)
        && s.size==size && crate::native_metadata::regular(&s)
        && (has_slot(current_slots(io),file.descriptor) ==>
            (s.dev,s.ino)==crate::file_identity::inode(b.descriptor()->Some_0.1))
    &&& io.history().last().1 == Reply::Flags(b.kernel.flags())
    &&& b.kernel.flags() & native_artifact::APPEND == 0
}

fn lend<K:EditIo>(io:&K,file:&File,size:u64,checked:Ghost<(Abi,K)>) -> (b:Buffer<K>)
    requires admitted(&checked@.1,io,checked@.0,*file,size,Ok(size)),
    ensures view(io,*file,size,&b),
{
    proof { native_publication_io::regular_input(checked@.0,&checked@.1,io,*file,size); }
    io.borrow(file,size,checked)
}

type Input<'a,K> = native_artifact::Artifact<'a,<K as EditIo>::Kernel,<K as EditIo>::Allocator>;
type Claim<K> = spec_fn(Buffer<K>,Option<Buffer<K>>,Result<(),FileError>)->bool;

spec fn backing<K:EditIo>(arg:Input<'_,K>)->Option<Buffer<K>> {
    match arg { Artifact::File(open) => Some(open.file), Artifact::Bytes(_) => None }
}

spec fn delivered<K:EditIo>(actor:&K,q:Claim<K>,file:File,size:u64,r:Result<(),FileError>) -> bool {
    exists|b:Buffer<K>,last:Option<Buffer<K>>|
        #[trigger] view(actor,file,size,&b) &&
        #[trigger] q(b,last,r)
}

// Any observable consequence of the user's FnOnce postcondition can be
// transported through the existing editor receipt.
#[verifier::prophetic]
spec fn accepts<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>>(f:F,q:Claim<K>) -> bool {
    &&& forall|arg:&mut Input<'_,K>| arg.ready() && (*arg) is File ==> #[trigger] f.requires((arg,))
    &&& forall|arg:&mut Input<'_,K>,r:Result<(),FileError>|
        arg.ready() && (*arg) is File
        && #[trigger] f.ensures((arg,),r) ==> q((*arg).file_case().file,backing::<K>(*final(arg)),r)
}

struct User<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>>(F,Ghost<Claim<K>>);

impl<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>> User<K,F> {
    #[verifier::prophetic]
    #[verifier::type_invariant]
    spec fn ready(self) -> bool { accepts::<K,F>(self.0,self.1@) }

    fn new(f:F,claim:Ghost<Claim<K>>) -> (r:Self)
        requires accepts::<K,F>(f,claim@),
        ensures r.0==f, r.1==claim,
    { User(f,claim) }
}

impl<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>> Editor for User<K,F> {
    type Io = K;
    #[verifier::prophetic]
    closed spec fn performed(self,before:&K,after:&K,
        file:File,size:u64,r:Result<(),FileError>) -> bool {
        delivered::<K>(before,self.1@,file,size,r)
    }

    closed spec fn retired(self,before:&K,after:&K,file:Option<File>) -> bool {
        before.retired(self.0,after,file)
    }

    fn invoke(self,io:&mut K,file:&File,size:u64,checked:Ghost<(Abi,K)>) -> Result<(),FileError> {
        proof { use_type_invariant(&self); }
        let buffer = lend(io,file,size,checked);
        let ghost input = buffer;
        let reply = Artifact::edit_file(buffer,size,self.0);
        assert(exists|out:Option<Buffer<K>>| #[trigger] (self.1@)(input,out,reply));
        assert(delivered::<K>(io,self.1@,*file,size,reply));
        io.after_edit(file,&reply);
        reply
    }

    fn discard(self,io:&mut K,file:Option<&File>) {
        io.drop_capture(self.0,file);
    }
}

// Both staged and direct reports retain the admitted argument. Scope ends
// at the callback boundary because the caller may replace the Artifact.
spec fn borrowed_input<K:EditIo>(end:&K,claim:Claim<K>,file:File,version:Version,reply:Result<(),FileError>) -> bool {
    exists|at:K| #[trigger] delivered::<K>(&at,claim,file,version.size,reply)
        && retains(&at,end) && describes(current_slots(&at),file.descriptor,version.identity)
}

proof fn staged_editor<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>,P:crate::publication::PublicationPath>(
    end:&K,log:Seq<crate::publication::Event<P,std::fs::File,User<K,F>,FileError>>,editor:User<K,F>,reply:Option<Result<(),FileError>>,
)
    requires crate::public_publication::edited(end,log,editor,reply),
    ensures reply matches Some(r) ==> log.len()>2 &&
        (log[2] matches crate::publication::Event::Edit(file,size,c,Ok(actual)) && c==editor && actual==r &&
            (log[1] matches crate::publication::Event::Stat(f,Ok(entry)) && f==file && entry.version.size==size &&
                borrowed_input(end,editor.1@,native_publication_io::key(&file),entry.version,r))),
{}

type Decision = rewrite::Decision<FileError>;

struct Text<K:EditIo,C:FnOnce(&[u8])->Decision>(C,Ghost<core::marker::PhantomData<K>>);

impl<K:EditIo,C:FnOnce(&[u8])->Decision> Text<K,C> {
    #[verifier::prophetic]
    #[verifier::type_invariant]
    spec fn total(&self) -> bool { forall|s:&[u8]| #[trigger] self.0.requires((s,)) }

    fn new(edit:C) -> (r:Self)
        requires forall|s:&[u8]| #[trigger] edit.requires((s,)),
        ensures r.0 == edit,
    { Text(edit,Ghost(core::marker::PhantomData)) }
}

impl<K:EditIo,C> rewrite::RetireEditor<Buffer<K>,C> for K {
    type Loan = File;

    closed spec fn ready(&self, loan:&File, descriptor:Option<(u32,int,int,bool)>) -> bool {
        binding(self,*loan,descriptor)
    }

    closed spec fn completed(&self, end:&Self, loan:&File, file:&Buffer<K>, unused:Option<C>) -> bool {
        &&& retains(self,end)
        &&& native_publication_io::retains(self,end,loan.descriptor)
        &&& exists|joined:K| #[trigger] retains(self,&joined) &&
            native_publication_io::retains(self,&joined,loan.descriptor) &&
            joined.image(loan.descriptor) == file.image() &&
            match unused {
                Some(edit) => joined.retired(edit,end,Some(*loan)) && retains(&joined,end) &&
                    native_publication_io::retains(&joined,end,loan.descriptor),
                None => joined == *end,
            }
    }

    fn discard(&mut self, loan:&File, file:&Buffer<K>, edit:C) {
        self.resume(loan,file);
        let ghost joined = *self;
        self.drop_capture(edit,Some(loan));
        proof {
            retain(old(self),&joined,self);
            native_publication_io::retain_loan(old(self),&joined,self,loan.descriptor);
            assert(retains(old(self),&joined));
        }
    }

    fn finish(&mut self, loan:&File, file:&Buffer<K>) {
        self.resume(loan,file);
        assert(retains(old(self),self));
    }
}

#[verifier::prophetic]
spec fn rewritten<K:EditIo,C:FnOnce(&[u8])->Decision>(
    start:&K,end:&K,file:File,initial:u64,edit:C,r:Result<(),FileError>,
) -> bool {
    exists|before:native_artifact::FileArtifact<K::Kernel,K::Allocator>,
            after:native_artifact::FileArtifact<K::Kernel,K::Allocator>,actual:rewrite::Actual<FileError>|
        before.size == initial && #[trigger] view(start,file,initial,&before.file)
        && before.file.descriptor() == after.file.descriptor() && after.file.ready()
        && #[trigger] rewrite::file_finished(&before,&after,edit,actual,r)
        && <K as rewrite::RetireEditor<Buffer<K>,C>>::completed(start,end,&file,&after.file,
            if actual is None { Some(edit) } else { None })
}

impl<K:EditIo,C:FnOnce(&[u8])->Decision> Editor for Text<K,C> {
    type Io = K;

    #[verifier::prophetic]
    closed spec fn performed(self,before:&K,after:&K,file:File,size:u64,reply:Result<(),FileError>) -> bool {
        rewritten(before,after,file,size,self.0,reply)
    }

    closed spec fn retired(self,before:&K,after:&K,file:Option<File>) -> bool {
        before.retired(self.0,after,file)
    }

    fn invoke(self,io:&mut K,file:&File,size:u64,checked:Ghost<(Abi,K)>) -> Result<(),FileError> {
        proof { use_type_invariant(&self); }
        let ghost start = *io;
        let mut open = native_artifact::FileArtifact {file:lend(io,file,size,checked),size};
        let ghost before = open;
        let mut actual = Ghost(None);
        let reply = rewrite::file(&mut open,self.0,io,file,&mut actual);
        proof {
            assert(<K as rewrite::RetireEditor<Buffer<K>,C>>::completed(&start,io,file,&open.file,
                if actual@ is None { Some(self.0) } else { None }));
        }
        reply
    }

    fn discard(self,io:&mut K,file:Option<&File>) {
        io.drop_capture(self.0,file);
    }
}

// Every abstract request is a cut of the same actor's native history.
// Preflight has its own cut because the producer runs before the next lookup.
#[verifier::prophetic]
spec fn observed_step<K:PathIo,C:Editor<Io=K>>(target:Target,before:&K,after:&K,event:Observation<C>) -> bool {
    let abi = target.abi();
    &&& retains(before,after)
    &&& match event {
        Event::Lookup(path,reply) => sampled(target,before,after,path@,reply),
        Event::Open(path,reply) => files::opened(abi,path@,before,after,reply),
        Event::Edit(file,size,editor,reply) => native_publication_io::retains(before,after,slot(&file))
            && edit_observed(abi,before.history(),current_slots(before),after,key(&file),size,editor,reply),
        Event::Close(file,reply) => files::closed(before,after,target,slot(&file),reply),
        Event::Abandon(file,()) => {
            let reply=after.history().last().1;
            &&& after.history() == before.history().push((files::close_call(abi,slot(&file)),reply))
            &&& carrying_close(before,after,slot(&file),reply)
        },
        Event::Discard(editor,()) => editor.retired(before,after,None),
        Event::Unlink(path,_,reply) => unchanged_slots(before,after)
            && exists|raw:Result<(),i32>| #[trigger] os_result(raw) == reply
                && installed::changed_entry(abi,path@,None,before.history(),after.history(),raw),
    }
}

struct Receipt<K,C> { event:Observation<C>, after:K }
type Trace<K,C> = Seq<Receipt<K,C>>;

spec fn events<K,C>(trace:Trace<K,C>) -> Seq<Observation<C>> {
    trace.map_values(|receipt:Receipt<K,C>|receipt.event)
}

spec fn at<K,C>(scope:(K,Target),trace:Trace<K,C>,cut:int) -> K {
    if cut == 0 { scope.0 } else { trace[cut-1].after }
}

#[verifier::prophetic]
spec fn linked<K:PathIo,C:Editor<Io=K>>(scope:(K,Target),actor:&K,trace:Trace<K,C>,i:int) -> bool {
    let step=trace[i];
    let before=at(scope,trace,i);
    &&& observed_step(scope.1,&before,&step.after,step.event)
    &&& retains(&step.after,actor)
}

#[verifier::prophetic]
#[verifier::opaque]
spec fn recorded<K:PathIo,C:Editor<Io=K>>(scope:(K,Target),actor:&K,trace:Trace<K,C>) -> bool {
    &&& *actor == at(scope,trace,trace.len() as int)
    &&& forall|i:int| 0 <= i < trace.len() ==> #[trigger] linked(scope,actor,trace,i)
}

#[verifier::spinoff_prover]
proof fn append<K:PathIo,C:Editor<Io=K>>(
    scope:(K,Target),prior:&K,actor:&K,trace:Trace<K,C>,event:Observation<C>,
) -> (next:Trace<K,C>)
    requires retains(&scope.0,prior), recorded(scope,prior,trace),
        observed_step(scope.1,prior,actor,event),
    ensures recorded(scope,actor,next), retains(&scope.0,actor),
        events(next) == events(trace).push(event), next.last().after == *actor,
{
    reveal(recorded);
    retain(&scope.0,prior,actor);
    let events = events(trace);
    let log = events.push(event);
    let next = trace.push(Receipt {event,after:*actor});
    assert(self::events(next) =~= log);
    assert forall|i:int| 0 <= i < next.len() implies #[trigger] linked(scope,actor,next,i) by {
        if i < trace.len() {
            assert(next[i] == trace[i] && at(scope,next,i) == at(scope,trace,i));
            assert(linked(scope,prior,trace,i));
            retain(&trace[i].after,prior,actor);
        } else { assert(at(scope,next,i) == *prior); }
    }
    next
}

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(C)]
struct Native<K:PathIo,C:Editor<Io=K>> {
    actor:K,
    target:Target,
    anchor:Ghost<K>,
    trace:Ghost<Trace<K,C>>,
}

impl<K:PathIo,C:Editor<Io=K>> Native<K,C> {
    spec fn cut(&self) -> (K,Target) { (self.anchor@,self.target) }

    fn new(actor:K,target:Target) -> (r:Self)
        requires target.abi() == installed::abi(),
        ensures r.actor == actor, r.target == target, r.active(),
            r.events().len() == 0, r.cut() == (actor,target),
    {
        proof { reveal(recorded); }
        let ghost anchor = actor;
        Native { actor, target, anchor:Ghost(anchor), trace:Ghost(Seq::empty()) }
    }

    fn lookup_path(&mut self,path:&Vec<u8>) -> (r:Result<Option<Entry>,FileError>)
        requires old(self).active(),
        ensures final(self).active(), final(self).scope() == old(self).scope(),
            final(self).target == old(self).target,
            final(self).events() == old(self).events().push(Event::Lookup(*path,r)),
            final(self).trace@.last().after == final(self).actor,
            sampled(old(self).target,&old(self).actor,&final(self).actor,path@,r),
    {
        let ghost before = self.actor;
        let raw = files::lookup_bytes(&mut self.actor,path.as_slice());
        let reply = os(raw);
        proof {
            let next = append(old(self).cut(),&before,&self.actor,self.trace@,Event::Lookup(*path,reply)); self.trace = Ghost(next);
            assert(sampled(self.target,&before,&self.actor,path@,reply));
        }
        reply
    }
}

impl<K:PathIo,C:Editor<Io=K>> Output<Vec<u8>,Owner,C,FileError> for Native<K,C> {
    type Scope = (K,Target);

    closed spec fn events(&self) -> Seq<Observation<C>> { events(self.trace@) }
    closed spec fn scope(&self) -> Self::Scope { self.cut() }
    #[verifier::prophetic]
    closed spec fn active(&self) -> bool {
        &&& retains(&self.anchor@,&self.actor)
        &&& self.target.abi() == installed::abi()
        &&& recorded(self.cut(),&self.actor,self.trace@)
    }

    fn lookup(&mut self,path:&Vec<u8>) -> (r:Result<Option<Entry>,FileError>) {
        self.lookup_path(path)
    }

    fn open(&mut self,path:&Vec<u8>) -> (r:Result<(Owner,Entry),FileError>) {
        let ghost before = self.actor;
        let reply = files::open(&mut self.actor,self.target,path.as_slice());
        proof { let next = append(old(self).cut(),&before,&self.actor,self.trace@,Event::Open(*path,reply)); self.trace = Ghost(next); }
        reply
    }

    fn update(&mut self,file:&Owner,size:u64,editor:C) -> (r:Result<Result<(),FileError>,FileError>) {
        let ghost before = self.actor;
        let reply = checked_edit(&mut self.actor,self.target.architecture(),file,size,editor);
        proof { let next = append(old(self).cut(),&before,&self.actor,self.trace@,Event::Edit(*file,size,editor,reply)); self.trace = Ghost(next); }
        reply
    }

    fn close(&mut self,file:Owner) -> (r:Result<(),FileError>) {
        let ghost used = file;
        let ghost before = self.actor;
        let reply = close_installed(&mut self.actor,self.target,file);
        proof { let next = append(old(self).cut(),&before,&self.actor,self.trace@,Event::Close(used,reply)); self.trace = Ghost(next); }
        reply
    }

    fn abandon(&mut self,file:Owner) {
        let ghost before = self.actor;
        let ghost used = file;
        retire_installed(&mut self.actor,file);
        proof { let next = append(old(self).cut(),&before,&self.actor,self.trace@,Event::Abandon(used,())); self.trace = Ghost(next); }
    }

    fn discard_unused(&mut self,editor:C) {
        let ghost before = self.actor;
        editor.discard(&mut self.actor,None);
        proof { let next = append(old(self).cut(),&before,&self.actor,self.trace@,Event::Discard(editor,())); self.trace = Ghost(next); }
    }

    fn unlink(&mut self,path:&Vec<u8>,file:&Owner) -> (r:Result<(),FileError>) {
        let ghost before = self.actor;
        let reply = os(unlink_installed(&mut self.actor,path.as_slice()));
        proof { let next = append(old(self).cut(),&before,&self.actor,self.trace@,Event::Unlink(*path,*file,reply)); self.trace = Ghost(next); }
        reply
    }
}

spec fn sampled<K:PathIo>(target:Target,before:&K,after:&K,path:Seq<u8>,
    observed:Result<Option<Entry>,FileError>) -> bool {
    &&& retains(before,after) && unchanged_slots(before,after)
    &&& exists|raw:Seen| #[trigger] os_result(raw) == observed &&
        direct_lookup(target.abi(),path,after.history().skip(before.history().len() as int),raw)
}

type Run<K,S> = Option<(Report,ParentRelease<S,K>)>;

spec fn report<K,S>(run:Run<K,S>) -> Option<Report> {
    if let Some(launch)=run { Some(launch.0) } else { None }
}

spec fn preflight_retired<K:PathIo+command_drop::Runtime,C:Editor<Io=K>>(
    command:NativeCommand,editor:C,before:&K,after:&K,
) -> bool {
    exists|middle:K,hooks:Seq<command_drop::Receipt>,table:crate::inheritance::DescriptorTable|
        editor.retired(before,&middle,None) && retains(before,&middle) && retains(&middle,after)
        && #[trigger] command_drop::complete(command.hooks@,hooks,middle.table(),table)
        && command_drop::respected::<K>(hooks)
        && after.table() == crate::native_pipes::retire_configured_stdio(table,&command)
}

spec fn retained_launch<K,S,C,const MUSL:bool>(
    command:NativeCommand,editor:C,preflight:&K,caller:&Signals<S,MUSL>,signals:&Signals<S,MUSL>,
    run:Run<K,Signals<S,MUSL>>, scope:&K,after:&K,
) -> bool
    where K:PathIo+StderrActor<Child=S>,S:native_child::Kernel,C:Editor<Io=K>,
{
    &&& retains(preflight,scope) && retains(scope,after)
    &&& match run {
        Some((report,release)) => {
            &&& release.returned(preflight,&command,None,caller,report,scope)
            &&& *signals == release.restored && release.diagnostic is None
            &&& report.outcome matches launch::CommandResult::Exited(status) ==>
                crate::owned_wait_status(release.stage,&release.restored,report,status)
            &&& !report.authorized() ==> editor.retired(scope,after,None)
        },
        None => *scope == *after && *signals == *caller && preflight_retired(command,editor,preflight,scope),
    }
}

// Standalone preflight and editing are separate calls. The application can
// run its producer between them, so only the saved name and version persist.
impl GeneratedFile<Vec<u8>> {
    fn new<K:PathIo,C:Editor<Io=K>>(path:Vec<u8>,io:&mut Native<K,C>)
        -> (r:Result<Self,DirectEditError<Vec<u8>,FileError>>)
        requires old(io).active(),
        ensures final(io).active(), final(io).scope() == old(io).scope(), ({
            let lookup = final(io).events().last();
            &&& final(io).events() == old(io).events().push(lookup)
            &&& lookup matches Event::Lookup(name,seen) && name == path
                && sampled(old(io).target,&old(io).actor,&final(io).actor,path@,seen)
                && match (r,direct::initial(seen)) {
                    (Ok(file),Ok(version)) => file.path == path && file.before == version,
                    (Err(error),Err(cause)) => error.path == path && error.cause == cause,
                    _ => false,
                }
        }),
    {
        let sample = io.lookup_path(&path);
        Self::capture(path,sample)
    }
}

// The close consumes the owner from the actual successful open. Every
// intervening native observation sees that same description.
spec fn released_owner<K:PathIo,C>(scope:(K,Target),actor:&K,trace:Trace<K,C>) -> bool {
    let open = 1int;
    open < trace.len() ==> (trace[open as int].event matches Event::Open(_,Ok((file,_))) ==> {
        let begin = &trace[open as int].after;
        let cut = direct::file_retirement(events(trace));
        let end = at(scope,trace,cut);
        &&& borrowed(current_slots(begin),slot(&file),description(&file))
        &&& native_publication_io::retains(begin,&end,slot(&file))
        &&& !has_slot(current_slots(&trace[cut].after),slot(&file))
        &&& retains(&trace[cut].after,actor)
    })
}

#[verifier::spinoff_prover]
proof fn release_owner<K:PathIo,C:Editor<Io=K>>(
    scope:(K,Target),actor:&K,trace:Trace<K,C>,path:Vec<u8>,before:Option<Version>,editor:C,result:Result<(),DirectEditCause<FileError>>,
)
    requires recorded(scope,actor,trace), direct::finished(events(trace),path,before,editor,result),
    ensures released_owner(scope,actor,trace),
{
    reveal(recorded);
    let log = events(trace);
    let open = 1int;
    if let (true,Event::Open(_,Ok((file,_)))) = (open < trace.len(),trace[open as int].event) {
        assert(2 < log.len() <= 6);
        let last = direct::file_retirement(events(trace));
        let begin = &trace[open as int].after;
        let end = at(scope,trace,last);
        assert(linked(scope,actor,trace,open as int));
        assert(linked(scope,actor,trace,last));
        if open + 1 < last {
            let edited = &trace[(open+1) as int].after;
            assert(linked(scope,actor,trace,(open+1) as int));
            if open + 2 < last {
                let checked = &trace[(open+2) as int].after;
                assert(linked(scope,actor,trace,(open+2) as int));
                native_publication_io::retain_loan(begin,edited,checked,slot(&file));
                if open + 3 < last {
                    assert(linked(scope,actor,trace,(open+3) as int));
                    native_publication_io::retain_loan(begin,checked,&end,slot(&file));
                }
            }
        }
        assert(native_publication_io::retains(begin,&end,slot(&file)));
    }
}

type Edit = Result<(),DirectEditError<Vec<u8>,FileError>>;

type Edited<K,C> = (Edit,K,Ghost<Trace<K,C>>);
#[verifier::prophetic]
spec fn generated_result<K:PathIo,C:Editor<Io=K>>(actor:K,target:Target,generated:GeneratedFile<Vec<u8>>,editor:C,r:Edited<K,C>) -> bool {
    let trace = r.2@;
    let events = events(trace);
    &&& public_result(generated.path,inner(r.0),r.0)
    &&& direct::finished(events,generated.path,generated.before,editor,inner(r.0))
    &&& recorded((actor,target),&r.1,trace)
    &&& released_owner((actor,target),&r.1,trace)
    &&& retains(&actor,&r.1)
}

impl GeneratedFile<Vec<u8>> {
    fn rewrite_text<K:EditIo,C:FnOnce(&[u8])->Decision>(self,actor:K,target:Target,rewrite:C) -> (r:Edited<K,Text<K,C>>)
        requires target.abi() == installed::abi(), forall|s:&[u8]| #[trigger] rewrite.requires((s,)),
        ensures generated_result(actor,target,self,Text(rewrite,Ghost(core::marker::PhantomData)),r),
    { generated_edit(actor,target,self,Text::new(rewrite)) }
}

fn generated_edit<K:PathIo,C:Editor<Io=K>>(
    actor:K,target:Target,generated:GeneratedFile<Vec<u8>>,editor:C,
) -> (r:Edited<K,C>)
    requires target.abi() == installed::abi(),
    ensures generated_result(actor,target,generated,editor,r),
{
    let mut io = Native::new(actor,target);
    let result = generated.edit(&mut io,editor);
    proof {
        release_owner((actor,target),&io.actor,io.trace@,generated.path,generated.before,editor,inner(result));
    }
    (result,io.actor,io.trace)
}

// Only an acknowledged edit can reach close. Cleanup cannot replace a
// callback failure and no earlier rejection supplies an editor response.
spec fn returned<E>(result:Result<(),DirectEditCause<E>>)->Option<Result<(),E>> {
    match result {
        Ok(()) | Err(DirectEditCause::CloseFailed(_)) => Some(Ok(())),
        Err(DirectEditCause::EditFailed{error,..}) => Some(Err(error)),
        _ => None,
    }
}

spec fn promised<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>>(
    end:&K,events:Seq<Observation<User<K,F>>>,editor:User<K,F>,reply:Option<Result<(),FileError>>,
) -> bool {
    &&& reply matches Some(value) ==> events.len()>2 &&
        (events[2] matches Event::Edit(file,size,user,Ok(r)) && user==editor && r==value &&
            (events[1] matches Event::Open(_,Ok((f,entry))) && f==file && entry.version.size==size &&
                borrowed_input(end,editor.1@,key(&file),entry.version,r)))
    &&& forall|i:int| 0<=i<events.len() ==> (#[trigger] events[i] matches Event::Edit(_,_,c,Ok(r))
        ==> i==2 && c==editor && reply==Some(r))
}

#[verifier::spinoff_prover]
proof fn report_editor<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>>(
    scope:(K,Target),actor:&K,trace:Trace<K,User<K,F>>,path:Vec<u8>,before:Option<Version>,
    editor:User<K,F>,result:Result<(),DirectEditCause<FileError>>,
)
    requires recorded(scope,actor,trace), direct::finished(events(trace),path,before,editor,result),
    ensures promised(actor,events(trace),editor,returned(result)),
{
    reveal(recorded);
    let i = 2int;
    if i<trace.len() {
        let step = trace[i];
        let open = trace[i-1];
        if let Event::Edit(_,_,_,Ok(reply)) = step.event {
            if let Ok(value) = reply { assert(value == ()); }
            assert(linked(scope,actor,trace,i) && linked(scope,actor,trace,i-1));
            if let (Event::Open(_,Ok((_,entry))),Event::Edit(file,size,_,_)) = (open.event,step.event) {
                native_publication_io::report_invocation(scope.1.abi(),open.after.history(),current_slots(&open.after),
                    &step.after,actor,editor,key(&file),entry.version,reply);
            }
        }
    }
}

impl GeneratedFile<Vec<u8>> {
    fn edit_artifact<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>>(
        self,actor:K,target:Target,f:F,claim:Ghost<Claim<K>>,
    ) -> (r:Edited<K,User<K,F>>)
        requires target.abi() == installed::abi(), accepts::<K,F>(f,claim@),
        ensures generated_result(actor,target,self,User(f,claim),r),
            promised(&r.1,events(r.2@),User(f,claim),returned(inner(r.0))),
    {
        let result=generated_edit(actor,target,self,User::<K,F>::new(f,claim));
        proof { report_editor((actor,target),&result.1,result.2@,self.path,self.before,User(f,claim),inner(result.0)); }
        result
    }
}

type Receipts<K,S,C> = (K,Retained<K,S,C>);
type Preflight<K> = (Vec<u8>,Result<Option<Entry>,FileError>,K);
type Retained<K,S,C> = Ghost<(Run<K,S>,K,Trace<K,C>,Preflight<K>)>;

spec fn producer_events<K,C>(preflight:Preflight<K>,trace:Trace<K,C>) -> Seq<Observation<C>> {
    seq![Event::Lookup(preflight.0,preflight.1)] + events(trace)
}

#[verifier::prophetic]
closed spec fn observed<K,S,C,const MUSL:bool>(
    initial:&K,command:NativeCommand,editor:C,path:Seq<u8>,caller:&Signals<S,MUSL>,signals:&Signals<S,MUSL>,
    target:Target,
    result:Public,retained:Receipts<K,Signals<S,MUSL>,C>,
) -> bool
    where K:PathIo+StderrActor<Child=S>,S:native_child::Kernel,C:Editor<Io=K>,
{
    let (after,proofs) = retained;
    let (run,scope,trace,preflight) = proofs@;
    &&& result matches Err(error) ==> error.path@ == path
    &&& preflight.0@ == path && sampled(target,initial,&preflight.2,path,preflight.1)
    &&& retained_launch(command,editor,&preflight.2,caller,signals,run,&scope,&after)
    &&& direct::produced(producer_events(preflight,trace),preflight.0,editor,report(run),inner(result))
    &&& retains(initial,&after)
    &&& recorded((scope,target),&after,trace)
    &&& released_owner((scope,target),&after,trace)
}

#[verifier::spinoff_prover]
fn edit_after_native<K,S,P,C,const MUSL:bool>(
    mut actor:K,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,command:NativeCommand,path:Vec<u8>,editor:C,
) -> (r:(Public,Receipts<K,Signals<S,MUSL>,C>))
    where K:PathIo+StderrActor<Child=S>,S:native_child::Kernel,P:ProcessId<Task=K::Task>,C:Editor<Io=K>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        crate::native_task::matches_target::<K>(target,MUSL),captured_bindings(command.captures(),actor.table()),
    ensures observed(&actor,command,editor,path@,old(signals),final(signals),target,r.0,r.1),
{
    let ghost initial = actor;
    proof { initial.stderr_parent_context(); }
    let seen = os(files::lookup_bytes(&mut actor,path.as_slice()));
    let ghost preflight = (path,seen,actor);
    proof { actor.stderr_parent_context(); }
    let before = match observe(seen) {
        Ok(before) => before,
        Err(cause) => {
            editor.discard(&mut actor,None);
            let ghost middle = actor;
            let (after,retired) = command_drop::release(actor,command);
            proof {
                reveal(recorded);
                retain(&preflight.2,&middle,&after);
                retain(&initial,&preflight.2,&after);
                assert(command_drop::complete(command.hooks@,retired@.0,middle.table(),retired@.1));
                assert(preflight_retired(command,editor,&preflight.2,&after));
            }
            return (Err(DirectEditError { path, cause }),(after,Ghost((None,after,Seq::empty(),preflight))));
        },
    };
    let (report,release,opened) = native_parent::run_public(actor,command,None,signals,process,target);
    let mut io = Native::new(opened,target);
    let raw = direct::edit_produced(&mut io,&path,before,report,editor);
    let result = match raw {
        Ok(outcome) => Ok(outcome),
        Err(cause) => Err(DirectEditError { path, cause }),
    };
    proof {
        let after = io.actor;
        let log = producer_events(preflight,io.trace@);
        assert(log[0] == Event::Lookup(path,seen));
        assert(log.skip(1) =~= events(io.trace@));
        retain(&initial,&preflight.2,&opened);
        retain(&initial,&opened,&after);
        assert(public_result(path,inner(result),result));
        if report.authorized() {
            let reply = match inner(result) { Err(e)=>Err(e), Ok(_)=>Ok(()) };
            release_owner((opened,target),&after,io.trace@,path,before,editor,reply);
        } else {
            reveal(recorded);
            assert(linked((opened,target),&after,io.trace@,0));
            assert(editor.retired(&opened,&after,None));
        }
    }
    (result,(io.actor,Ghost((Some((report,release@)),opened,io.trace@,preflight))))
}

// A declined command and an early file error both preclude an editor call.
spec fn produced_reply(result:Public)->Option<Result<(),FileError>> {
    match inner(result) {
        Ok(DirectEditOutcome::Edited) => Some(Ok(())),
        Ok(DirectEditOutcome::ProducerReturned(_)) => None,
        Err(e) => returned(Err(e)),
    }
}

fn edit_output_native<K,S,P,F,const MUSL:bool>(
    actor:K,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,command:NativeCommand,
    output:Vec<u8>,f:F,claim:Ghost<Claim<K>>,
) -> (r:(Public,Receipts<K,Signals<S,MUSL>,User<K,F>>))
    where K:EditIo+StderrActor<Child=S>,S:native_child::Kernel,P:ProcessId<Task=K::Task>,
        F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>,
    requires old(signals).phase() == signals::Phase::Setup(delivery::watched_mask()),
        crate::native_task::matches_target::<K>(target,MUSL),captured_bindings(command.captures(),actor.table()),
        accepts::<K,F>(f,claim@),
    ensures observed(&actor,command,User(f,claim),coordinate(command.cwd_bytes(),output@),old(signals),final(signals),target,r.0,r.1),
        promised(&r.1.0,events(r.1.1@.2),User(f,claim),produced_reply(r.0)),
{
    let edit=User::<K,F>::new(f,claim);
    let path = crate::unix_path::output_path(command.get_cwd(), output);
    let result = edit_after_native(actor, signals, process, target, command, path, edit);
    proof {
        let (run,scope,trace,preflight)=result.1.1@;
        if let Some((report,_)) = run {
            let log = producer_events(preflight,trace);
            assert(log.skip(1) =~= events(trace));
            if report.authorized() {
                let before=direct::initial(preflight.1)->Ok_0;
                let reply=match inner(result.0) { Err(e)=>Err(e), Ok(_)=>Ok(()) };
                report_editor((scope,target),&result.1.0,trace,preflight.0,before,edit,reply);
            }
        }
    }
    result
}

}
