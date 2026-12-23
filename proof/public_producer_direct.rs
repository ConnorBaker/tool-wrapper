//! The public direct producer carries one parent through preflight, launch and edit.

use super::{Signals, coordinate};
use crate::direct::{self, DirectCleanup, DirectEditCause, DirectEditOutcome};
use crate::elf_exact_read::Allocator as _;
use crate::file_identity::{Entry, Version, same_identity};
use crate::inheritance::captured_bindings;
use crate::installed_open::{self as installed, description, slot};
use crate::native_artifact::Kernel as _;
use crate::native_artifact::{Artifact, Error as FileError};
use crate::native_commit::Reply;
use crate::native_commit::{
    self, Abi, File, Observations, borrowed, carrying_close, current_slots, retain, retains,
    unchanged_slots,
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
use crate::{
    artifact_admission as admission, native_artifact,
    rewrite::{self, RetireEditor as _},
};
use crate::{command_drop, launch, native_child, signals};
use std::{fs::File as Owner, os::fd::AsRawFd};
use vstd::prelude::*;

// The proof observes the native byte spelling of each OS path.
type Path = [u8];
type PathBuf = Vec<u8>;
use checked_edit as edit_checked;
use close_installed as close_output;
use files::open as open_generated;
use retire_installed as retire_file;

#[verus_verify]
#[path = "../src/files/edit.rs"]
mod edit;
use edit::{DirectEditError, GeneratedFile, edit_fresh};

verus! {

type Seen = Result<Option<Entry>,i32>;
type Public = Result<DirectEditOutcome<Report>,DirectEditError>;
type Report = launch::Report<WaitError>;
type RunReport = Report;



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

// The public constructor returns a borrow of the actual input File. On
// success the same stable view used by producers supplies its byte image.
fn file_artifact<'a,I:EditIo>(io:&mut I,source:&'a Owner,allocator:&mut Option<I::Allocator>)
    -> (r:Result<Input<'a,I>,FileError>)
    requires *old(allocator) matches Some(a) && a.permitted_reservations().contains(a.reservations()),
    ensures retains(old(io),final(io)), unchanged_slots(old(io),final(io)),
        *final(allocator) == if r is Err { *old(allocator) } else { None },
        match r {
            Err(e) => admission::admitted(installed::abi(),old(io).history().len(),
                final(io).history(),slot(source),None,Err(e)),
            Ok(Artifact::File(open)) => admitted(old(io),final(io),installed::abi(),key(source),open.size,Ok(open.size))
                && view(final(io),key(source),open.size,&open.file)
                && open.file.allocator == old(allocator).unwrap() && open.file.ready(),
            _ => false,
        },
{
    let start = Ghost((installed::abi(),*io));
    let storage = crate::artifact_storage::Storage::file(source,io)?;
    let crate::artifact_storage::Storage::File(open) = storage else { unreachable!() };
    let fd = native_publication_io::descriptor(open.file);
    let mut file = lend(io,&fd,open.size,start);
    file.allocator = allocator.take().unwrap();
    Ok(Artifact::File(native_artifact::FileArtifact {file,size:open.size}))
}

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

impl<K:EditIo,C> rewrite::RetireEditor<K::Kernel,K::Allocator,C> for K {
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
        && <K as rewrite::RetireEditor<K::Kernel,K::Allocator,C>>::completed(start,end,&file,&after.file,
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
            assert(<K as rewrite::RetireEditor<K::Kernel,K::Allocator,C>>::completed(&start,io,file,&open.file,
                if actual@ is None { Some(self.0) } else { None }));
        }
        reply
    }

    fn discard(self,io:&mut K,file:Option<&File>) {
        io.drop_capture(self.0,file);
    }
}

// The path sample selects a version. The open descriptor, never a later
// lookup of the name, selects the object passed to the editor and released.
type Sample = Result<Option<Entry>,FileError>;
type Change = Result<(),DirectEditCause<FileError>>;
type Cleanup = DirectCleanup<FileError>;

spec fn sampled<K:PathIo>(target:Target,before:&K,after:&K,path:Seq<u8>,seen:Sample) -> bool {
    &&& retains(before,after) && unchanged_slots(before,after)
    &&& exists|raw:Seen| #[trigger] os_result(raw) == seen &&
        direct_lookup(target.abi(),path,after.history().skip(before.history().len() as int),raw)
}

spec fn abandoned<K:PathIo>(target:Target,before:&K,after:&K,file:Owner) -> bool {
    let reply = after.history().last().1;
    &&& retains(before,after)
    &&& after.history() == before.history().push((files::close_call(target.abi(),slot(&file)),reply))
    &&& carrying_close(before,after,slot(&file),reply)
    &&& !has_slot(current_slots(after),slot(&file))
}

spec fn unlinked<K:PathIo>(target:Target,before:&K,after:&K,path:Seq<u8>,r:Result<(),FileError>) -> bool {
    &&& unchanged_slots(before,after) && retains(before,after)
    &&& exists|raw:Result<(),i32>| #[trigger] os_result(raw) == r
        && installed::changed_entry(target.abi(),path,None,before.history(),after.history(),raw)
}

// Cleanup depends only on identity and link safety. The edit can have
// changed size or times. A failed unlink says nothing about name survival.
spec fn cleaned<K:PathIo>(t:Target,start:&K,end:&K,path:Seq<u8>,entry:Entry,r:Cleanup) -> bool {
    exists|at:K,seen:Sample| #[trigger] sampled(t,start,&at,path,seen) && match seen {
        Ok(Some(e)) if e.regular && e.links==1 && e.version.identity==entry.version.identity =>
            match r {
                DirectCleanup::Unlinked => unlinked(t,&at,end,path,Ok(())),
                DirectCleanup::UnlinkFailed(error) => unlinked(t,&at,end,path,Err(error)),
                _ => false,
            },
        _ => at==*end && r == match seen {
            Err(error) => DirectCleanup::LookupFailed(error),
            Ok(None) => DirectCleanup::Absent,
            Ok(Some(_)) => DirectCleanup::Skipped,
        },
    }
}

// The outer error is failed admission, the inner one is the callback's
// primary error. Only a successful callback makes close errors primary.
spec fn returned(result:Change) -> Option<Result<(),FileError>> {
    match result {
        Ok(()) | Err(DirectEditCause::CloseFailed(_)) => Some(Ok(())),
        Err(DirectEditCause::EditFailed{error,..}) => Some(Err(error)),
        _ => None,
    }
}

spec fn concluded<K:PathIo>(t:Target,opened:&K,edited:&K,end:&K,path:Seq<u8>,file:Owner,entry:Entry,reply:EditResult,r:Change) -> bool {
    match reply {
        Err(e) => abandoned(t,edited,end,file) && r==Err(DirectEditCause::BeforeEdit(e)),
        Ok(Ok(())) => match r {
            Ok(()) => files::closed(edited,end,t,slot(&file),Ok(())),
            Err(DirectEditCause::CloseFailed(e)) => files::closed(edited,end,t,slot(&file),Err(e)),
            _ => false,
        },
        Ok(Err(e)) => r matches Err(DirectEditCause::EditFailed{error,cleanup}) && error==e &&
            exists|last:K| #[trigger] cleaned(t,edited,&last,path,entry,cleanup)
                && retains(edited,&last) && native_publication_io::retains(opened,&last,slot(&file))
                && abandoned(t,&last,end,file),
    }
}

#[verifier::prophetic]
spec fn on_file<C:Editor>(t:Target,opened:&C::Io,end:&C::Io,path:Seq<u8>,file:Owner,entry:Entry,editor:C,r:Change) -> bool {
    let fd = slot(&file);
    &&& retains(opened,end) && !has_slot(current_slots(end),fd)
    &&& exists|edited:C::Io,reply:EditResult|
        #[trigger] edit_observed(t.abi(),opened.history(),current_slots(opened),&edited,key(&file),entry.version.size,editor,reply)
        && retains(opened,&edited) && retains(&edited,end) && native_publication_io::retains(opened,&edited,fd)
        && concluded(t,opened,&edited,end,path,file,entry,reply,r)
    &&& returned(r) matches Some(value) ==>
        native_publication_io::invocation(end,editor,key(&file),entry.version,value)
}

spec fn refused<C:Editor>(start:&C::Io,end:&C::Io,editor:C,r:Change,cause:DirectEditCause<FileError>) -> bool {
    editor.retired(start,end,None) && retains(start,end) && r==Err(cause)
}

#[verifier::prophetic]
spec fn finished<C:Editor>(t:Target,start:&C::Io,end:&C::Io,path:Seq<u8>,prior:Option<Version>,editor:C,r:Change) -> bool {
    &&& retains(start,end)
    &&& exists|seen:Sample,at:C::Io| #[trigger] sampled(t,start,&at,path,seen) && retains(&at,end)
        && match direct::initial(seen) {
            Err(cause) => refused(&at,end,editor,r,cause),
            Ok(Some(v)) if prior!=Some(v) => exists|opened:C::Io,answer:Result<(Owner,Entry),FileError>|
                #[trigger] files::opened(t.abi(),path,&at,&opened,answer) && retains(&at,&opened) && retains(&opened,end)
                && match answer {
                    Err(e) => refused(&opened,end,editor,r,DirectEditCause::BeforeEdit(e)),
                    Ok((file,entry)) => if entry.regular && entry.links==1 && entry.version==v {
                        on_file(t,&opened,end,path,file,entry,editor,r)
                    } else {
                        exists|closed:C::Io| #[trigger] abandoned(t,&opened,&closed,file)
                            && refused(&closed,end,editor,r,DirectEditCause::ChangedBeforeOpen)
                    },
                },
            Ok(_) => refused(&at,end,editor,r,DirectEditCause::MissingOrUnchanged),
        }
}

fn output_metadata<K:PathIo>(actor:&mut K,target:Target,path:&[u8]) -> (r:Sample)
    requires target.abi()==installed::abi(),
    ensures sampled(target,old(actor),final(actor),path@,r),
{
    os(files::lookup_bytes(actor,path))
}

fn unlink_output<K:PathIo>(actor:&mut K,target:Target,path:&[u8],file:&Owner) -> (r:Result<(),FileError>)
    requires target.abi()==installed::abi(),
    ensures unlinked(target,old(actor),final(actor),path@,r),
{
    os(unlink_installed(actor,path))
}

fn discard_editor<C:Editor>(actor:&mut C::Io,editor:C)
    ensures retains(old(actor),final(actor)), editor.retired(old(actor),final(actor),None),
{
    editor.discard(actor,None)
}

type Run<K,S> = Option<(Report,ParentRelease<S,K>)>;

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
        },
        None => *scope == *after && *signals == *caller && preflight_retired(command,editor,preflight,scope),
    }
}

type Edit = Result<(),DirectEditError>;

spec fn inner<T>(r:Result<T,DirectEditError>) -> Result<T,DirectEditCause<FileError>> {
    match r { Ok(value)=>Ok(value), Err(e)=>Err(e.cause) }
}

spec fn captured(path:PathBuf,seen:Sample,saved:Result<GeneratedFile,DirectEditError>) -> bool {
    match (saved,direct::initial(seen)) {
        (Ok(file),Ok(v)) => file.path==path && file.before==v,
        (Err(e),Err(c)) => e.path==path && e.cause==c,
        _ => false,
    }
}

impl GeneratedFile {
    fn rewrite_text<K:EditIo,C:FnOnce(&[u8])->Decision>(self,actor:&mut K,target:Target,rewrite:C) -> (r:Edit)
        requires target.abi()==installed::abi(), forall|s:&[u8]| #[trigger] rewrite.requires((s,)),
        ensures r matches Err(e) ==> e.path==self.path,
            finished(target,old(actor),final(actor),self.path@,self.before,Text(rewrite,Ghost(core::marker::PhantomData)),inner(r)),
    { edit_fresh(actor,target,self,Text::new(rewrite)) }

    fn edit_artifact<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>>(
        self,actor:&mut K,target:Target,f:F,claim:Ghost<Claim<K>>,
    ) -> (r:Edit)
        requires target.abi()==installed::abi(), accepts::<K,F>(f,claim@),
        ensures r matches Err(e) ==> e.path==self.path,
            finished(target,old(actor),final(actor),self.path@,self.before,User(f,claim),inner(r)),
            promised(final(actor),claim@,returned(inner(r))),
    {
        let result = edit_fresh(actor,target,self,User::<K,F>::new(f,claim));
        proof { report_input(actor,f,claim,returned(inner(result))); }
        result
    }
}

proof fn report_input<K:EditIo,F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>>(
    actor:&K,f:F,claim:Ghost<Claim<K>>,answer:Option<Result<(),FileError>>,
)
    requires crate::public_publication::edited(actor,User(f,claim),answer),
    ensures promised(actor,claim@,answer),
{
    if let Some(r) = answer {
        let editor = User(f,claim);
        let (file,v) = choose|file:File,v:Version| #[trigger] native_publication_io::invocation(actor,editor,file,v,r);
        assert(borrowed_input(actor,claim@,file,v,r));
    }
}

spec fn promised<K:EditIo>(end:&K,claim:Claim<K>,reply:Option<Result<(),FileError>>) -> bool {
    reply matches Some(r) ==> exists|file:File,v:Version| #[trigger] borrowed_input(end,claim,file,v,r)
}

// A preflight error consumes both captures. Only the reaped zero exit and
// complete restoration allow a second sample. A refusal preserves the report.
type Receipt<K,S> = (Public,K,Ghost<(Sample,K,Run<K,S>,K)>);

#[verifier::prophetic]
closed spec fn observed<K,S,C,const MUSL:bool>(
    initial:&K,command:NativeCommand,editor:C,path:Seq<u8>,caller:&Signals<S,MUSL>,signals:&Signals<S,MUSL>,
    target:Target,out:Receipt<K,Signals<S,MUSL>>,
) -> bool
    where K:PathIo+StderrActor<Child=S>,S:native_child::Kernel,C:Editor<Io=K>,
{
    let (result,end,cuts) = out;
    let (seen,preflight,run,scope) = cuts@;
    &&& result matches Err(error) ==> error.path@ == path
    &&& sampled(target,initial,&preflight,path,seen) && retains(initial,&end)
    &&& retained_launch(command,editor,&preflight,caller,signals,run,&scope,&end)
    &&& match direct::initial(seen) {
        Err(e) => run is None && inner(result)==Err(e),
        Ok(before) => run matches Some((report,release)) &&
            (report.authorized() ==> crate::reaped_status(release.stage,&release.restored,report,crate::child::WaitStatus(0)))
            && after_producer(target,&scope,&end,path,before,report,editor,result),
    }
}

#[verifier::prophetic]
spec fn after_producer<C:Editor>(target:Target,scope:&C::Io,end:&C::Io,path:Seq<u8>,before:Option<Version>,report:Report,editor:C,result:Public) -> bool {
    &&& result matches Err(error) ==> error.path@ == path
    &&& if report.authorized() {
        match inner(result) {
            Ok(DirectEditOutcome::Edited) => finished(target,scope,end,path,before,editor,Ok(())),
            Err(e) => finished(target,scope,end,path,before,editor,Err(e)),
            _ => false,
        }
    } else { editor.retired(scope,end,None) && result == Ok(DirectEditOutcome::ProducerReturned(report)) }
}

spec fn produced_reply(result:Public)->Option<Result<(),FileError>> {
    match inner(result) {
        Ok(DirectEditOutcome::Edited) => Some(Ok(())),
        Ok(DirectEditOutcome::ProducerReturned(_)) => None,
        Err(e) => returned(Err(e)),
    }
}

#[verifier::spinoff_prover]
fn edit_output_native<K,S,P,F,const MUSL:bool>(
    mut actor:K,signals:&mut Signals<S,MUSL>,process:&mut P,target:Target,command:NativeCommand,
    output:Vec<u8>,f:F,claim:Ghost<Claim<K>>,
) -> (r:Receipt<K,Signals<S,MUSL>>)
    where K:EditIo+StderrActor<Child=S>,S:native_child::Kernel,P:ProcessId<Task=K::Task>,
        F:FnOnce(&mut Input<'_,K>)->Result<(),FileError>,
    requires old(signals).native is Some,
        crate::native_task::matches_target::<K>(target,MUSL),captured_bindings(command.captures(),actor.table()),
        accepts::<K,F>(f,claim@),
    ensures observed(&actor,command,User(f,claim),coordinate(command.cwd_bytes(),output@),old(signals),final(signals),target,r),
        promised(&r.1,claim@,produced_reply(r.0)),
{
    let ghost initial = actor;
    proof { initial.stderr_parent_context(); }
    let path = crate::unix_path::output_path(command.get_cwd(), output);
    let saved = GeneratedFile::capture(&mut actor,target,path);
    let ghost preflight = actor;
    let ghost seen = choose|seen:Sample| sampled(target,&initial,&preflight,path@,seen)
        && captured(path,seen,saved);
    proof { actor.stderr_parent_context(); }
    let file = match saved {
        Ok(file) => file,
        Err(error) => {
            actor.drop_capture(f,None);
            let ghost middle = actor;
            let (after,retired) = command_drop::release(actor,command);
            proof {
                retain(&preflight,&middle,&after);
                retain(&initial,&preflight,&after);
                assert(command_drop::complete(command.hooks@,retired@.0,middle.table(),retired@.1));
                assert(preflight_retired(command,User(f,claim),&preflight,&after));
            }
            return (Err(error),after,Ghost((seen,preflight,None,after)));
        },
    };
    let (report,release,mut actor) = native_parent::run_public(actor,command,None,signals,process,target);
    let ghost scope = actor;
    let result = edit::edit_produced(&mut actor,target,file,report,User::new(f,claim));
    proof {
        retain(&initial,&preflight,&scope);
        retain(&initial,&scope,&actor);
        report_input(&actor,f,claim,produced_reply(result));
    }
    (result,actor,Ghost((seen,preflight,Some((report,release@)),scope)))
}

}
