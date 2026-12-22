//! Dispatch the public file helpers through the shared native file laws.

use crate::inputs::{Edit, ReservedInput, RewriteError};
use crate::response_open::{self, RegularInput, read_regular};
use crate::response_stage::{self, appended, copied, created, descriptor_table};
use crate::{
    file_identity::{Entry, FileIdentity, same_identity},
    native_commit::{self, Abi, Call, Observations, Reply, current_slots, restored_slots},
    native_direct_output::{PathIo, entry_follow, followed_entry},
    native_metadata::{Stat, file_identity},
    path_coordinates::{self, ResolveError, bare_name, final_name, rooted, terminal},
    public_values::{
        self, PathPrefixMap, Rules,
        environment::{Environment, lookup},
    },
    remap::{self, Directories, mapped, mapped_directory},
};
use crate::{
    inputs, read_budget,
    staged::{self, OpenFile, Owners, StoreError},
};

use std::{ffi::CStr, fs::File};
use vstd::prelude::*;

use crate::native_fcntl::Target as Libc;

verus! {

type Files = Owners<File>;

fn open_regular<N:PathIo>(io:&mut RegularInput<N>, path:&[u8]) -> (r:read_budget::OpenResult)
    requires old(io).events().len() == 0,
    ensures final(io).origin()==old(io).origin(), final(io).recorded(),
        read_budget::opened(final(io).events(),path@,r), match r {
        Ok((file,info)) => final(io).handed_over(path@,file,info),
        Err(e) => final(io).restored() && final(io).stream_bound() && final(io).failure(path@,e),
    },
{
    let result=read_budget::open(io,path);
    proof {
        io.finish_open(path@,result);
    }
    result
}

fn reserve<K:PathIo>(files:&mut Files, storage:&mut K, name:&CStr) -> (r:ReservedInput)
    ensures inputs::reserved(old(storage),final(storage),name,old(files).0@,final(files).0@,r),
        match r {
            Err(_) => restored_slots(old(storage),final(storage)),
            Ok((_,writer)) => appended(old(storage),final(storage),final(files).0@.last().slot(),Some(writer.slot())),
        },
{
    let result=inputs::reserve(storage,&mut files.0,name);
    proof {
        match &result {
            Err(e) => response_stage::failed(old(storage),storage,name,None,*e),
            Ok((_,writer)) => {
                let made=choose|made:K| #[trigger] created(old(storage),&made,name,Ok(*writer))
                    && copied(&made,storage,writer,Ok(files.0@.last()));
                native_commit::retain(old(storage),&made,storage);
            },
        }
    }
    result
}

type Rewritten = Edit<RewriteError>;

spec fn returned<K:PathIo>(before:&K,after:&K,live:Files,input:Option<Seq<u8>>)->bool {
    let start=descriptor_table(before);
    let end=descriptor_table(after);
    &&& native_commit::retains(before,after)
    &&& after.history()==before.history().push((Call::RewriteReturned(input),Reply::Done))
    &&& forall|i:int| 0<=i<live.0@.len() ==> {
        let slot=(#[trigger] live.0@[i]).slot();
        start.contains_key(slot) ==> end.contains_key(slot) && end[slot].description==start[slot].description
    }
}

// Destruction and a returning callback can both run user code. Protect
// the live owners, but take a new observation of the rest of the table.
trait Rewrite: PathIo {
    fn after_editor(&mut self,files:&Files,input:Option<&[u8]>)
        ensures returned(old(self),final(self),*files,match input { Some(b)=>Some(b@),None=>None });
}

#[verifier::prophetic]
spec fn rewritten<K:Rewrite,C:FnOnce(&[u8])->Edit>(
    files:Files,out:Files,reader:RegularInput<K>,ready:K,end:K,
    name:&CStr,path:&[u8],editor:C,r:Rewritten,
) -> bool {
    &&& reader.recorded() && reader.restored() && reader.stream_bound()
    &&& exists|remaining:usize,read:Result<Seq<u8>,read_budget::ReadError>|
        #[trigger] read_budget::read_result(reader.events(),path@,usize::MAX,remaining,read)
        && returned(&reader.actor(),&ready,files,match read { Ok(bytes)=>Some(bytes), Err(_)=>None })
        && inputs::after_read(files,out,&ready,&end,name,read,editor,r)
    &&& match r {
        Ok(Some(_)) => appended(&ready,&end,out.0@.last().slot(),None),
        Err(RewriteError::Store(_)) => restored_slots(&ready,&end),
        _ => end==ready,
    }
    &&& r matches Err(RewriteError::Read(e)) ==> reader.failure(path@,e)
}

// A caller can recover the callback cut from the retained history. In
// particular, a slot the callback occupied is unavailable to the store.
proof fn rewrite_scope<K:Rewrite,C:FnOnce(&[u8])->Edit>(
    files:Files,out:Files,reader:RegularInput<K>,ready:K,end:K,
    name:&CStr,path:&[u8],editor:C,r:Rewritten,
)
    requires rewritten(files,out,reader,ready,end,name,path,editor,r),
    ensures ({
        let start=reader.origin();
        let i=reader.actor().history().len() as int;
        let later=end.slots_at(i+1);
        &&& native_commit::retains(&start,&end) && native_commit::retains(&reader.actor(),&end)
        &&& i<end.history().len() && end.slots_at(i)==current_slots(&start)
        &&& end.history()[i].0 matches Call::RewriteReturned(bytes)
            && (bytes is None) == (r matches Err(RewriteError::Read(_)))
        &&& match r {
            Ok(Some(path)) => {
                let fd=out.0@.last().slot();
                &&& out.0@.len()==files.0@.len()+1 && staged::names_slot(path@,fd)
                &&& !later.contains_key(fd) && current_slots(&end).contains_key(fd)
                &&& later.submap_of(current_slots(&end))
            },
            _ => out.0@==files.0@ && current_slots(&end)==later,
        }
        &&& !(r matches Ok(Some(_))) && !(r matches Err(RewriteError::Store(_))) ==> end.history().len()==i+1
    }),
{
    let done=reader.actor();
    let cut=ready;
    assert(native_commit::retains(&done,&cut));
    assert(native_commit::retains(&cut,&end));
    native_commit::retain(&done,&cut,&end);
    native_commit::retain(&reader.origin(),&done,&end);
    let i=done.history().len() as int;
    assert(cut.history().len()==i+1);
    assert(end.history()[i]==cut.history()[i]);
    assert(end.slots_at(i+1)==current_slots(&cut));
    assert(current_slots(&cut).submap_of(current_slots(&end)));
}

fn stage_rewrite<K:Rewrite,C:FnOnce(&[u8])->Edit>(
    files:&mut Files, reader:&mut RegularInput<K>,
    name:&CStr, path:&[u8], rewrite:C,
) -> (r:(Rewritten,Ghost<RegularInput<K>>,Ghost<K>))
    requires forall|input:&[u8]| #[trigger] rewrite.requires((input,)),
    ensures r.1@.origin()==old(reader).actor(),
        rewritten(*old(files),*final(files),r.1@,r.2@,final(reader).storage,name,path,rewrite,r.0),
{
    reader.begin();
    let mut remaining = usize::MAX;
    let input = read_regular(reader,path,&mut remaining);
    let seen = Ghost(*reader);
    let storage=&mut reader.storage;
    let mut ready=Ghost(*storage);
    let result = inputs::stage_replacement(storage,files,name,input,rewrite,
        |io:&mut K, live:&Files, bytes:Option<&[u8]>|
            ensures returned(old(io),final(io),*live,match bytes { Some(b)=>Some(b@),None=>None }),
        { io.after_editor(live,bytes); }, &mut ready);
    proof {
        if let Err(RewriteError::Store(e))=&result {
            let image=choose|image:Seq<u8>| #[trigger] staged::store_error(&ready@,storage,name,Some(image),*e);
            response_stage::failed(&ready@,storage,name,Some(image),*e);
        } else if result matches Ok(Some(_)) {
            let fd=files.0@.last().slot();
            let end=current_slots(storage);
            assert(end =~= current_slots(&ready@).insert(fd,end[fd]));
            assert(appended(&ready@,storage,fd,None));
        }
    }
    assert(rewritten(*old(files),*files,seen@,ready@,*storage,name,path,rewrite,result));
    (result,seen,ready)
}

pub(crate) fn stage<K:PathIo>(files:&mut Files, storage:&mut K, name:&CStr, contents:&[u8]) -> (r:Result<Vec<u8>,StoreError>)
    ensures match r {
        Err(e) => final(files).0@==old(files).0@
            && staged::store_error(old(storage),final(storage),name,Some(contents@),e)
            && restored_slots(old(storage),final(storage)),
        Ok(path) => staged::registered(old(storage),final(storage),name,old(files).0@,final(files).0@,contents@,path@)
            && appended(old(storage),final(storage),final(files).0@.last().slot(),None),
    },
{
    let result=staged::store(storage,&mut files.0,name,contents);
    proof {
        if let Err(e)=&result { response_stage::failed(old(storage),storage,name,Some(contents@),*e); }
        else {
            let fd=files.0@.last().slot();
            let end=current_slots(storage);
            assert(end =~= current_slots(old(storage)).insert(fd,end[fd]));
        }
    }
    result
}

pub(super) open spec fn ascii(bytes:Seq<u8>) -> bool {
    forall|i:int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] < 128
}

fn ascii_slot_path(slot:u32) -> (path:Vec<u8>)
    ensures staged::names_slot(path@,slot), ascii(path@),
{
    let path = staged::slot_path(slot);
    proof {
        let prefix = staged::PROC_SELF_FD@;
        assert(ascii(prefix));
        assert forall|i:int| 0 <= i < path@.len() implies #[trigger] path@[i] < 128 by {
            if i < prefix.len() { assert(path@[i] == prefix[i]); }
            else { assert(path@[i] == path@.skip(prefix.len() as int)[i-prefix.len()]); }
        }
    }
    path
}

// The pinned UTF-8 validator accepts every all-ASCII byte sequence.
// String's checked branch keeps the Vec, so its byte view is the same.
pub(super) trait Utf8 {
    fn validate(bytes:&[u8]) -> (r:Result<(),()>) ensures ascii(bytes@) ==> r is Ok;
}

fn ascii_string<U:Utf8>(vec:Vec<u8>) -> (r:Result<Vec<u8>,()>)
    ensures ascii(vec@) ==> r == Ok(vec),
{
    { U::validate(&vec)?; Ok(vec) }
}

pub(super) fn descriptor_path<U:Utf8>(raw:i32) -> (path:Vec<u8>)
    requires raw >= 0,
    ensures staged::names_slot(path@,raw as u32),
{
    let result = ascii_string::<U>(ascii_slot_path(staged::raw_slot(raw)));
    let Ok(path) = result else { unreachable!() };
    path
}

type Bytes = Seq<u8>;
type Calls = Seq<(Call,Reply)>;
type Receipt = (Bytes,(Result<Entry,i32>,Calls));

spec fn bytes(path: Option<Vec<u8>>) -> Option<Bytes> {
    match path { Some(path) => Some(path@), None => None }
}

spec fn calls(receipts:Seq<Receipt>) -> Calls
    decreases receipts.len(),
{
    if receipts.len() == 0 { Seq::empty() }
    else { calls(receipts.drop_last()) + receipts.last().1.1 }
}

proof fn append(a:Seq<Receipt>,b:Seq<Receipt>)
    ensures calls(a+b) == calls(a)+calls(b),
    decreases b.len(),
{
    if b.len()==0 { assert(a+b =~= a); }
    else {
        assert((a+b).drop_last() =~= a+b.drop_last());
        append(a,b.drop_last());
        assert(calls(a+b) =~= calls(a)+calls(b));
    }
}

struct NativeFollow<I:PathIo> {
    io:I,
    abi:Abi,
    base:Ghost<I>,
    receipts:Ghost<Seq<Receipt>>,
}

impl<I:PathIo> Directories for NativeFollow<I> {
    type Status = (Result<Entry,i32>,Calls);
    type Origin = (Abi,I);
    closed spec fn samples(&self) -> Seq<Receipt> { self.receipts@ }
    closed spec fn origin(&self) -> Self::Origin { (self.abi,self.base@) }

    closed spec fn connected(&self) -> bool {
        &&& self.abi == crate::installed_open::abi()
        &&& self.io.history() == self.base@.history() + calls(self.receipts@)
        &&& native_commit::unchanged_slots(&self.base@,&self.io)
        &&& forall|i:int| 0 <= i < self.receipts@.len() ==>
            #[trigger] followed_entry(self.abi,self.receipts@[i].0,self.receipts@[i].1.1,self.receipts@[i].1.0)
    }

    closed spec fn identity_of(status: Self::Status) -> Option<FileIdentity> {
        match status.0 { Ok(s) => Some(s.version.identity), Err(_) => None }
    }

    fn identity(&mut self, path: &[u8]) -> (id: Option<FileIdentity>) {
        let info = self.stat(path).ok()?;
        Some(info.version.identity())
    }
}

impl<I:PathIo> NativeFollow<I> {
    spec fn start(io:I,abi:Abi) -> Self {
        NativeFollow { io, abi, base:Ghost(io), receipts:Ghost(Seq::empty()) }
    }

    fn new(io:I,abi:Abi) -> (view:Self)
        requires abi == crate::installed_open::abi(),
        ensures view.connected(), view==Self::start(io,abi),
    {
        NativeFollow { io, abi, base:Ghost(io), receipts:Ghost(Seq::empty()) }
    }

    fn stat(&mut self,path:&[u8]) -> (reply:Result<Entry,i32>)
        requires old(self).connected(),
        ensures final(self).connected(), final(self).origin()==old(self).origin(),
            final(self).samples() == old(self).samples().push((path@,(reply,final(self).samples().last().1.1))),
    {
        let ghost before = self.io.history();
        let ghost receipts = self.receipts@;
        let reply = entry_follow(&mut self.io,path);
        proof {
            let suffix = self.io.history().skip(before.len() as int);
            self.receipts = Ghost(receipts.push((path@,(reply,suffix))));
            assert(self.receipts@.drop_last() =~= receipts);
            assert(self.io.history() =~= before+suffix);
            assert(self.io.history() =~= self.base@.history()+calls(self.receipts@));
            native_commit::frame_slots(&self.base@,&old(self).io,&self.io);
            assert forall|i:int| 0 <= i < self.receipts@.len() implies
                #[trigger] followed_entry(self.abi,self.receipts@[i].0,self.receipts@[i].1.1,self.receipts@[i].1.0) by {
                    if i < receipts.len() { assert(self.receipts@[i] == receipts[i]); }
                };
        }
        reply
    }

    spec fn extends(&self,after:&Self) -> bool {
        &&& after.connected() && self.origin()==after.origin()
        &&& self.samples().is_prefix_of(after.samples())
        &&& after.io.history() == self.io.history()+calls(after.samples().skip(self.samples().len() as int))
        &&& native_commit::unchanged_slots(&self.io,&after.io)
    }

    proof fn extend(&self,after:&Self)
        requires self.connected(), after.connected(), self.origin()==after.origin(),
            self.samples().is_prefix_of(after.samples()),
        ensures self.extends(after),
    {
        let more = after.samples().skip(self.samples().len() as int);
        assert(self.samples()+more =~= after.samples());
        append(self.samples(),more);
        assert(after.io.history() =~= self.io.history()+calls(more));
        assert forall|i:int| 0<=i<=self.io.history().len()
            implies #[trigger] after.io.slots_at(i) == self.io.slots_at(i) by {
                if i<=self.base@.history().len() { assert(after.io.slots_at(i)==self.base@.slots_at(i)); }
            }
    }
}

type CwdReport = Result<Seq<u8>,i32>;

pub(crate) open spec fn cwd_reply(r: Result<Vec<u8>,i32>) -> CwdReport {
    match r { Ok(path) => Ok(path@), Err(error) => Err(error) }
}

pub(crate) open spec fn cwd_report(report:CwdReport) -> bool {
    match report {
        Ok(path) => crate::path_coordinates::clean_root(path) && !path.contains(0),
        Err(errno) => errno != 34,
    }
}

// The returning Unix std::env::current_dir operation samples an absolute
// spelling or an errno. Its libc retries and temporary walk descriptors
// are internal. It returns with the caller's descriptor set still live.
pub(crate) trait CwdKernel {
    spec fn libc() -> Libc;
    spec fn live(&self) -> Set<i32>;
    spec fn captured(before:&Self, after:&Self, report:CwdReport) -> bool;

    fn target(&self) -> (target: Libc) ensures target == Self::libc();

    fn capture(&mut self) -> (r: Result<Vec<u8>,i32>)
        ensures final(self).live() == old(self).live(),
            Self::captured(old(self),final(self),cwd_reply(r)),
            cwd_report(cwd_reply(r));
}

pub(crate) open spec fn cwd_effect<K:CwdKernel>(before:Cwd<K>,after:Cwd<K>) -> bool {
    after == before || ({
        let reports = after.observations();
        &&& reports.len()>0
        &&& reports == before.observations().push(reports.last())
        &&& before.live()==after.live()
        &&& cwd_report(reports.last())
    })
}

pub(crate) struct Cwd<K> { kernel: K, calls: Ghost<Seq<CwdReport>> }

impl<K:CwdKernel> Cwd<K> {
    pub(crate) closed spec fn observations(&self) -> Seq<CwdReport> { self.calls@ }

    pub(crate) closed spec fn live(&self) -> Set<i32> { self.kernel.live() }

    pub(crate) open spec fn covers<I:Observations>(&self,io:&I) -> bool {
        forall|fd:i32| fd>=0 && native_commit::current_slots(io).contains_key(fd as u32)
            ==> #[trigger] self.live().contains(fd)
    }

    pub(crate) closed spec fn unused(&self) -> bool { self.calls@.len() == 0 }

    pub(crate) closed spec fn first_capture(&self) -> bool {
        self.unused() || (self.calls@.len() == 1 && cwd_report(self.calls@.last()))
    }

    pub(crate) proof fn first_effect(before:Self, after:Self)
        requires before.unused(), cwd_effect(before,after),
        ensures after.first_capture(),
    {}

    fn current_dir(&mut self) -> (result: Result<Vec<u8>,i32>)
        ensures final(self).calls@==old(self).calls@.push(cwd_reply(result)),
            cwd_effect(*old(self),*final(self)),
            K::captured(&old(self).kernel,&final(self).kernel,cwd_reply(result)),
            result matches Ok(path) ==> crate::path_coordinates::clean_root(path@),
    {
        let result = self.kernel.capture();
        self.calls = Ghost(self.calls@.push(cwd_reply(result)));
        result
    }

    pub(crate) fn absolute(&mut self,path:&[u8]) -> (r:Result<Vec<u8>,ResolveError<i32>>)
        ensures path_coordinates::resolution(path@,
                final(self).observations().skip(old(self).observations().len() as int),r),
            cwd_effect(*old(self),*final(self)),
            path@.len()==0 || rooted(path@) ==> *final(self)==*old(self),
            r matches Ok(p) ==> rooted(p@) &&
                (forall|at:int| terminal(path@,at) && bare_name(path@.skip(at)) ==>
                    #[trigger] final_name(p@,path@.skip(at))),
    {
        let mut captured = Ghost(Seq::empty());
        let result = crate::unix_path::absolute_bytes(path,&mut captured);
        let ghost reports = captured@;
        let ghost prior = self.calls@;
        self.calls = Ghost(prior + reports);
        proof {
            let expected = path_coordinates::resolved_bytes(path@,reports)->Some_0;
            path_coordinates::resolution_samples(path@,reports,expected);
            assert(self.calls@.skip(prior.len() as int) =~= reports);
            if reports.len()==1 {
                assert(self.calls@ =~= prior.push(reports[0]));
            } else {
                assert(self.calls@ =~= prior);
            }
        }
        match result {
            Ok(path) => Ok(path),
            Err(error) => match error.raw_os_error() {
                Some(errno) => Err(ResolveError::CurrentDirectory(errno)),
                None => Err(ResolveError::EmptyPath),
            },
        }
    }

}

// The map decoded by the public API is also the map used for cwd aliases.
spec fn alias<S:Directories,E>(rules:Rules,cwd:Result<Bytes,E>,before:&S,after:&S,answer:Option<Vec<u8>>) -> bool {
    &&& after.connected() && before.origin()==after.origin() && before.samples().is_prefix_of(after.samples())
    &&& match cwd {
        Err(_) => after.samples() == before.samples() && answer is None,
        Ok(path) => crate::path_coordinates::clean_root(path) &&
            mapped_directory(mapped(rules,path),
                remap::identities::<S>(after.samples().skip(before.samples().len() as int)),bytes(answer)),
    }
}

spec fn native_alias<K:CwdKernel,I:PathIo>(rules:Rules,before:&Cwd<K>,after:&Cwd<K>,
    prior:&NativeFollow<I>,status:&NativeFollow<I>,answer:Option<Vec<u8>>) -> bool {
    &&& prior.extends(status)
    &&& after.calls@.len()==before.calls@.len()+1
    &&& cwd_effect(*before,*after)
    &&& K::captured(&before.kernel,&after.kernel,after.calls@.last())
    &&& alias(rules,after.calls@.last(),prior,status,answer)
}

fn mapped_native<K:CwdKernel,I:PathIo>(
    paths: &PathPrefixMap, cwd_source: &mut Cwd<K>, status: &mut NativeFollow<I>,
) -> (result: Option<Vec<u8>>)
    requires old(status).connected(),
    ensures native_alias(paths.0.deep_view(),old(cwd_source),final(cwd_source),old(status),final(status),result),
{
    let result = match cwd_source.current_dir() {
        Ok(cwd) => remap::working_directory(&paths.0,&cwd,status),
        Err(_) => None,
    };
    proof { old(status).extend(status); }
    result
}

// A client may ask for the alias immediately after reading configuration.
// Invalid configuration has no cwd or metadata observations.
fn configured_alias<K:CwdKernel,I:PathIo>(
    environment:&mut impl Environment, cwd:&mut Cwd<K>, io:I,
) -> (r:(Result<Option<Vec<u8>>,public_values::Error>,NativeFollow<I>))
    requires K::libc().abi() == crate::installed_open::abi(),
    ensures final(environment).reads() == old(environment).reads().push(
                (b"BUILD_PATH_PREFIX_MAP"@,final(environment).reads().last().1)),
        r.1.origin()==(K::libc().abi(),io),
        old(cwd).covers(&io) ==> final(cwd).covers(&r.1.io),
        match public_values::decoded(lookup(final(environment).reads().last().1,
            b"BUILD_PATH_PREFIX_MAP"@).unwrap_or(Seq::empty())) {
            Err(e) => r.0==Err(e) && *old(cwd)==*final(cwd) && r.1.io==io && r.1.samples().len()==0,
            Ok(rules) => r.0 matches Ok(path) && native_alias(rules,old(cwd),final(cwd),
                &NativeFollow::start(io,K::libc().abi()),&r.1,path),
        },
{
    let mut status = NativeFollow::new(io,cwd.kernel.target().architecture());
    let result = match PathPrefixMap::from_environment(environment) {
        Err(e) => Err(e),
        Ok(paths) => Ok(mapped_native(&paths,cwd,&mut status)),
    };
    (result,status)
}

fn same_file(a: &Stat, b: &Stat) -> (same: bool)
    ensures same == (a.dev == b.dev && a.ino == b.ino),
{
    same_identity(file_identity(a),file_identity(b))
}

fn special_file<I:PathIo>(path: &[u8], status: &mut NativeFollow<I>) -> (special: bool)
    requires old(status).connected(),
    ensures old(status).extends(final(status)), final(status).samples().drop_last() == old(status).samples(),
        final(status).samples().len() == old(status).samples().len() + 1,
        final(status).samples().last().0 == path@,
        special == match final(status).samples().last().1.0 { Ok(info) => !info.regular, Err(_) => false },
{
    let result = match status.stat(path) { Ok(info) => !info.regular, Err(_) => false };
    proof {
        assert(old(status).samples().is_prefix_of(status.samples()));
        old(status).extend(status);
    }
    result
}

}
