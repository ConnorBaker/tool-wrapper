//! Native observations for one publication. The editor may run arbitrary
//! code. After it returns only the ordered publication steps are permitted.

use crate::{
    file_identity::{Entry, StatusSource},
    installed_open::{description, slot},
    native_artifact::Error,
    native_commit::{
        self as kernel, Observations, Reply, borrowed, current_slots, retains, unchanged_slots,
    },
    native_direct_output::{PathIo, close_call, direct_open, entry_reply, stat_at},
    native_directory::has_slot,
    native_metadata::describes,
    native_publication_io::{
        self as lending, Editor, installed_files as fs, key, looked_up, lookup, opened_file, os,
        os_result,
    },
    native_task::HOST,
    public_publication::editor_result,
    publication::{
        self, ArtifactState, Destination, Lookup,
        PublicationError::{self, *},
        PublicationOperation::*,
        RenameMode,
        UnpublishedCause::*,
    },
};
use std::fs::File;
use vstd::prelude::*;

verus! {
pub(crate) type Outcome = Result<(),PublicationError<Error>>;
type Ack = Result<(),Error>;
type Open = Result<File,Error>;
type Status = Result<Entry,Error>;

pub(crate) open spec fn acquired<K:PathIo>(start:&K,end:&K,path:Seq<u8>,parent:bool,reply:Open) -> bool {
    let call = if parent { kernel::directory(HOST,path) } else { direct_open(HOST,path) };
    let raw = end.history().last().1;
    &&& retains(start,end)
    &&& if path.contains(0u8) {
        unchanged_slots(start,end) && start.history()==end.history() && reply==Err(Error::Os(22))
    } else {
        kernel::finished(call,start.history(),end.history(),raw) && opened_file(raw,reply)
            && kernel::opening(start,end,call,raw)
    }
    &&& reply matches Ok(file) ==> borrowed(current_slots(end),slot(&file),description(&file))
}

pub(crate) open spec fn closed<K:PathIo>(before:&K,end:&K,file:File) -> bool {
    let reply = end.history().last().1;
    &&& retains(before,end) && !has_slot(current_slots(end),slot(&file))
    &&& end.history()==before.history().push((close_call(HOST,slot(&file)),reply))
    &&& kernel::carrying_close(before,end,slot(&file),reply)
}

pub(crate) open spec fn stable<K:PathIo>(before:&K,after:&K) -> bool {
    retains(before,after) && unchanged_slots(before,after)
}

pub(crate) open spec fn synced<K:PathIo>(start:&K,end:&K,file:File,r:Ack) -> bool {
    let raw = end.history().last().1;
    stable(start,end) && acknowledged(raw,r)
        && kernel::finished(kernel::sync_call(HOST,slot(&file)),start.history(),end.history(),raw)
}

pub(crate) open spec fn acknowledged(raw:Reply,r:Ack) -> bool {
    match raw { Reply::Done => r==Ok(()), Reply::Error(e) => r==Err(Error::Os(e)), _ => false }
}

pub(crate) open spec fn inspected<K:PathIo>(start:&K,end:&K,file:File,r:Status) -> bool {
    stable(start,end) && exists|raw:Result<Entry,i32>| #[trigger] os_result(raw)==r
        && StatusSource::Descriptor(&file).recorded(current_slots(start),start.history(),end.history(),raw)
}

pub(crate) open spec fn rechecked<K:PathIo>(start:&K,end:&K,path:Seq<u8>,r:Lookup<Entry,Error>) -> bool {
    stable(start,end) && !path.contains(0u8) && exists|raw:Result<Entry,i32>| #[trigger] looked_up(raw)==r
        && end.history()==start.history().push((stat_at(HOST,-100i32,path,256),end.history().last().1))
        && entry_reply(raw,end.history().last().1)
}

pub(crate) open spec fn destination<K:PathIo>(start:&K,end:&K,parent:File,name:Seq<u8>,r:Lookup<bool,Error>) -> bool {
    let raw = end.history().last().1;
    &&& stable(start,end) && !name.contains(0u8)
    &&& end.history()==start.history().push((stat_at(HOST,slot(&parent),name,256),raw))
    &&& raw is Metadata || raw is Error
    &&& r==looked_up(lending::regular(raw))
}

pub(crate) open spec fn renamed<K:PathIo>(start:&K,end:&K,src:Seq<u8>,parent:File,name:Seq<u8>,mode:RenameMode,r:Ack) -> bool {
    let call = kernel::rename_call(HOST,-100i32,src,slot(&parent),name,if mode is Create { Some(1u32) } else { None });
    let reply = end.history().last().1;
    stable(start,end) && acknowledged(reply,r) && end.history()==start.history().push((call,reply))
}

// Availability, visibility and durability are different facts. A failed
// rename has no negative implication about the effect on the namespace.
pub(crate) open spec fn installed_at<K:PathIo>(start:&K,end:&K,src:Seq<u8>,parent:File,name:Seq<u8>,mode:RenameMode,out:Outcome) -> bool {
    &&& stable(start,end)
    &&& exists|seen:Lookup<bool,Error>,checked:K| #[trigger] destination(start,&checked,parent,name,seen) &&
        match publication::authorized(mode,seen) {
            Err(e) => *end==checked && out==Err(e),
            Ok(()) => exists|moved:K,r:Ack| #[trigger] renamed(&checked,&moved,src,parent,name,mode,r) &&
                match r {
                    Err(e) => moved==*end && out==Err(PublicationUnknown(e)),
                    Ok(()) => match out {
                        Ok(()) => synced(&moved,end,parent,Ok(())),
                        Err(PublishedDurabilityUnknown(e)) => synced(&moved,end,parent,Err(e)),
                        _ => false,
                    },
                },
        }
}

// This interval starts with the destination lookup. It excludes arbitrary
// editor activity and ends before either descriptor is closed.
pub(crate) open spec fn observations(start:lending::History,end:lending::History,parent:File,world:ArtifactState) -> bool {
    let i = start.len() as int + 1;
    if i >= end.len() || !(end[i].0 is Rename) {
        world is Uninstalled
    } else if end[i].1 != Reply::Done {
        true
    } else if end.last() == (kernel::sync_call(HOST,slot(&parent)),Reply::Done) {
        world is Durable
    } else {
        !(world is Uninstalled)
    }
}

pub(crate) proof fn publication_knowledge<K:PathIo>(start:&K,end:&K,src:Seq<u8>,parent:File,name:Seq<u8>,
    mode:RenameMode,out:Outcome,world:ArtifactState)
    requires installed_at(start,end,src,parent,name,mode,out),
    ensures publication::permits(out,world) == observations(start.history(),end.history(),parent,world),
        start.history().len()+1 < end.history().len() ==>
            end.history()[start.history().len() as int+1].0 == kernel::rename_call(HOST,-100i32,src,slot(&parent),name,
                if mode is Create { Some(1u32) } else { None }),
{
    let i = start.history().len() as int + 1;
    if i < end.history().len() {
        assert(end.history()[i].0 is Rename);
        if end.history()[i].1 == Reply::Done {
            assert(end.history().last().0 == kernel::sync_call(HOST,slot(&parent)));
        }
    }
}

#[verifier::opaque]
pub(crate) open spec fn parent_scope<K:PathIo>(start:&K,end:&K,src:Seq<u8>,dest:Destination,mode:RenameMode,file:File,out:Outcome) -> bool {
    &&& retains(start,end) && lending::retains(start,end,slot(&file))
    &&& match out {
        Err(NotPublished(Io(OpenDestinationDirectory,e))) => acquired(start,end,dest.0,true,Err(e)),
        _ => exists|opened:K,parent:File,done:K|
            #[trigger] acquired(start,&opened,dest.0,true,Ok(parent))
            && slot(&file)!=slot(&parent) && description(&file)!=description(&parent)
            && #[trigger] installed_at(&opened,&done,src,parent,dest.1,mode,out)
            && lending::retains(&opened,&done,slot(&parent)) && closed(&done,end,parent),
    }
}

pub(crate) open spec fn prepared<K:PathIo>(start:&K,end:&K,src:Seq<u8>,dest:Destination,mode:RenameMode,file:File,entry:Entry,out:Outcome) -> bool {
    &&& retains(start,end) && lending::retains(start,end,slot(&file))
    &&& editor_result(out)==Some(Ok(())) && unused((),out) is None
    &&& exists|wrote:K,r:Ack| #[trigger] synced(start,&wrote,file,r) && match r {
        Err(e) => wrote==*end && out==Err(NotPublished(Io(SyncStagedFile,e))),
        Ok(()) => exists|checked:K,seen:Lookup<Entry,Error>| #[trigger] rechecked(&wrote,&checked,src,seen)
            && match publication::staged_ok(entry,seen) {
                Err(e) => checked==*end && out==Err(e),
                Ok(()) => parent_scope(&checked,end,src,dest,mode,file,out),
            },
    }
}

pub(crate) open spec fn unused<C>(editor:C,out:Outcome) -> Option<C> {
    match out {
        Err(NotPublished(Io(OpenStagedFile,_))) | Err(NotPublished(Io(InspectStagedFile,_)))
        | Err(NotPublished(InvalidStaged)) => Some(editor),
        _ => None,
    }
}

// The callback report fixes whether admission failed, the callback failed,
// or all later operations are justified by a returning successful editor.
#[verifier::prophetic]
pub(crate) open spec fn file_scope<C:Editor>(start:&C::Io,end:&C::Io,src:Seq<u8>,dest:Destination,mode:RenameMode,
    file:File,editor:C,out:Outcome,unused:Option<C>) -> bool {
    &&& retains(start,end) && lending::retains(start,end,slot(&file))
    &&& exists|at:C::Io,read:Status| #[trigger] inspected(start,&at,file,read) && match read {
        Err(error) => at==*end && unused==Some(editor) && out==Err(NotPublished(Io(InspectStagedFile,error))),
        Ok(entry) if !entry.regular || entry.links!=1 =>
            at==*end && unused==Some(editor) && out==Err(NotPublished(InvalidStaged)),
        Ok(entry) => unused is None && describes(current_slots(&at),slot(&file),entry.version.identity) &&
            exists|edited:C::Io,reply:Result<Ack,Error>|
                #[trigger] lending::edit_observed(HOST,at.history(),current_slots(&at),&edited,key(&file),entry.version.size,editor,reply)
                && retains(&at,&edited) && retains(&edited,end) && match reply {
                    Err(e) => edited==*end && out==Err(NotPublished(Io(PrepareArtifact,e))),
                    Ok(Err(e)) => edited==*end && out==Err(NotPublished(Io(EditArtifact,e))),
                    Ok(Ok(())) => prepared(&edited,end,src,dest,mode,file,entry,out),
                },
    }
}

#[verifier::prophetic]
#[verifier::opaque]
pub(crate) open spec fn published<C:Editor>(start:&C::Io,end:&C::Io,src:Seq<u8>,dest:Destination,mode:RenameMode,
    editor:C,out:Outcome) -> bool {
    let unused = unused(editor,out);
    &&& retains(start,end)
    &&& exists|opened:C::Io,r:Open| #[trigger] acquired(start,&opened,src,false,r) && match r {
        Err(e) => opened==*end && unused==Some(editor) && out==Err(NotPublished(Io(OpenStagedFile,e))),
        Ok(file) => exists|done:C::Io| #[trigger] file_scope(&opened,&done,src,dest,mode,file,editor,out,unused)
            && closed(&done,end,file),
    }
}

pub(crate) fn inspect_file<K:PathIo>(actor:&mut K,file:&File) -> (r:Status)
    ensures inspected(old(actor),final(actor),*file,r),
{
    os(fs::status_installed(actor,StatusSource::Descriptor(file)))
}

pub(crate) fn recheck_stage<K:PathIo>(actor:&mut K,path:&[u8]) -> (r:Lookup<Entry,Error>)
    requires !path@.contains(0u8),
    ensures rechecked(old(actor),final(actor),path@,r),
{
    lookup(fs::status_installed(actor,StatusSource::Path(None,path,false)))
}

pub(crate) fn check_name<K:PathIo>(actor:&mut K,parent:&File,name:&[u8]) -> (r:Lookup<bool,Error>)
    requires !name@.contains(0u8),
    ensures destination(old(actor),final(actor),*parent,name@,r),
{
    lookup(fs::status_installed(actor,StatusSource::Path(Some(parent),name,false)).map(Entry::is_regular))
}

pub(crate) fn sync_file<K:PathIo>(actor:&mut K,file:&File) -> (r:Ack)
    ensures synced(old(actor),final(actor),*file,r),
{
    fs::project(fs::sync_installed(actor,file))
}

pub(crate) fn rename_file<K:PathIo>(actor:&mut K,src:&[u8],parent:&File,name:&[u8],exclusive:bool) -> (r:Ack)
    requires !src@.contains(0u8), !name@.contains(0u8),
    ensures renamed(old(actor),final(actor),src@,*parent,name@,if exclusive { RenameMode::Create } else { RenameMode::Replace },r),
{
    os(fs::rename_installed(actor,src,parent,name,exclusive))
}

pub(crate) proof fn stable_chain<K:PathIo>(start:&K,mid:&K,end:&K)
    requires stable(start,mid), stable(mid,end),
    ensures stable(start,end),
{
    kernel::retain(start,mid,end);
}

pub(crate) proof fn directory_loan<K:PathIo>(start:&K,opened:&K,path:Seq<u8>,file:&File,answer:Open)
    requires acquired(start,opened,path,true,answer),
        borrowed(current_slots(start),slot(file),description(file)),
    ensures lending::retains(start,opened,slot(file)), answer matches Ok(parent) ==>
        slot(file)!=slot(&parent) && description(file)!=description(&parent),
{
    if let Ok(parent) = answer {
        kernel::new_open_is_distinct(current_slots(start),current_slots(opened),kernel::directory(HOST,path),
            slot(&parent),slot(file),description(file));
    }
}

pub(crate) proof fn retire_parent<K:PathIo>(start:&K,at:&K,done:&K,end:&K,file:&File,parent:&File,
    src:Seq<u8>,dest:Destination,mode:RenameMode,report:Outcome)
    requires lending::retains(start,at,slot(file)), acquired(start,at,dest.0,true,Ok(*parent)),
        installed_at(at,done,src,*parent,dest.1,mode,report),
        slot(file)!=slot(parent), description(file)!=description(parent), closed(done,end,*parent),
    ensures parent_scope(start,end,src,dest,mode,*file,report), retains(start,end), lending::retains(start,end,slot(file)),
{
    reveal(parent_scope);
    kernel::retain(start,at,done);
    kernel::retain(start,done,end);
    lending::retain_loan(start,at,done,slot(file));
    assert(lending::retains(done,end,slot(file)));
    lending::retain_loan(start,done,end,slot(file));
    assert(lending::retains(at,done,slot(parent)));
    assert(!(report matches Err(NotPublished(Io(OpenDestinationDirectory,_)))));

}

// An invocation remains observable after file and directory retirement.
pub(crate) proof fn archive<C:Editor>(first:&C::Io,last:&C::Io,editor:C,answer:Option<Ack>)
    requires retains(first,last), crate::public_publication::edited(first,editor,answer),
    ensures crate::public_publication::edited(last,editor,answer),
{
    if let Some(r) = answer {
        let (file,v) = choose|file:kernel::File,v:crate::file_identity::Version| lending::invocation(first,editor,file,v,r);
        let (abi,start,end,at) = choose|abi:kernel::Abi,start:lending::History,end:C::Io,at:C::Io|
            #[trigger] lending::edit_at(abi,start,&end,file,v.size,editor,&at,Ok(r))
            && retains(&end,first) && retains(&at,first)
            && describes(current_slots(&at),file.descriptor,v.identity);
        kernel::retain(&end,first,last);
        kernel::retain(&at,first,last);
        assert(lending::invocation(last,editor,file,v,r));
    }
}

}
