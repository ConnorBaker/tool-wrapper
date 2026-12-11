//! The physical slot and DIR identity shared by the pinned directory adapters.

use crate::inheritance::{Descriptor, DescriptorTable};
use crate::native_direct_output::close_call;
use crate::native_directory_stat;
use crate::native_dirstream::{self, Bindings, RootLookup, release};
use crate::native_fcntl::Target;
use crate::native_fdopendir::{self, Context, Directory};
use crate::native_readdir::{Reader, Record, ScanState};
use crate::native_unlink::Entries;
use vstd::prelude::*;

verus! {

pub(super) struct Slot {
    pub descriptor: Descriptor,
    pub directory: Option<nat>,
}

pub(super) type Slots = Map<u32, Slot>;
pub(super) type Allocations = Map<usize, i32>;

pub(super) open spec fn has_slot(slots: Slots, fd: i32) -> bool {
    fd>=0 && slots.contains_key(fd as u32)
}

pub(super) open spec fn descriptors(slots: Slots) -> DescriptorTable {
    Map::new(slots.dom(), |fd:u32| slots[fd].descriptor)
}

pub(super) open spec fn bindings(slots: Slots) -> Bindings {
    let directory_slots = slots.dom().filter(|fd:u32| fd <= i32::MAX as u32
        && slots[fd].directory is Some);
    Map::new(directory_slots.map(|fd:u32| fd as i32), |fd:i32| slots[fd as u32].directory.unwrap())
}

pub(super) proof fn binding_domain(slots:Slots, fd:i32)
    ensures bindings(slots).contains_key(fd) ==
        (has_slot(slots,fd) && slots[fd as u32].directory is Some),
{
    let keys = slots.dom().filter(|s:u32| s <= i32::MAX as u32 && slots[s].directory is Some);
    if bindings(slots).contains_key(fd) {
        let s = choose|s:u32| keys.contains(s) && s as i32 == fd;
        assert(fd >= 0 && s == fd as u32);
    } else if has_slot(slots,fd) && slots[fd as u32].directory is Some {
        assert(keys.contains(fd as u32) && (fd as u32) as i32 == fd);
    }
}

pub(super) open spec fn marked(slots: Slots, fd: i32, raw: i64) -> Slots {
    with_cloexec(slots,fd,true,raw)
}

pub(super) open spec fn with_cloexec(slots: Slots, fd: i32, close: bool, raw: i64) -> Slots {
    let at = fd as u32;
    if raw == 0 {
        slots.insert(at, Slot { descriptor: Descriptor { close_on_exec: close, ..slots[at].descriptor },
            ..slots[at] })
    } else { slots }
}

pub(super) open spec fn fresh_allocations(
    before: Allocations, after: Allocations, fd: i32, key: usize,
) -> bool {
    key != 0 && !before.contains_key(key) && after == before.insert(key, fd)
}

pub(super) trait Physical: crate::native_commit::Observations {
    type Frame;
    spec fn frame(&self) -> Self::Frame;
    spec fn returning_context(&self) -> bool;
    spec fn slots(&self) -> Slots;
    spec fn allocations(&self) -> Allocations;

    proof fn slots_at_current_cut(&self)
        ensures self.slots() == crate::native_commit::current_slots(self);
}

pub(super) open spec fn opened(
    before: Slots, after: Slots, entries: Entries,
    parent: Option<i32>, path: Seq<u8>, root: RootLookup, reply: Result<i32,i32>,
) -> bool {
    match reply {
        Err(_) => after == before,
        Ok(fd) => match native_dirstream::addressed(bindings(before), parent, path, root) {
            Some(key) => {
                &&& 0 <= fd && !before.contains_key(fd as u32)
                &&& entries.contains_key(key)
                &&& after[fd as u32].descriptor.close_on_exec
                &&& after[fd as u32].directory == Some(entries[key])
                &&& forall|other:u32| #[trigger] before.contains_key(other) ==>
                    before[other].descriptor.description != after[fd as u32].descriptor.description
                &&& after == before.insert(fd as u32,after[fd as u32])
            },
            None => false,
        },
    }
}

pub(super) proof fn project_open(
    before: Slots, after: Slots, entries: Entries, parent: Option<i32>, path: Seq<u8>,
    root: RootLookup, reply: Result<i32,i32>,
)
    requires opened(before,after,entries,parent,path,root,reply),
    ensures native_dirstream::open_effect(bindings(before),bindings(after),entries,parent,path,root,reply),
{
    if let Ok(fd) = reply {
        let key = native_dirstream::addressed(bindings(before),parent,path,root).unwrap();
        assert forall|i:i32| bindings(after).contains_key(i) == bindings(before).insert(fd,entries[key]).contains_key(i) by {
            binding_domain(before,i);
            binding_domain(after,i);
            if i>=0 && i as u32 == fd as u32 { assert(i==fd); }
        }
        assert(bindings(after) =~= bindings(before).insert(fd,entries[key])) by {
            assert forall|i:i32| bindings(after).contains_key(i) implies
                bindings(after)[i]==bindings(before).insert(fd,entries[key])[i] by {
                if i as u32 == fd as u32 { assert(i==fd); }
            }
        }
    }
}

pub(super) proof fn project_close(slots: Slots, fd: i32)
    requires fd>=0,
    ensures bindings(slots.remove(fd as u32)) == bindings(slots).remove(fd),
        descriptors(slots.remove(fd as u32)) == descriptors(slots).remove(fd as u32),
{
    let after = slots.remove(fd as u32);
    assert(bindings(after) =~= bindings(slots).remove(fd)) by {
        assert forall|i:i32| bindings(after).contains_key(i) == bindings(slots).remove(fd).contains_key(i) by {
            binding_domain(slots,i);
            binding_domain(after,i);
            if i>=0 && i as u32 == fd as u32 { assert(i==fd); }
        }
    }
    assert(descriptors(after) =~= descriptors(slots).remove(fd as u32));
}

pub(super) struct NativeDirectory<S> {
    fd: i32,
    scan: S,
    was: Ghost<Slot>,
}

impl<S: ScanState> NativeDirectory<S> {
    pub(super) closed spec fn descriptor(&self) -> i32 { self.fd }
    pub(super) closed spec fn cursor(&self) -> S { self.scan }
    pub(super) closed spec fn original(&self) -> Slot { self.was@ }

    pub(super) open spec fn live(&self, slots: Slots, allocations: Allocations, target:Target) -> bool {
        let fd = self.descriptor();
        let scan = self.cursor();
        let slot = self.original();
        &&& fd == scan.descriptor() && scan.libc() == target
        &&& scan.key() != 0 && allocations.contains_pair(scan.key(),fd)
        &&& has_slot(slots,fd) && slots[fd as u32] == slot
        &&& slot.directory is Some && slot.descriptor.close_on_exec
    }

    pub(super) open spec fn handle(&self) -> usize { self.cursor().key() }
    pub(super) open spec fn object(&self) -> nat { self.original().directory.unwrap() }
    pub(super) fn number(&self) -> (fd:i32) ensures fd == self.descriptor() { self.fd }
}

impl<S: Reader> NativeDirectory<S> {
    pub(super) fn read(&mut self) -> (r: Option<Record>)
        requires crate::native_readdir::valid(old(self).cursor()),
        ensures crate::native_readdir::result(old(self).cursor(),final(self).cursor(),r),
            final(self).descriptor() == old(self).descriptor(), final(self).original() == old(self).original(),
            final(self).handle() == old(self).handle(),
    {
        crate::native_readdir::read(&mut self.scan)
    }
}

pub(super) open spec fn sample<S: Reader>(before:S, after:S, row:Option<Record>)->bool {
    exists|reset:S| #[trigger] crate::native_readdir::result(reset,after,row) &&
        crate::native_readdir::same_stream(before,reset) &&
        crate::native_readdir::same_buffer(before,reset) && reset.error()==0
}

// The finite-rank premise concerns the actual stream. It applies only to
// positive records obtained from the buffered index or the next kernel
// batch, with the same descriptor and DIR allocation.
pub(super) trait Finite:Reader {
    spec fn remaining(&self)->nat;
    proof fn next_record(&self,after:&Self,row:Record)
        requires sample(*self,*after,Some(row)),
        ensures after.remaining()<self.remaining();
}

pub(super) proof fn name_bytes<S:Reader>(before:S, after:S, row:Record)
    requires sample(before,after,Some(row)), crate::native_readdir::valid(before),
    ensures row.name@.len()>0 && !row.name@.contains(0u8) && !row.name@.contains(b'/'),
{

}

fn sample_row<S:Reader>(scan:&mut S)->(r:Option<Record>)
    requires crate::native_readdir::valid(*old(scan)),
    ensures sample(*old(scan),*final(scan),r),
        crate::native_readdir::valid(*final(scan)),
        final(scan).descriptor()==old(scan).descriptor(), final(scan).libc()==old(scan).libc(),
        final(scan).key()==old(scan).key(),
{
    include!(concat!(env!("NATIVE_DIRSTREAM"), "/read-with-reset.rs"))
}

impl<S:Finite> NativeDirectory<S> {
    pub(super) fn read_scoped(&mut self)->(r:(Option<Record>,i32))
        requires crate::native_readdir::valid(old(self).cursor()),
        ensures sample(old(self).cursor(),final(self).cursor(),r.0),
            final(self).descriptor()==old(self).descriptor(), final(self).original()==old(self).original(),
            final(self).handle()==old(self).handle(), final(self).cursor().libc()==old(self).cursor().libc(),
            final(self).cursor().descriptor()==old(self).cursor().descriptor(),
            crate::native_readdir::valid(final(self).cursor()), r.1==final(self).cursor().error(),
            r.0 is Some ==> final(self).cursor().remaining()<old(self).cursor().remaining(),
    {
        let ghost initial=self.scan;
        let row=sample_row(&mut self.scan);
        proof { if row is Some {initial.next_record(&self.scan,row.unwrap());} }
        let errno=self.scan.errno();
        (row,errno)
    }
}

pub(super) struct Admission<S,F> {
    pub sampled: Result<S,i32>,
    pub observed: Context<F>,
    pub cut: int,
    pub metadata: Seq<native_directory_stat::Call>,
    pub after_admission: Seq<release::Event>,
    pub raw_close: Option<i64>,
}

pub(super) fn fdreaddir<K:Directory+release::Streams>(io:&mut K,target:Target,fd:i32)
    -> (r:(Result<NativeDirectory<K::Stream>,i32>,Ghost<Admission<K::Stream,K::FrameShape>>))
    requires old(io).returning_context(), has_slot(old(io).slots(),fd),
        old(io).slots()[fd as u32].directory is Some, old(io).slots()[fd as u32].descriptor.close_on_exec,
    ensures
        crate::native_commit::retains(old(io),final(io)),
        final(io).frame() == old(io).frame(), final(io).returning_context(),
        r.1@.cut == final(io).history().len() - (if r.0 is Err { 1int } else { 0int }),
        native_fdopendir::sampled_admission(target,fd,(old(io).context(),old(io).slots()),
            (r.1@.observed,final(io).slots_at(r.1@.cut)),
            r.1@.metadata.skip(old(io).metadata().len() as int),r.1@.sampled),
        match r.0 {
            Ok(dir) => {
                &&& r.1@.raw_close is None && r.1@.sampled == Ok(dir.cursor())
                &&& dir.descriptor() == fd && dir.live(final(io).slots(),final(io).allocations(),target)
                &&& crate::native_readdir::valid(dir.cursor())
                &&& dir.cursor().cursor() == (crate::native_readdir::Cursor{offset:0,size:0,tell:0})
                &&& fresh_allocations(old(io).allocations(),final(io).allocations(),fd,dir.handle())
                &&& final(io).slots() == old(io).slots()
                &&& final(io).events() == r.1@.after_admission
            },
            Err(error) => {
                &&& r.1@.sampled == Err(error)
                &&& r.1@.raw_close matches Some(raw)
                &&& -4095<=raw<=0
                &&& final(io).slots() == old(io).slots().remove(fd as u32)
                &&& final(io).allocations() == old(io).allocations()
                &&& final(io).events() == r.1@.after_admission.push(release::Event::Close(close_call(target.abi(),fd),raw))
            },
        },
{
    proof { native_fdopendir::physical_view(io); }
    let ghost expected = old(io).slots()[fd as u32];
    let into_raw_fd = |fd:i32| -> (out:i32) ensures out==fd { fd };
    include!(concat!(env!("NATIVE_DIRSTREAM"),"/fdreaddir.rs"))
}

pub(super) fn retire<K:release::Streams,S:ScanState>(
    io:&mut K,target:Target,dir:NativeDirectory<S>,
) -> (r:release::Report)
    requires old(io).returning_context(), dir.live(old(io).slots(),old(io).allocations(),target),
    ensures crate::native_commit::retains(old(io),final(io)),
        final(io).frame() == old(io).frame(), final(io).returning_context(),
        final(io).slots() == old(io).slots().remove(dir.descriptor() as u32),
        final(io).allocations() == old(io).allocations().remove(dir.handle()),
        final(io).events() == old(io).events()+release::release_order(target,dir.handle(),dir.descriptor(),r.raw),
        -4095 <= r.raw <= 0, r.status == release::status(target,r.raw),
        r.destructor == match r.status {
            Ok(()) => release::Destructor::Returned,
            Err(e) if e == native_dirstream::EINTR => release::Destructor::Returned,
            Err(e) => release::Destructor::Panicking(e),
        },
{
    let key=dir.scan.handle();
    release::drop_directory(io,target,key)
}

} // verus!
