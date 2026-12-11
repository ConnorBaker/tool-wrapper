//! The GNU getcwd parent handoff and its returning directory scan.

use crate::native_metadata::Stat;
use vstd::prelude::*;

macro_rules! pinned {
    ($part:literal) => {
        include!(concat!(env!("PUBLIC_FILES"), "/ancestor-", $part, ".rs"))
    };
}

verus! {

pub(super) type Identity = (u64,u64);

pub(in crate::public_files) struct Entry {
    pub(in crate::public_files) ino: u64,
    pub(in crate::public_files) name: Vec<u8>,
}

type Bytes = Seq<u8>;

pub(crate) enum Event {
    Sample(Bytes, Result<Stat,i32>),
    Open(i32, Bytes, u32, Result<i32,i32>),
    Status(i32, Result<Stat,i32>),
    Adopt(i32, Result<(),i32>),
    CloseStream(i32, Result<(),i32>),
    CloseRaw(i32),
    Read(i32, Result<Option<(u64,Bytes)>,i32>),
    Rewind(i32,i32),
    Inspect(i32, Bytes, u32, Result<Stat,i32>),
}

pub(in crate::public_files) open spec fn row(r: Result<Option<Entry>,i32>) -> Result<Option<(u64,Bytes)>,i32> {
    match r { Ok(Some(d)) => Ok(Some((d.ino,d.name@))), Ok(None) => Ok(None), Err(err) => Err(err) }
}

pub(in crate::public_files) open spec fn filename(name: Bytes) -> bool {
    name.len() > 0 && !name.contains(0) && !name.contains(b'/')
}

pub(super) open spec fn pseudo(name: Bytes) -> bool {
    name[0] == b'.' && (name.len() == 1 || (name.len() == 2 && name[1] == b'.'))
}

spec fn plausible(entry: Entry, child: Identity, filtered: bool, mount: bool) -> bool {
    !pseudo(entry.name@) && (!filtered || entry.ino == child.1 || mount)
}

pub(super) open spec fn directory_entry(st: Stat, child: Identity) -> bool {
    st.mode & 0xf000u32 == 0x4000u32 && (st.dev,st.ino) == child
}

pub(super) open spec fn selected(event: Event, fd: i32, child: Identity) -> Option<Bytes> {
    match event {
        Event::Inspect(observed,name,flags,Ok(st)) if observed == fd && flags == 256 &&
            directory_entry(st,child) => Some(name),
        _ => None,
    }
}

pub(in crate::public_files) trait Native {
    spec fn live(&self) -> Set<i32>;
    spec fn events(&self) -> Seq<Event>;
    spec fn reads_left(&self) -> nat;
    // A returning walk observes finitely many successful parent opens.
    // Reads have their own bound because readdir can repeat or rewind.
    spec fn parents_left(&self) -> nat;

    fn lstat(&mut self, name: &[u8]) -> (r: Result<Stat,i32>)
        requires name@ == seq![b'.'] || name@ == seq![b'/'],
        ensures final(self).live() == old(self).live(),
            final(self).parents_left() == old(self).parents_left(),
            final(self).events() == old(self).events().push(Event::Sample(name@,r));


    fn openat(&mut self, base: i32, name: &[u8], flags: u32) -> (r: Result<i32,i32>)
        requires base == -100 || old(self).live().contains(base), name@ == b".."@, flags == 0,
        ensures final(self).events() == old(self).events().push(Event::Open(base,name@,flags,r)),
            final(self).parents_left() <= old(self).parents_left(),
            r is Ok ==> final(self).parents_left() < old(self).parents_left(),
            match r {
                Ok(fd) => fd >= 0 && !old(self).live().contains(fd)
                    && final(self).live() == old(self).live().insert(fd),
                Err(_) => final(self).live() == old(self).live(),
            };

    fn fstat(&mut self, fd: i32) -> (r: Result<Stat,i32>)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live(),
            final(self).parents_left() == old(self).parents_left(),
            final(self).events() == old(self).events().push(Event::Status(fd,r));

    fn fdopendir(&mut self, fd: i32) -> (r: Result<(),i32>)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live(),
            final(self).parents_left() == old(self).parents_left(),
            final(self).events() == old(self).events().push(Event::Adopt(fd,r));

    fn closedir(&mut self, fd: i32) -> (r: Result<(),i32>)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live().remove(fd),
            final(self).parents_left() == old(self).parents_left(),
            final(self).events() == old(self).events().push(Event::CloseStream(fd,r));

    fn close_raw(&mut self, fd: i32)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live().remove(fd),
            final(self).parents_left() == old(self).parents_left(),
            final(self).events() == old(self).events().push(Event::CloseRaw(fd));

    fn readdir(&mut self, fd: i32, initial_errno: i32) -> (r: Result<Option<Entry>,i32>)
        requires old(self).live().contains(fd), initial_errno >= 0,
        ensures final(self).live() == old(self).live(),
            final(self).parents_left() == old(self).parents_left(),
            final(self).events() == old(self).events().push(Event::Read(fd,row(r))),
            final(self).reads_left() < old(self).reads_left(),
            r matches Ok(Some(d)) ==> filename(d.name@),
            r matches Err(e) ==> e > 0, r == Ok(None) ==> initial_errno == 0;

    fn rewind(&mut self, fd: i32) -> (errno: i32)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live(),
            final(self).parents_left() == old(self).parents_left(),
            errno >= 0, final(self).events() == old(self).events().push(Event::Rewind(fd,errno)),
            final(self).reads_left() == old(self).reads_left();

    fn fstatat(&mut self, fd: i32, name: &[u8], flags: u32) -> (r: Result<Stat,i32>)
        requires old(self).live().contains(fd), filename(name@), flags == 256,
        ensures final(self).live() == old(self).live(),
            final(self).parents_left() == old(self).parents_left(),
            final(self).events() == old(self).events().push(Event::Inspect(fd,name@,flags,r)),
            final(self).reads_left() == old(self).reads_left();
}

fn dot(name: &[u8]) -> (r: bool)
    requires filename(name@),
    ensures r == pseudo(name@),
{
    pinned!("dot")
}

fn matches_directory(st: Stat, child: Identity) -> (r: bool)
    ensures r == directory_entry(st,child),
{
    pinned!("matches")
}

fn probe<K:Native>(io:&mut K, fd:i32, d:&Entry, child:Identity, filter:bool, mount:bool) -> (r: bool)
    requires old(io).live().contains(fd), filename(d.name@),
    ensures final(io).live() == old(io).live(), final(io).parents_left() == old(io).parents_left(),
        final(io).reads_left() == old(io).reads_left(),
        if plausible(*d,child,filter,mount) {
            final(io).events().drop_last() =~= old(io).events() &&
            final(io).events().len() == old(io).events().len() + 1 &&
            (final(io).events().last() matches Event::Inspect(slot,name,flags,observed) &&
                slot == fd && name == d.name@ && flags == 256 &&
                r == (observed matches Ok(st) && directory_entry(st,child)))
        } else { final(io).events() == old(io).events() && !r },
{
    pinned!("probe")
}

spec fn stationary(events: Seq<Event>, start:int, fd:i32, child:Identity) -> bool {
    &&& 0 <= start <= events.len()
    &&& forall|i:int| start <= i < events.len() ==> selected(#[trigger] events[i],fd,child) is None
}

proof fn extend_scan(before:Seq<Event>, after:Seq<Event>, start:int, fd:i32, child:Identity)
    requires stationary(before,start,fd,child),
        before.is_prefix_of(after),
        forall|i:int| before.len() <= i < after.len() ==> selected(#[trigger] after[i],fd,child) is None,
    ensures stationary(after,start,fd,child),
{
    assert forall|i:int| start <= i < after.len() implies selected(#[trigger] after[i],fd,child) is None by {
        if i < before.len() { assert(after[i] == before[i]); }
    }
}

spec fn rewind_for(event:Event, fd:i32) -> bool {
    event matches Event::Rewind(slot,_) && slot == fd
}

spec fn rewound(events:Seq<Event>, start:int, fd:i32) -> bool {
    exists|i:int| 0 <= i && start <= i < events.len() && rewind_for(#[trigger] events[i],fd)
}

proof fn keep_rewind(before:Seq<Event>, after:Seq<Event>, start:int, fd:i32)
    requires rewound(before,start,fd), before.is_prefix_of(after),
    ensures rewound(after,start,fd),
{
    let i = choose|i:int| 0 <= i && start <= i < before.len() && rewind_for(#[trigger] before[i],fd);
    assert(after[i] == before[i]);
}

fn scan<K:Native>(io:&mut K, fd:i32, child:Identity, parent:Identity) -> (r: Result<Vec<u8>,i32>)
    requires old(io).live().contains(fd),
    ensures final(io).live() == old(io).live(),
        final(io).parents_left() == old(io).parents_left(),
        old(io).events().is_prefix_of(final(io).events()),
        match r {
            Ok(name) => filename(name@) && !pseudo(name@) &&
                stationary(final(io).events().drop_last(),old(io).events().len() as int,fd,child) &&
                selected(final(io).events().last(),fd,child) == Some(name@),
            Err(errno) => stationary(final(io).events(),old(io).events().len() as int,fd,child) &&
                (final(io).events().last() == Event::Read(fd,Err(errno)) ||
                    (errno == 2 && final(io).events().last() == Event::Read(fd,Ok(None)) &&
                        rewound(final(io).events(),old(io).events().len() as int,fd))),
        },
{
    let mount = pinned!("mount");
    let mut filter = true;
    let ghost start = old(io).events().len() as int;
    loop
        invariant io.live() == old(io).live(), old(io).live().contains(fd),
            io.parents_left() == old(io).parents_left(),
            start == old(io).events().len(), stationary(io.events(),start,fd,child),
            old(io).events().is_prefix_of(io.events()), !filter ==> rewound(io.events(),start,fd),
        decreases io.reads_left(),
    {
        let ghost before_read = io.events();
        let r = pinned!("read");
        assert(io.events().drop_last() =~= before_read);
        assert(before_read.is_prefix_of(io.events()));
        proof { extend_scan(before_read,io.events(),start,fd,child); }
        if !filter { proof { keep_rewind(before_read,io.events(),start,fd); } }
        let r = if pinned!("retry") {
            let ghost before_rewind = io.events();
            let retry = pinned!("rewind");
            let ghost after = io.events();
            assert(after.drop_last().drop_last() =~= before_rewind);
            assert(before_rewind.is_prefix_of(after));
            assert(after[before_rewind.len() as int] matches Event::Rewind(slot,_) && slot == fd);
            assert(rewound(after,start,fd));
            proof { extend_scan(before_rewind,after,start,fd,child); }
            retry
        } else { r };
        let d = match r {
            Ok(Some(d)) => d,
            Ok(None) => return Err(pinned!("end")),
            Err(errno) => return Err(errno),
        };
        let ghost before_probe = io.events();
        if probe(io,fd,&d,child,filter,mount) { return Ok(d.name); }
        assert(before_probe.is_prefix_of(io.events()));
        proof { extend_scan(before_probe,io.events(),start,fd,child); }
        if !filter { proof { keep_rewind(before_probe,io.events(),start,fd); } }
    }
}

pub(super) struct Owned {
    pub(super) raw: Option<i32>,
    pub(super) stream: Option<i32>,
}

pub(super) open spec fn slots(owned: Owned) -> Set<i32> {
    (if let Some(fd) = owned.raw { set![fd] } else { Set::empty() }) +
        (if let Some(fd) = owned.stream { set![fd] } else { Set::empty() })
}

pub(super) open spec fn owned_valid(owned: Owned, live: Set<i32>) -> bool {
    slots(owned).subset_of(live) &&
        (owned.raw is Some && owned.stream is Some ==> owned.raw != owned.stream)
}

pub(super) fn lose<K:Native>(io:&mut K, owner:&mut Owned, error:i32) -> (r: i32)
    requires owned_valid(*old(owner),old(io).live()),
    ensures r == error, final(owner).raw is None, final(owner).stream is None,
        final(io).live() == old(io).live() - slots(*old(owner)),
        final(io).parents_left() == old(io).parents_left(),
        old(io).events().is_prefix_of(final(io).events()),
{
    pinned!("lose")
}

spec fn opened_parent(event:Event,base:i32,fd:i32) -> bool {
    event == Event::Open(base,seq![b'.',b'.'],0,Ok(fd))
}

pub(super) open spec fn parent_status(event:Event, fd:i32, id:Identity) -> bool {
    event matches Event::Status(slot,Ok(st)) && slot == fd && (st.dev,st.ino) == id
}

spec fn call_error(event:Event,errno:i32) -> bool {
    match event {
        Event::Sample(_,Err(e)) | Event::Open(_,_,_,Err(e)) | Event::Status(_,Err(e)) |
        Event::Adopt(_,Err(e)) | Event::CloseStream(_,Err(e)) | Event::Read(_,Err(e)) => e == errno,
        _ => false,
    }
}

spec fn reports_error(event:Event, errno:i32, capacity:usize, used:nat) -> bool {
    call_error(event,errno) || match event {
        Event::Read(_,Ok(None)) => errno == 2,
        Event::Inspect(_,name,256,Ok(_)) => errno == 34 && capacity <= used + name.len(),
        _ => false,
    }
}

spec fn failed(events:Seq<Event>, start:int, errno:i32, capacity:usize, used:nat) -> bool {
    exists|i:int| 0 <= i && start <= i < events.len() &&
        reports_error(#[trigger] events[i],errno,capacity,used)
}

proof fn carry_error(
    before:Seq<Event>, after:Seq<Event>, start:int, errno:i32, capacity:usize, used:nat,
)
    requires before.is_prefix_of(after), failed(before,start,errno,capacity,used),
    ensures failed(after,start,errno,capacity,used),
{
    let i = choose|i:int| 0 <= i && start <= i < before.len() &&
        reports_error(#[trigger] before[i],errno,capacity,used);
    assert(after[i] == before[i]);
}

fn prepare<K:Native>(io:&mut K, owner:&mut Owned) -> (r: Result<(i32,Identity),i32>)
    requires old(owner).raw is None, owned_valid(*old(owner),old(io).live()),
    ensures owned_valid(*final(owner),final(io).live()),
        final(io).live() - slots(*final(owner)) == old(io).live() - slots(*old(owner)),
        old(io).events().is_prefix_of(final(io).events()),
        r is Ok ==> final(io).parents_left() < old(io).parents_left(),
        final(io).events().len() > old(io).events().len(),
        r matches Err(errno) ==> call_error(final(io).events().last(),errno),
        r matches Ok((fd,id)) ==> final(owner).raw is None && final(owner).stream == Some(fd) &&
            final(io).events().len() >= old(io).events().len() + 3 &&
            opened_parent(final(io).events()[old(io).events().len() as int],
                old(owner).stream.unwrap_or(-100i32),fd) &&
            parent_status(final(io).events()[old(io).events().len() as int + 1],fd,id),
{
    proof {
        reveal_byteslit(b"..");
        assert(b".."@ =~= seq![b'.',b'.']);
    }
    pinned!("prepare")
}

fn prepend(name:&[u8], suffix:&[u8], capacity:usize) -> (r: Result<Vec<u8>,i32>)
    requires suffix.len() <= capacity, capacity >= 512,
    ensures match r {
        Ok(bytes) => bytes@ =~= seq![b'/'] + name@ + suffix@ && bytes.len() <= capacity,
        Err(errno) => errno == 34 && suffix.len() + name.len() >= capacity,
    },
{
    pinned!("prepend")
}

fn ancestor<K:Native>(
    io:&mut K, owner:&mut Owned, child:Identity, suffix:&[u8], capacity:usize,
) -> (r: Result<(Identity,Vec<u8>),i32>)
    requires old(owner).raw is None, owned_valid(*old(owner),old(io).live()),
        suffix.len() <= capacity, capacity >= 512,
    ensures owned_valid(*final(owner),final(io).live()),
        final(io).live() - slots(*final(owner)) == old(io).live() - slots(*old(owner)),
        final(owner).raw is None,
        old(io).events().is_prefix_of(final(io).events()),
        r is Ok ==> final(io).parents_left() < old(io).parents_left() &&
            final(io).events().len() >= old(io).events().len() + 3,
        match r {
            Ok((id,bytes)) => final(owner).stream matches Some(fd) &&
                opened_parent(final(io).events()[old(io).events().len() as int],
                    old(owner).stream.unwrap_or(-100i32),fd) &&
                parent_status(final(io).events()[old(io).events().len() as int + 1],fd,id) &&
                bytes.len() <= capacity &&
                (exists|name: Bytes| filename(name) && !pseudo(name) &&
                    selected(final(io).events().last(),fd,child) == Some(name) &&
                    bytes@ =~= seq![b'/'] + name + suffix@),
            Err(err) => final(owner).stream is None &&
                failed(final(io).events(),old(io).events().len() as int,err,capacity,suffix@.len()),
        },
{
    let r = prepare(io,owner);
    let r = match r {
        Ok((fd,parent)) => {
            let ghost prepared = io.events();
            match scan(io,fd,child,parent) {
                Ok(name) => match prepend(&name,suffix,capacity) {
                    Ok(bytes) => {
                        let ghost at = old(io).events().len() as int + 1;
                        assert(prepared.is_prefix_of(io.events()));
                        assert(io.events()[at] == prepared[at]);
                        assert(io.events()[at-1] == prepared[at-1]);
                        assert(selected(io.events().last(),fd,child) == Some(name@));
                        assert(bytes@ =~= seq![b'/'] + name@ + suffix@);
                        assert(exists|word: Bytes| filename(word) && !pseudo(word) &&
                            selected(io.events().last(),fd,child) == Some(word) &&
                            bytes@ =~= seq![b'/'] + word + suffix@);
                        return Ok((parent,bytes));
                    },
                    Err(errno) => {
                        let ghost last = io.events().last();
                        assert(selected(last,fd,child) == Some(name@));
                        assert(reports_error(last,errno,capacity,suffix@.len()));
                        errno
                    },
                },
                Err(errno) => {
                    assert(reports_error(io.events().last(),errno,capacity,suffix@.len()));
                    errno
                },
            }
        },
        Err(errno) => errno,
    };
    let ghost before = io.events();
    let ghost start = old(io).events().len() as int;
    assert(reports_error(before[before.len() as int - 1],r,capacity,suffix@.len()));
    assert(failed(before,start,r,capacity,suffix@.len()));
    let errno = lose(io,owner,r);
    proof { carry_error(before,io.events(),start,errno,capacity,suffix@.len()); }
    Err(errno)
}

pub(crate) struct Hop {
    child: Identity,
    parent: Identity,
    fd: i32,
    name: Bytes,
    status: int,
    picked: int,
}

#[verifier::opaque]
spec fn hop_at(events:Seq<Event>,hops:Seq<Hop>,start:Identity,root:Identity,i:int) -> bool {
    let h = hops[i];
    &&& h.child == (if i == 0 { start } else { hops[i-1].parent })
    &&& h.child != root
    &&& (if i == 0 { 2 < h.status } else { hops[i-1].picked < h.status })
    &&& 0 < h.status < h.picked < events.len()
    &&& opened_parent(events[h.status-1],if i == 0 { -100i32 } else { hops[i-1].fd },h.fd)
    &&& parent_status(events[h.status],h.fd,h.parent)
    &&& selected(events[h.picked],h.fd,h.child) == Some(h.name)
    &&& filename(h.name) && !pseudo(h.name)
}

spec fn traced(events:Seq<Event>, hops:Seq<Hop>, start:Identity, root:Identity) -> bool {
    forall|i:int| 0 <= i < hops.len() ==> #[trigger] hop_at(events,hops,start,root,i)
}

spec fn spelling(hops:Seq<Hop>) -> Bytes
    decreases hops.len(),
{
    if hops.len() == 0 { seq![0u8] }
    else { seq![b'/'] + hops.last().name + spelling(hops.drop_last()) }
}

spec fn leaf(hops:Seq<Hop>, start:Identity) -> Identity {
    if hops.len() == 0 { start } else { hops.last().parent }
}

spec fn sample(event:Event, name:Bytes, id:Identity) -> bool {
    event matches Event::Sample(path,Ok(st)) && path == name && id == (st.dev,st.ino)
}

pub(crate) closed spec fn reached(events:Seq<Event>,hops:Seq<Hop>,result:Bytes) -> bool {
    events.len() >= 2 && exists|start:Identity,root:Identity| sample(events[0],seq![b'.'],start)
        && sample(events[1],seq![b'/'],root) && traced(events,hops,start,root)
        && leaf(hops,start) == root && result == (
            if hops.len() == 0 { seq![b'/',0] } else { spelling(hops) })
}

pub(crate) closed spec fn rejected(events:Seq<Event>,hops:Seq<Hop>,errno:i32,capacity:usize) -> bool {
    failed(events,0,errno,capacity,spelling(hops).len())
}

proof fn project_error(events:Seq<Event>,offset:int,hops:Seq<Hop>,err:i32,capacity:usize)
    requires 0 <= offset <= events.len(), failed(events,offset,err,capacity,spelling(hops).len()),
    ensures rejected(events.skip(offset),hops,err,capacity),
{
    let i = choose|i:int| 0 <= i && offset <= i < events.len() &&
        reports_error(#[trigger] events[i],err,capacity,spelling(hops).len());
    let log = events.skip(offset);
    assert(log[i-offset] == events[i]);
    assert(reports_error(log[i-offset],err,capacity,spelling(hops).len()));
}

proof fn carry_hop(
    before:Seq<Event>,after:Seq<Event>,a:Seq<Hop>,b:Seq<Hop>,start:Identity,root:Identity,i:int,
)
    requires 0 <= i < a.len(), a.is_prefix_of(b), before.is_prefix_of(after), hop_at(before,a,start,root,i),
    ensures hop_at(after,b,start,root,i),
{
    reveal(hop_at);
    let h = a[i];
    assert(b[i] == h);
    if i > 0 { assert(b[i-1] == a[i-1]); }
    assert(after[h.status-1] == before[h.status-1]);
    assert(after[h.status] == before[h.status]);
    assert(after[h.picked] == before[h.picked]);
}

proof fn append_hop(
    before:Seq<Event>,after:Seq<Event>,history:Seq<Hop>,h:Hop,start:Identity,root:Identity,
)
    requires traced(before,history,start,root), before.is_prefix_of(after), before.len() >= 2,
        h.child == leaf(history,start), h.child != root, h.status == before.len()+1,
        h.picked == after.len()-1, h.status < h.picked,
        opened_parent(after[h.status-1],if history.len() == 0 { -100i32 } else { history.last().fd },h.fd),
        parent_status(after[h.status],h.fd,h.parent),
        selected(after[h.picked],h.fd,h.child) == Some(h.name),
        filename(h.name), !pseudo(h.name),
    ensures traced(after,history.push(h),start,root),
{
    let more = history.push(h);
    assert(history.is_prefix_of(more));
    assert forall|i:int| 0 <= i < more.len() implies #[trigger] hop_at(after,more,start,root,i) by {
        if i < history.len() {
            carry_hop(before,after,history,more,start,root,i);
        } else {
            reveal(hop_at);
            assert(more[i] == h);
            if i > 0 {
                assert(hop_at(before,history,start,root,i-1));
                assert(more[i-1] == history.last());
            }
        }
    }
}

fn endpoints<K:Native>(io:&mut K) -> (r:Result<(Identity,Identity),i32>)
    ensures final(io).live()==old(io).live(), final(io).parents_left()==old(io).parents_left(),
        old(io).events().is_prefix_of(final(io).events()),
        old(io).events().len() < final(io).events().len(),
        match r {
            Ok((start,root)) => {
                let offset = old(io).events().len() as int;
                &&& final(io).events().len() == offset + 2
                &&& sample(final(io).events()[offset],seq![b'.'],start)
                &&& sample(final(io).events()[offset+1],seq![b'/'],root)
            },
            Err(errno) => final(io).events().last() == Event::Sample(seq![b'.'],Err(errno)) ||
                final(io).events().last() == Event::Sample(seq![b'/'],Err(errno)),
        },
{
    proof {
        reveal_byteslit(b"."); reveal_byteslit(b"/");
        assert(b"."@ =~= seq![b'.']);
        assert(b"/"@ =~= seq![b'/']);
    }
    pinned!("endpoints")
}

fn final_release<K:Native>(io:&mut K, owner:&mut Owned) -> (r: Result<(),i32>)
    requires old(owner).raw is None, owned_valid(*old(owner),old(io).live()),
    ensures old(io).events().is_prefix_of(final(io).events()),
        final(io).live() == old(io).live() - slots(*old(owner)),
        final(owner).raw is None, final(owner).stream is None,
        match old(owner).stream {
            Some(fd) => final(io).events() == old(io).events().push(Event::CloseStream(fd,r)),
            None => final(io).events() == old(io).events() && r == Ok(()),
        },
{
    pinned!("final-release");
    Ok(())
}

use super::{c_path,c_string};
use crate::path_coordinates::{absolute_prepend,clean_slash};

pub(super) fn walk<K:Native>(io:&mut K, capacity:usize)
    -> (report:(Result<Vec<u8>,i32>,Ghost<Seq<Hop>>))
    requires capacity >= 512,
    ensures final(io).live() == old(io).live(),
        old(io).events().is_prefix_of(final(io).events()),
        match report.0 {
            Ok(path) => c_path(path@,capacity) &&
                reached(final(io).events().skip(old(io).events().len() as int),report.1@,path@),
            Err(err) => rejected(final(io).events().skip(old(io).events().len() as int),
                report.1@,err,capacity),
        },
{
    let ghost start_index = io.events().len() as int;
    let mut suffix:Vec<u8> = pinned!("begin");
    let (start,root) = match endpoints(io) {
        Ok(pair) => pair,
        Err(err) => {
            let ghost hist = Seq::<Hop>::empty();
            assert(reports_error(io.events().last(),err,capacity,spelling(hist).len()));
            assert(failed(io.events(),start_index,err,capacity,spelling(hist).len()));
            proof { project_error(io.events(),start_index,hist,err,capacity); }
            return (Err(err), Ghost(hist));
        },
    };
    let mut child = start;
    let mut owner = Owned { raw:None, stream:None };
    let mut history: Ghost<Seq<Hop>> = Ghost(Seq::empty());
    while pinned!("continue")
        invariant
            capacity >= 512, suffix.len() <= capacity, c_string(suffix@),
            suffix@ == spelling(history@), (history@.len() == 0) == (suffix.len() == 1),
            suffix.len() > 1 ==> suffix.len() >= 3 && c_path(suffix@,capacity) && suffix@[1] != b'/',
            old(io).events().is_prefix_of(io.events()), start_index == old(io).events().len(),
            io.events().len() >= start_index + 2,
            sample(io.events()[start_index],seq![b'.'],start),
            sample(io.events()[start_index+1],seq![b'/'],root),
            traced(io.events().skip(start_index),history@,start,root), child == leaf(history@,start),
            owner.raw is None, owned_valid(owner,io.live()),
            owner.stream == (if history@.len() == 0 { None } else { Some(history@.last().fd) }),
            io.live() - slots(owner) == old(io).live(),
        decreases io.parents_left(),
    {
        let ghost before = io.events();
        let ghost base = owner.stream.unwrap_or(-100i32);
        let (parent,bytes) = match ancestor(io,&mut owner,child,&suffix,capacity) {
            Ok(pair) => pair,
            Err(err) => {
                assert(failed(io.events(),start_index,err,capacity,spelling(history@).len()));
                proof { project_error(io.events(),start_index,history@,err,capacity); }
                return (Err(err),history);
            },
        };
        let ghost after = io.events();
        let ghost fd = owner.stream.unwrap();
        let ghost status = before.len() as int + 1;
        let ghost picked = after.len() as int - 1;
        let ghost name = choose|name:Bytes| filename(name) && !pseudo(name) &&
            selected(after.last(),fd,child) == Some(name) && bytes@ =~= seq![b'/'] + name + suffix@;
        let ghost h = Hop { child, parent, fd, name, status: status-start_index, picked: picked-start_index };
        let ghost more = history@.push(h);
        proof {
            let old_events = before.skip(start_index);
            let new_events = after.skip(start_index);
            assert(old_events.is_prefix_of(new_events));
            assert(new_events[h.status-1] == after[status-1]);
            assert(new_events[h.status] == after[status]);
            assert(new_events[h.picked] == after[picked]);
            append_hop(old_events,new_events,history@,h,start,root);
            assert(more.drop_last() =~= history@);
            assert(spelling(more) =~= bytes@);
            assert(bytes@.drop_last() =~= seq![b'/'] + name + suffix@.drop_last());
            assert(c_string(bytes@));
            assert(bytes@[1] == name[0] && bytes@[1] != b'/');
            assert(suffix@.drop_last().len() == suffix@.len() - 1);
            if suffix@.len() > 1 { assert(suffix@.drop_last()[1] == suffix@[1]); }
            absolute_prepend(name,suffix@.drop_last(),bytes@.drop_last());
        }
        history = Ghost(more);
        child = pinned!("advance");
        suffix = bytes;
    }
    let ghost before_release = io.events();
    if let Err(err) = final_release(io,&mut owner) {
        assert(reports_error(io.events().last(),err,capacity,spelling(history@).len()));
        assert(failed(io.events(),start_index,err,capacity,spelling(history@).len()));
        proof { project_error(io.events(),start_index,history@,err,capacity); }
        return (Err(err),history);
    }
    let ghost before_suffix = suffix@;
    let path:Vec<u8> = pinned!("root-slash");
    proof {
        let events = io.events().skip(start_index);
        let previous = before_release.skip(start_index);
        assert(previous.is_prefix_of(events));
        assert forall|i:int| 0 <= i < history@.len() implies
            #[trigger] hop_at(events,history@,start,root,i) by {
            carry_hop(previous,events,history@,history@,start,root,i);
        }
        assert(sample(events[0],seq![b'.'],start));
        assert(sample(events[1],seq![b'/'],root));
        assert(path@ =~= if history@.len() == 0 { seq![b'/',0] } else { before_suffix });
        if history@.len() == 0 {
            clean_slash();
            assert(path@.drop_last() =~= seq![b'/']);
            assert(!seq![b'/'].contains(0u8));
            assert(c_path(path@,capacity));
        } else {
            assert(c_path(before_suffix,capacity));
        }
        assert(c_path(path@,capacity));
        assert(traced(events,history@,start,root));
        assert(leaf(history@,start) == root);
        assert(sample(events[0],seq![b'.'],start) && sample(events[1],seq![b'/'],root));
        assert(exists|cwd:Identity,anchor:Identity| sample(events[0],seq![b'.'],cwd)
            && sample(events[1],seq![b'/'],anchor) && traced(events,history@,cwd,anchor)
            && leaf(history@,cwd) == anchor && path@ == (
                if history@.len() == 0 { seq![b'/',0] } else { spelling(history@) }));
        assert(reached(events,history@,path@));
    }
    (Ok(path),history)
}

}
