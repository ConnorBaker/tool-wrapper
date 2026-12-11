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

pub(super) struct Entry {
    pub(super) ino: u64,
    pub(super) name: Vec<u8>,
}

type Bytes = Seq<u8>;

pub(super) enum Event {
    Open(i32, Bytes, u32, Result<i32,i32>),
    Status(i32, Result<Stat,i32>),
    Adopt(i32, Result<(),i32>),
    CloseStream(i32, Result<(),i32>),
    CloseRaw(i32),
    Read(i32, Result<Option<(u64,Bytes)>,i32>),
    Rewind(i32,i32),
    Inspect(i32, Bytes, u32, Result<Stat,i32>),
}

pub(super) open spec fn row(r: Result<Option<Entry>,i32>) -> Result<Option<(u64,Bytes)>,i32> {
    match r { Ok(Some(d)) => Ok(Some((d.ino,d.name@))), Ok(None) => Ok(None), Err(err) => Err(err) }
}

pub(super) open spec fn filename(name: Bytes) -> bool {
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

pub(super) trait Native {
    spec fn live(&self) -> Set<i32>;
    spec fn events(&self) -> Seq<Event>;
    spec fn reads_left(&self) -> nat;

    fn openat(&mut self, base: i32, name: &[u8], flags: u32) -> (r: Result<i32,i32>)
        requires base == -100 || old(self).live().contains(base), name@ == b".."@, flags == 0,
        ensures final(self).events() == old(self).events().push(Event::Open(base,name@,flags,r)),
            match r {
                Ok(fd) => fd >= 0 && !old(self).live().contains(fd)
                    && final(self).live() == old(self).live().insert(fd),
                Err(_) => final(self).live() == old(self).live(),
            };

    fn fstat(&mut self, fd: i32) -> (r: Result<Stat,i32>)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live(),
            final(self).events() == old(self).events().push(Event::Status(fd,r));

    fn fdopendir(&mut self, fd: i32) -> (r: Result<(),i32>)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live(),
            final(self).events() == old(self).events().push(Event::Adopt(fd,r));

    fn closedir(&mut self, fd: i32) -> (r: Result<(),i32>)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live().remove(fd),
            final(self).events() == old(self).events().push(Event::CloseStream(fd,r));

    fn close_raw(&mut self, fd: i32)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live().remove(fd),
            final(self).events() == old(self).events().push(Event::CloseRaw(fd));

    fn readdir(&mut self, fd: i32, initial_errno: i32) -> (r: Result<Option<Entry>,i32>)
        requires old(self).live().contains(fd), initial_errno >= 0,
        ensures final(self).live() == old(self).live(),
            final(self).events() == old(self).events().push(Event::Read(fd,row(r))),
            final(self).reads_left() < old(self).reads_left(),
            r matches Ok(Some(d)) ==> filename(d.name@),
            r matches Err(e) ==> e > 0, r == Ok(None) ==> initial_errno == 0;

    fn rewind(&mut self, fd: i32) -> (errno: i32)
        requires old(self).live().contains(fd),
        ensures final(self).live() == old(self).live(),
            errno >= 0, final(self).events() == old(self).events().push(Event::Rewind(fd,errno)),
            final(self).reads_left() == old(self).reads_left();

    fn fstatat(&mut self, fd: i32, name: &[u8], flags: u32) -> (r: Result<Stat,i32>)
        requires old(self).live().contains(fd), filename(name@), flags == 256,
        ensures final(self).live() == old(self).live(),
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
    ensures final(io).live() == old(io).live(), final(io).reads_left() == old(io).reads_left(),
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

fn lose<K:Native>(io:&mut K, owner:&mut Owned, error:i32) -> (r: i32)
    requires owned_valid(*old(owner),old(io).live()),
    ensures r == error, final(owner).raw is None, final(owner).stream is None,
        final(io).live() == old(io).live() - slots(*old(owner)),
{
    pinned!("lose")
}

pub(super) open spec fn parent_status(event:Event, fd:i32, id:Identity) -> bool {
    event matches Event::Status(slot,Ok(st)) && slot == fd && (st.dev,st.ino) == id
}

fn prepare<K:Native>(io:&mut K, owner:&mut Owned) -> (r: Result<(i32,Identity),i32>)
    requires old(owner).raw is None, owned_valid(*old(owner),old(io).live()),
    ensures owned_valid(*final(owner),final(io).live()),
        final(io).live() - slots(*final(owner)) == old(io).live() - slots(*old(owner)),
        old(io).events().is_prefix_of(final(io).events()),
        r matches Ok((fd,id)) ==> final(owner).raw is None && final(owner).stream == Some(fd) &&
            final(io).events().len() >= old(io).events().len() + 3 &&
            parent_status(final(io).events()[old(io).events().len() as int + 1],fd,id),
{
    proof { reveal_byteslit(b".."); }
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

pub(super) fn ancestor<K:Native>(
    io:&mut K, owner:&mut Owned, child:Identity, suffix:&[u8], capacity:usize,
) -> (r: Result<(Identity,Vec<u8>),i32>)
    requires old(owner).raw is None, owned_valid(*old(owner),old(io).live()),
        suffix.len() <= capacity, capacity >= 512,
    ensures owned_valid(*final(owner),final(io).live()),
        final(io).live() - slots(*final(owner)) == old(io).live() - slots(*old(owner)),
        final(owner).raw is None,
        match r {
            Ok((id,bytes)) => final(owner).stream matches Some(fd) &&
                parent_status(final(io).events()[old(io).events().len() as int + 1],fd,id) &&
                bytes.len() <= capacity &&
                (exists|name: Bytes| filename(name) && !pseudo(name) &&
                    selected(final(io).events().last(),fd,child) == Some(name) &&
                    bytes@ =~= seq![b'/'] + name + suffix@),
            Err(_) => final(owner).stream is None,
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
                        assert(selected(io.events().last(),fd,child) == Some(name@));
                        assert(bytes@ =~= seq![b'/'] + name@ + suffix@);
                        assert(exists|word: Bytes| filename(word) && !pseudo(word) &&
                            selected(io.events().last(),fd,child) == Some(word) &&
                            bytes@ =~= seq![b'/'] + word + suffix@);
                        return Ok((parent,bytes));
                    },
                    Err(errno) => errno,
                },
                Err(errno) => errno,
            }
        },
        Err(errno) => errno,
    };
    Err(lose(io,owner,r))
}

}
