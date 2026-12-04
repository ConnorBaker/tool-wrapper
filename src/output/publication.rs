//! Publish the opened staged file only after its editor, sync and both pathname checks.

use crate::file_identity::FileIdentity;
#[cfg(verus_keep_ghost)]
use {
    crate::trace::{Trace, consume, end, event, start, then},
    vstd::prelude::*,
};

#[derive(Clone, Copy)]
pub(super) struct Entry {
    pub identity: FileIdentity,
    pub regular: bool,
    pub links: u64,
    pub size: u64,
}

pub(super) enum Lookup<T, E> {
    Present(T),
    Missing(E),
    Failed(E),
}

#[derive(Clone, Copy)]
pub(super) enum RenameMode {
    Create,
    Replace,
}

pub(super) enum Failure<E> {
    Io(E),
    InvalidPath,
    InvalidStaged,
    ChangedStaged,
    InvalidDestination,
}

verus! {
    pub(super) enum Event<P,H,C,E> {
        Open(P,Result<H,E>),
        Stat(H,Result<Entry,E>),
        PrepareFailed(H,u64,E),
        Edit(H,u64,C,Result<(),E>),
        Sync(H,Result<(),E>),
        Lookup(P,Lookup<Entry,E>),
        Destination(H,P,Lookup<bool,E>),
        Parent(P,Result<H,E>),
        Rename(P,P,H,RenameMode,Result<(),E>),
    }

    pub(super) open spec fn authorize<P,H,C,E>(t: Trace<Event<P,H,C,E>,Failure<E>>, staged:P, dest:P, entry:Entry, mode:RenameMode) -> bool {
        event(t) matches Event::Lookup(p,seen) && p == staged && then(t, staged_ok(entry,seen), |t,_|
            event(t) matches Event::Parent(p,r) && p == dest && then(t, io_result(r), |t,parent|
                event(t) matches Event::Destination(dir,p,seen) && dir == parent && p == dest && then(t, destination_ok(seen), |t,_|
                    event(t) matches Event::Rename(from,to,dir,m,r) && from == staged && to == dest && dir == parent && m == mode &&
                    then(t, io_result(r), |t,_| event(t) matches Event::Sync(dir,r) && dir == parent &&
                        consume(t, |tail| end(tail, io_result(r)))))))
    }

    pub(super) open spec fn finished<P,H,C,E>(log: Seq<Event<P,H,C,E>>, staged:P, dest:P, mode:RenameMode, editor:C,
        result:Result<(),Failure<E>>) -> bool {
        let t = start(log,result);
        event(t) matches Event::Open(path,r) && path == staged && then(t, io_result(r), |t,file|
            event(t) matches Event::Stat(h,r) && h == file && then(t, io_result(r), |t,entry: Entry|
                if !entry.regular || entry.links != 1 { end(t,Err(Failure::InvalidStaged)) }
                else if let Event::PrepareFailed(h,n,e) = event(t) {
                    h == file && n == entry.size && consume(t, |tail| end(tail,Err(Failure::Io(e))))
                } else {
                    event(t) matches Event::Edit(h,n,c,r) && h == file && n == entry.size && c == editor &&
                    then(t, io_result(r), |t,_| event(t) matches Event::Sync(h,r) && h == file &&
                        then(t, io_result(r), |t,_| authorize(t,staged,dest,entry,mode)))
                }))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(destination_ok), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == destination_ok(seen),
        match seen { Lookup::Present(false) => r == Err(Failure::InvalidDestination),
            Lookup::Present(_) => r == Ok(RenameMode::Replace), Lookup::Missing(_) => r == Ok(RenameMode::Create),
            Lookup::Failed(e) => r == Err(Failure::Io(e)) },
))]
pub(super) fn check_destination<E>(seen: Lookup<bool, E>) -> Result<RenameMode, Failure<E>> {
    match seen {
        Lookup::Present(false) => Err(Failure::InvalidDestination),
        Lookup::Failed(e) => Err(Failure::Io(e)),
        Lookup::Present(_) => Ok(RenameMode::Replace),
        Lookup::Missing(_) => Ok(RenameMode::Create),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(staged_ok), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == staged_ok(before,seen),
        match seen { Lookup::Missing(e) | Lookup::Failed(e) => r == Err(Failure::Io(e)),
            Lookup::Present(e) => if e.regular && e.links == 1 && e.identity == before.identity {
                r is Ok } else { r == Err(Failure::ChangedStaged) } },
))]
pub(super) fn check_staged<E>(before: Entry, seen: Lookup<Entry, E>) -> Result<(), Failure<E>> {
    match seen {
        Lookup::Missing(e) | Lookup::Failed(e) => Err(Failure::Io(e)),
        Lookup::Present(entry)
            if entry.regular && entry.links == 1 && before.identity == entry.identity =>
        {
            Ok(())
        }
        _ => Err(Failure::ChangedStaged),
    }
}

proof_trait! {
    trait Publication<Editor> {
        spec { spec fn events(&self) -> Seq<Event<Self::Path,Self::File,Editor,Self::Error>>; }
        type Path;
        type File;
        type Error;
        fn open(&mut self, path:&Self::Path) -> (r: Result<Self::File,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Open(*path,r)),
        }
        fn stat(&mut self, file:&Self::File) -> (r: Result<Entry,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Stat(*file,r)),
        }
        fn edit(&mut self, file:&Self::File, size:u64, editor:Editor) -> (r: Result<Result<(),Self::Error>,Self::Error>) {
            ensures final(self).events() == old(self).events().push(match r {
                Err(e) => Event::PrepareFailed(*file,size,e), Ok(result) => Event::Edit(*file,size,editor,result),
            }),
        }
        fn sync(&mut self, file:&Self::File) -> (r: Result<(),Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Sync(*file,r)),
        }
        fn lookup(&mut self, path:&Self::Path) -> (r: Lookup<Entry,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Lookup(*path,r)),
        }
        fn parent(&mut self, path:&Self::Path) -> (r: Result<Self::File,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Parent(*path,r)),
        }
        fn destination(&mut self, parent:&Self::File, path:&Self::Path) -> (r: Lookup<bool,Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Destination(*parent,*path,r)),
        }
        fn rename(&mut self, from:&Self::Path, to:&Self::Path, parent:&Self::File, mode:RenameMode) -> (r: Result<(),Self::Error>) {
            ensures final(self).events() == old(self).events().push(Event::Rename(*from,*to,*parent,mode,r)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(io_result), open))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == io_result(observation), match observation { Ok(x) => r == Ok(x), Err(e) => r == Err(Failure::Io(e)) },
))]
pub(super) fn io<T, E>(observation: Result<T, E>) -> Result<T, Failure<E>> {
    match observation {
        Ok(x) => Ok(x),
        Err(e) => Err(Failure::Io(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(fs).events().len() == 0,
    ensures finished(final(fs).events(),*staged,*destination,mode,editor,r),
))]
pub(super) fn publish<C, P: Publication<C>>(
    fs: &mut P,
    staged: &P::Path,
    destination: &P::Path,
    mode: RenameMode,
    editor: C,
) -> Result<(), Failure<P::Error>> {
    let file = io(fs.open(staged))?;
    let entry = io(fs.stat(&file))?;
    if !entry.regular || entry.links != 1 {
        return Err(Failure::InvalidStaged);
    }
    io(io(fs.edit(&file, entry.size, editor))?)?;
    io(fs.sync(&file))?;
    check_staged(entry, fs.lookup(staged))?;
    let parent = io(fs.parent(destination))?;
    check_destination(fs.destination(&parent, destination))?;
    io(fs.rename(staged, destination, &parent, mode))?;
    io(fs.sync(&parent))
}
