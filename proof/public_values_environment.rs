//! The locked environment yields a finite array of live NUL-terminated rows.
use vstd::{prelude::*, slice::slice_subrange};

macro_rules! pinned {
    ($fragment:literal) => {
        include!(concat!(env!("PUBLIC_VALUES"), "/", $fragment, ".rs"))
    };
}

verus! {

pub(crate) type Bytes = Seq<u8>;
pub(crate) type Rows = Option<Seq<Bytes>>;

#[derive(Clone, Copy)]
enum Libc { Gnu, Musl }

pub(crate) struct Guard<'a> {
    rows: Option<&'a [&'a [u8]]>,
    libc: Libc,
}

pub(crate) closed spec fn raw_rows(guard: Guard<'_>) -> Rows {
    match guard.rows { None => None, Some(rows) => Some(rows.deep_view()) }
}

pub(crate) open spec fn c_row(row: Bytes) -> bool {
    row.len() > 0 && row.last() == 0 && !row.drop_last().contains(0)
}

// A cooperating writer can replace the environment between lock acquisitions.
// Each acquisition supplies only the rows protected by that guard.
pub(crate) trait Environment {
    spec fn reads(&self) -> Seq<(Bytes, Rows)>;
    fn read_lock(&mut self, key: Ghost<Bytes>) -> (guard: Guard<'_>)
        ensures final(self).reads() == old(self).reads().push((key@,raw_rows(guard))),
            raw_rows(guard) matches Some(rows) ==> rows.all(|row: Bytes| c_row(row));
}

pub(crate) open spec fn binding(row: Bytes, name: Bytes) -> bool {
    name.len() < row.len() - 1 && row[name.len() as int] == b'=' && name.is_prefix_of(row)
}

pub(crate) open spec fn first(rows: Seq<Bytes>, name: Bytes, index: int) -> bool {
    0 <= index < rows.len() && binding(rows[index], name)
        && forall|i: int| 0 <= i < index ==> !binding(rows[i], name)
}

pub(crate) open spec fn lookup(rows: Rows, name: Bytes) -> Option<Bytes> {
    if name.len() == 0 || name.contains(0) {
        None
    } else if let Some(rows) = rows {
        if exists|i: int| first(rows,name,i) {
            let i = choose|i: int| first(rows,name,i);
            Some(rows[i].drop_last().skip(name.len() as int + 1))
        } else { None }
    } else { None }
}

fn nul(name: &[u8]) -> (r: bool)
    ensures r == name@.contains(0),
{
    name.contains(&0)
}

fn equal_prefix(row: &[u8], name: &[u8]) -> (r: bool)
    ensures r == name@.is_prefix_of(row@),
{
    row.starts_with(name)
}

fn value_offset(libc: Libc, row: &[u8], name: &[u8]) -> (r: Option<usize>)
    requires c_row(row@), 0 < name@.len(), !name@.contains(0),
    ensures match r {
        Some(start) => binding(row@,name@) && start as int == name@.len() + 1,
        None => !binding(row@,name@),
    },
{
    let len = name.len();
    match libc {
        Libc::Gnu => pinned!("gnu-env-row"),
        Libc::Musl => pinned!("musl-env-row"),
    }
}

fn libc_getenv<'a>(guard: &Guard<'a>, name: &[u8]) -> (r: Option<(&'a [u8],usize)>)
    requires !name@.contains(0), !name@.contains(b'='),
        match raw_rows(*guard) { None => true, Some(rows) => rows.all(|row: Bytes| c_row(row)) },
    ensures
        match r {
            None => lookup(raw_rows(*guard),name@) == None,
            Some((row,start)) => c_row(row@) && start <= row@.len() - 1
                && lookup(raw_rows(*guard),name@) == Some(row@.drop_last().skip(start as int)),
        },
{
    let Some(rows) = guard.rows else { return None; };
    if name.len() == 0 { return None; }
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows@.len(), guard.rows == Some(rows), 0 < name@.len(),
            !name@.contains(0), !name@.contains(b'='),
            rows.deep_view().all(|row: Bytes| c_row(row)),
            forall|j: int| 0 <= j < i ==> !binding(rows.deep_view()[j],name@),
        decreases rows.len() - i,
    {
        let row = rows[i];
        assert(row@ == rows.deep_view()[i as int]);
        if let Some(start) = value_offset(guard.libc,row,name) {
            assert(first(rows.deep_view(),name@,i as int));
            assert((choose|j: int| first(rows.deep_view(),name@,j)) == i as int)
                by { let j = choose|j: int| first(rows.deep_view(),name@,j); }
            assert(start as int == name@.len() + 1);
            assert(lookup(raw_rows(*guard),name@) == Some(row@.drop_last().skip(start as int)));
            return Some((row,start));
        }
        i += 1;
    }
    None
}

// libc execvp borrows the first PATH value from the same live array that
// its wrapper passes to execvpe. The returned view excludes only the NUL.
pub(crate) fn exec_path<'a>(rows: Option<&'a [&'a [u8]]>, gnu: bool) -> (path: Option<&'a [u8]>)
    requires rows matches Some(raw) ==> raw.deep_view().all(|row: Bytes| c_row(row)),
    ensures match path { Some(value) => Some(value@), None => None }
        == lookup(match rows { Some(raw) => Some(raw.deep_view()), None => None }, b"PATH"@),
{
    let libc = if gnu { Libc::Gnu } else { Libc::Musl };
    let guard = Guard { rows, libc };
    proof { reveal_byteslit(b"PATH"); }
    match libc_getenv(&guard,b"PATH") {
        Some((row,start)) => {
            let result = slice_subrange(row,start,row.len() - 1);
            proof { assert(result@ =~= row@.drop_last().skip(start as int)); }
            Some(result)
        },
        None => None,
    }
}

fn copy(row: &[u8], start: usize) -> (r: Vec<u8>)
    requires c_row(row@), start <= row@.len()-1,
    ensures r@ == row@.drop_last().skip(start as int),
{
    let end = pinned!("env-cstr-end");
    let value = slice_subrange(row,start,end);
    assert(value@ =~= row@.drop_last().skip(start as int));
    pinned!("env-copy")
}

pub(super) open spec fn observed(value: Option<Vec<u8>>) -> Option<Bytes> {
    match value { Some(bytes) => Some(bytes@), None => None }
}

pub(super) open spec fn read(before:Seq<(Bytes,Rows)>, after:Seq<(Bytes,Rows)>, name:Bytes, value:Option<Bytes>) -> bool {
    if name.contains(0) { before == after && value is None } else {
        after == before.push((name,after.last().1)) && value == lookup(after.last().1,name)
    }
}

pub(super) fn var_os(env: &mut impl Environment, name: &[u8]) -> (r: Option<Vec<u8>>)
    requires name@.len() < 384, !name@.contains(b'='),
    ensures read(old(env).reads(),final(env).reads(),name@,observed(r)),
{
    pinned!("var-os")
}

fn getenv(env: &mut impl Environment, name: &[u8]) -> (r: Option<Vec<u8>>)
    requires name@.len() < 384, !name@.contains(b'='),
    ensures read(old(env).reads(),final(env).reads(),name@,observed(r)),
{
    // The small-stack projection appends a terminator, rejecting an interior NUL.
    if nul(name) { return None; }
    pinned!("unix-env")
}

}
