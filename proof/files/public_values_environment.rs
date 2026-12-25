//! Contracts for reading a stable Unix environment value.
use vstd::prelude::*;

verus! {

pub(crate) type Bytes = Seq<u8>;
pub(crate) type Rows = Option<Seq<Bytes>>;

pub(crate) open spec fn c_row(row: Bytes) -> bool {
    row.len() > 0 && row.last() == 0 && !row.drop_last().contains(0)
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

// std::env::var_os observes one snapshot of a valid key. On Unix OsStrExt
// returns its value bytes verbatim. A missing binding is the only None case.
pub(crate) trait Environment {
    spec fn reads(&self) -> Seq<(Bytes, Rows)>;
    fn prefix_map(&mut self) -> (value: Option<Vec<u8>>)
        ensures final(self).reads() == old(self).reads().push(
            (b"BUILD_PATH_PREFIX_MAP"@, final(self).reads().last().1)),
            final(self).reads().last().1 matches Some(rows) ==> rows.all(|row: Bytes| c_row(row)),
            (match value { Some(bytes) => Some(bytes@), None => None }) ==
                lookup(final(self).reads().last().1, b"BUILD_PATH_PREFIX_MAP"@);
}

}
