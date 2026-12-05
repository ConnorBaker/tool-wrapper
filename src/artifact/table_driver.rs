//! Structural admission after the object-file version policy accepts a header.

use super::elf::{Headers, ObjectRow, Tables};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) struct Declared {
    pub file_size: u64,
    pub header_size: u64,
    pub section_offset: u64,
    pub direct_sections: u16,
    pub program_offset: u64,
}

pub(super) struct RowKind {
    pub kind: u32,
    pub compressed: bool,
}

proof_trait! {
    trait Source<'a> {
        spec {
            spec fn section_rows(&self) -> Result<&'a [Self::Raw], Self::Error>;
            spec fn index(&self) -> Result<usize, Self::Error>;
            spec fn row_kind(&self, row: &Self::Raw) -> RowKind;
            spec fn string_bytes(&self, row: &Self::Raw) -> Result<&'a [u8], Self::Error>;
            spec fn resolved_program_count(&self) -> Result<u32, Self::Error>;
            spec fn program_bytes(&self) -> Result<u64, Self::Error>;
            spec fn format_error() -> Self::Error;
            spec fn compressed_names_error() -> Self::Error;
        }
        type Error;
        type Raw: ObjectRow;
        fn sections(&self) -> (r: Result<&'a [Self::Raw], Self::Error>) {
            ensures r == self.section_rows(), r matches Ok(rows) ==> 64 * rows.len() <= u64::MAX,
        }
        fn name_index(&self) -> (r: Result<usize, Self::Error>) { ensures r == self.index(), }
        fn kind(&self, row: &Self::Raw) -> (r: RowKind) { ensures r == self.row_kind(row), }
        fn strings(&self, row: &Self::Raw) -> (r: Result<&'a [u8], Self::Error>) {
            ensures r == self.string_bytes(row),
        }
        fn program_count(&self) -> (r: Result<u32, Self::Error>) { ensures r == self.resolved_program_count(), }
        fn programs(&self) -> (r: Result<u64, Self::Error>) { ensures r == self.program_bytes(), }
        fn malformed(&self) -> (r: Self::Error) { ensures r == Self::format_error(), }
        fn compressed_names(&self) -> (r: Self::Error) { ensures r == Self::compressed_names_error(), }
    }
}

verus! {

pub(super) open spec fn terminated(names: Seq<u8>) -> bool {
    names.len() == 0 || (names.first() == 0 && names.last() == 0)
}

// Each result depends on the first missing observation in file order.
// The names and section rows stay borrowed from the observations that admitted them.
pub(super) closed spec fn inspect<'a, S: Source<'a>>(s: &S, h: Declared) -> Result<Tables<'a, S::Raw>, S::Error> {
    if h.header_size < 64 || h.direct_sections >= 0xff00 { Err(S::format_error()) }
    else { match s.section_rows() {
        Err(e) => Err(e),
        Ok(rows) => if rows.len() == 0 || s.row_kind(&rows[0]).kind != 0 { Err(S::format_error()) }
        else { match s.index() {
            Err(e) => Err(e),
            Ok(i) => if !(0 < i < rows.len()) || s.row_kind(&rows[i as int]).kind != 3 { Err(S::format_error()) }
            else if s.row_kind(&rows[i as int]).compressed { Err(S::compressed_names_error()) }
            else { match s.string_bytes(&rows[i as int]) {
                Err(e) => Err(e),
                Ok(names) => if !terminated(names@) { Err(S::format_error()) } else {
                    match s.resolved_program_count() {
                        Err(e) => Err(e),
                        Ok(n) => if (h.program_offset != 0) != (n > 0) { Err(S::format_error()) }
                        else { match s.program_bytes() {
                            Err(e) => Err(e),
                            Ok(bytes) => Ok(Tables {headers: Headers {
                                size: h.file_size,
                                header_size: h.header_size,
                                section_headers: (h.section_offset, (64 * rows.len()) as u64),
                                program_headers: (h.program_offset, bytes),
                            }, rows, names}),
                        } },
                    }
                },
            } },
        } },
    } }
}

pub(super) proof fn admitted<'a, S: Source<'a>>(source: &S, h: Declared, t: &Tables<'a, S::Raw>)
    requires inspect(source, h) == Ok(*t),
    ensures source.section_rows() == Ok(t.rows), t.rows.len() > 0,
        t.headers.section_headers == (h.section_offset, (64 * t.rows.len()) as u64),
        t.headers.program_headers.0 == h.program_offset,
        source.program_bytes() == Ok(t.headers.program_headers.1),
        source.resolved_program_count() matches Ok(n) && (h.program_offset == 0) == (n == 0),
        source.index() matches Ok(i) && 0 < i < t.rows.len() &&
            source.row_kind(&t.rows[i as int]).kind == 3 && source.string_bytes(&t.rows[i as int]) == Ok(t.names),
{}

}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == inspect(source, header),))]
pub(super) fn tables<'a, S: Source<'a>>(
    source: &S,
    header: Declared,
) -> Result<Tables<'a, S::Raw>, S::Error> {
    if header.header_size < 64 || header.direct_sections >= 0xff00 {
        return Err(source.malformed());
    }
    let rows = source.sections()?;
    if rows.is_empty() || source.kind(&rows[0]).kind != 0 {
        return Err(source.malformed());
    }
    let index = source.name_index()?;
    if index == 0 || index >= rows.len() {
        return Err(source.malformed());
    }
    let names = &rows[index];
    let kind = source.kind(names);
    if kind.kind != 3 {
        return Err(source.malformed());
    }
    if kind.compressed {
        return Err(source.compressed_names());
    }
    let names = source.strings(names)?;
    if !names.is_empty() && (names[0] != 0 || names[names.len() - 1] != 0) {
        return Err(source.malformed());
    }
    if (header.program_offset == 0) != (source.program_count()? == 0) {
        return Err(source.malformed());
    }
    let programs = source.programs()?;
    Ok(Tables {
        headers: Headers {
            size: header.file_size,
            header_size: header.header_size,
            section_headers: (header.section_offset, 64 * rows.len() as u64),
            program_headers: (header.program_offset, programs),
        },
        rows,
        names,
    })
}
