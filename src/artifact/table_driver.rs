//! ELF admission from the header, version policy and positioned observations.

use super::elf::{Headers, Tables};
use super::object_row::{self, kind as read_kind};
#[cfg(verus_keep_ghost)]
use crate::{elf_wire_rows::row_kind, object_contracts::row_bytes};
#[cfg(verus_keep_ghost)]
use super::{
    elf::{TableValues, values},
    metadata_cache::history::ReadFailure,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// ELF header fields that identify an alternate object-file version.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub struct ElfHeaderVersion {
    /// Object type (`e_type`).
    pub file_type: u16,
    /// Target architecture (`e_machine`).
    pub machine: u16,
    /// OS or ABI identifier (`EI_OSABI`).
    pub os_abi: u8,
    /// Revision of that ABI (`EI_ABIVERSION`).
    pub abi_version: u8,
    /// Object-file version (`e_version`).
    pub version: u32,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures !r,))]
pub(super) fn reject_extra_version(_: ElfHeaderVersion) -> bool {
    false
}

pub(super) enum Rejection {
    Malformed,
    UnsupportedVersion,
}

pub(super) struct Identified<S> {
    pub source: S,
    pub declared: Declared,
    pub version: ElfHeaderVersion,
}

proof_trait! {
    trait Start<'a> {
        spec {
            spec fn ready(&self, state: &<Self::Observed as Source<'a>>::State) -> bool;
            spec fn size(&self) -> u64;
            spec fn identified(&self) -> Result<Identified<Self::Observed>, Self::Error>;
            proof fn observed_ready(&self, state: &<Self::Observed as Source<'a>>::State)
                ensures self.identified() matches Ok(h) ==> self.ready(state) == h.source.ready(state);
            spec fn policy(&self, fields: ElfHeaderVersion) -> bool;
            spec fn diagnostic(fault: Rejection) -> Self::Error;
        }
        type Error;
        type Observed: Source<'a, Error = Self::Error>;
        fn length(&self) -> (n: u64) { ensures n == self.size(), }
        fn header(&self, #[cfg(verus_keep_ghost)] state: &mut <Self::Observed as Source<'a>>::State) -> (r: Result<Identified<Self::Observed>, Self::Error>) {
            requires self.size() >= 64, self.ready(old(state)), old(state).calls() == Seq::empty(), old(state).terminal() is None,
            ensures self.ready(final(state)),
                final(state).calls() == seq![(0u64, 64u64)],
                refines((self.identified(),seq![(0u64,64u64)]), r,
                    final(state).calls(), final(state).terminal(), |e| Self::Observed::read_failure(e)),
                r matches Ok(h) ==> h.source.ready(final(state)) && h.declared.file_size == self.size()
                    && h.source.section_file() == (h.declared.section_offset,h.declared.file_size),
        }
        fn allows(self, fields: ElfHeaderVersion,
            #[cfg(verus_keep_ghost)] state: &<Self::Observed as Source<'a>>::State,
            #[cfg(verus_keep_ghost)] visit: &mut Ghost<Option<PolicyVisit>>,
        ) -> (r: bool) {
            requires self.size() >= 64, fields.version > 1,
                self.identified() matches Ok(h) && fields == h.version,
                state.calls() == seq![(0u64,64u64)], state.terminal() is None,
                old(visit)@ is None,
            ensures r == self.policy(fields),
                final(visit)@ == Some(PolicyVisit { fields, accepted:r, before:state.calls() }),
        }
        fn reject(fault: Rejection) -> (r: Self::Error) {
            ensures r == Self::diagnostic(fault),
        }
    }
}

verus! {

pub(super) struct PolicyVisit {
    pub fields: ElfHeaderVersion,
    pub accepted: bool,
    pub before: Seq<Request>,
}

pub(super) open spec fn policy_visit<'a,S:Start<'a>>(start:S, calls:Seq<Request>, terminal:Terminal)
    -> Option<PolicyVisit> {
    if calls.len() == 1 && terminal is Some { None } else { admission(start).1 }
}

pub(super) open spec fn admission<'a, S: Start<'a>>(start: S)
    -> (Observation<TableValues,S::Error>,Option<PolicyVisit>)
{
    let header = seq![(0u64,64u64)];
    let malformed = Err(S::diagnostic(Rejection::Malformed));
    if start.size() < 64 { ((malformed,Seq::empty()),None) }
    else { match start.identified() {
        Err(e) => ((Err(e),header),None),
        Ok(h) => {
            let visit = if h.version.version > 1 {
                Some(PolicyVisit { fields:h.version,accepted:start.policy(h.version),before:header })
            } else { None };
            let result = if h.version.version == 0 { (malformed,header) }
                else if visit matches Some(v) && !v.accepted {
                    (Err(S::diagnostic(Rejection::UnsupportedVersion)),header)
                } else { inspection(&h.source,h.declared,header) };
            (result,visit)
        },
    } }
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start.ready(old(state)), old(state).calls() == Seq::empty(), old(state).terminal() is None,
        old(visit)@ is None,
    ensures start.ready(final(state)), final(visit)@ == policy_visit(start,final(state).calls(),final(state).terminal()),
        r matches Ok(t) ==> t.headers.valid() && t.headers.size == start.size(),
        refines(admission(start).0, values(r),
        final(state).calls(), final(state).terminal(), |e| S::Observed::read_failure(e)),
))]
pub(super) fn admit<'a, S: Start<'a>>(
    start: S,
    #[cfg(verus_keep_ghost)] state: &mut <S::Observed as Source<'a>>::State,
    #[cfg(verus_keep_ghost)] visit: &mut Ghost<Option<PolicyVisit>>,
) -> Result<Tables<'a>, S::Error> {
    if start.length() < 64 {
        return Err(S::reject(Rejection::Malformed));
    }
    let header = start.header(
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    let version = header.version;
    if version.version == 0 {
        return Err(S::reject(Rejection::Malformed));
    }
    proof_decl! { let ghost initial = start; }
    if version.version != 1
        && !start.allows(
            version,
            #[cfg(verus_keep_ghost)]
            state,
            #[cfg(verus_keep_ghost)]
            visit,
        )
    {
        return Err(S::reject(Rejection::UnsupportedVersion));
    }
    let result = tables(
        &header.source,
        header.declared,
        #[cfg(verus_keep_ghost)]
        state,
    );
    proof! { initial.observed_ready(state); }
    result
}

pub(super) struct Declared {
    pub file_size: u64,
    pub header_size: u64,
    pub section_offset: u64,
    pub direct_sections: u16,
    pub program_offset: u64,
    pub program_stride: u16,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const PROGRAM_HEADER_SIZE: u64 = 56;

proof_trait! {
    trait Source<'a> {
        spec {
            type State: Trace;
            spec fn ready(&self, state: &Self::State) -> bool;
            spec fn read_failure(error: Self::Error) -> Option<ReadFailure>;
            spec fn section_file(&self) -> (u64,u64);
            spec fn section_rows(&self) -> Observation<Seq<Seq<u8>>, Self::Error>;
            spec fn index(&self) -> Observation<usize, Self::Error>;
            spec fn string_bytes(&self, row: Seq<u8>) -> Observation<Seq<u8>, Self::Error>;
            spec fn resolved_program_count(&self) -> Observation<u32, Self::Error>;
            spec fn format_error() -> Self::Error;
            spec fn compressed_names_error() -> Self::Error;
        }
        type Error;
        fn sections(&self, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<&'a [object_row::Header], Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
                old(state).calls() == seq![(0u64,64u64)],
            ensures self.ready(final(state)),
                r matches Ok(rows) ==> rows.len() > 0 ==> self.section_file().0 + 64 * rows.len() <= self.section_file().1,
                step_refines(self.section_rows(), map_ok(r, |rows:&[object_row::Header]| rows@.map_values(|row:object_row::Header| row_bytes(&row))), old(state), final(state), |e| Self::read_failure(e)),
        }
        fn name_index(&self, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<usize, Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
                old(state).calls() == seq![(0u64,64u64)] + self.section_rows().1,
                self.section_rows().0 matches Ok(rows) && rows.len() > 0,
            ensures self.ready(final(state)),
                step_refines(self.index(), r, old(state), final(state), |e| Self::read_failure(e)),
        }
        fn strings(&self, row: &object_row::Header, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<&'a [u8], Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
                self.section_rows().0 matches Ok(rows) && self.index().0 matches Ok(i) &&
                i < rows.len() && row_bytes(row) == rows[i as int],
            ensures self.ready(final(state)),
                step_refines(self.string_bytes(row_bytes(row)), map_ok(r, |bytes:&[u8]| bytes@), old(state), final(state), |e| Self::read_failure(e)),
        }
        fn program_count(&self, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<u32, Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
            ensures self.ready(final(state)),
                step_refines(self.resolved_program_count(), r, old(state), final(state), |e| Self::read_failure(e)),
        }
        fn malformed(&self) -> (r: Self::Error) { ensures r == Self::format_error(), }
        fn compressed_names(&self) -> (r: Self::Error) { ensures r == Self::compressed_names_error(), }
    }
}

// Interpret the admission rules either over the ordered requests in their
// denotation or over the reader that performs them with first-error short circuit.
macro_rules! table_steps {
    ($mode:ident, $s:ident, $h:ident, $state:ident) => {
        table_steps!(@$mode $state;
            reject($h.header_size < 64 || $h.direct_sections >= 0xff00, $s.malformed(), S::format_error());
            rows: Seq<Seq<u8>> = $s.sections() / $s.section_rows();
            reject(rows.len() == 0, $s.malformed(), S::format_error());
            first = read_kind(&rows[0]) / row_kind(rows[0]);
            reject(first.kind != 0, $s.malformed(), S::format_error());
            index: usize = $s.name_index() / $s.index();
            reject(index == 0 || index >= rows.len(), $s.malformed(), S::format_error());
            kind = read_kind(&rows[index]) / row_kind(rows[index as int]);
            reject(kind.kind != 3, $s.malformed(), S::format_error());
            reject(kind.compressed, $s.compressed_names(), S::compressed_names_error());
            names: Seq<u8> = $s.strings(&rows[index]) / $s.string_bytes(rows[index as int]);
            names_ok = is_terminated(names) / terminated(names);
            reject(!names_ok, $s.malformed(), S::format_error());
            count: u32 = $s.program_count() / $s.resolved_program_count();
            reject(($h.program_offset == 0) != (count == 0), $s.malformed(), S::format_error());
            reject(count != 0 && $h.program_stride as u64 != PROGRAM_HEADER_SIZE,
                $s.malformed(), S::format_error());
            reject($h.program_offset > $h.file_size ||
                (PROGRAM_HEADER_SIZE * count as u64) as u64 > $h.file_size - $h.program_offset,
                $s.malformed(), S::format_error());
            reject($h.header_size > $h.file_size, $s.malformed(), S::format_error());
            result(Headers { size: $h.file_size, header_size: $h.header_size,
                section_headers: $h.section_offset..($h.section_offset + 64 * rows.len() as u64) as u64,
                program_headers: $h.program_offset..($h.program_offset + PROGRAM_HEADER_SIZE * count as u64) as u64 }, rows, names)
        )
    };
    (@spec $calls:ident; reject($guard:expr, $exec:expr, $err:expr); $($next:tt)*) => {
        verus_proof_expr!(if $guard { (Err($err),$calls) } else { table_steps!(@spec $calls; $($next)*) })
    };
    (@spec $calls:ident; $value:ident : $ty:ty = $s:ident.$method:ident($($arg:tt)*) / $declared:expr; $($next:tt)*) => {
        verus_proof_expr!(observe($declared, $calls, |$value: $ty, $calls|
            table_steps!(@spec $calls; $($next)*)))
    };
    (@spec $calls:ident; $value:ident = $s:ident$(.$method:ident)?($($arg:tt)*) / $declared:expr; $($next:tt)*) => {
        verus_proof_expr!({ let $value = $declared; table_steps!(@spec $calls; $($next)*) })
    };
    (@spec $calls:ident; result($headers:expr, $rows:expr, $names:expr)) => { verus_proof_expr!((Ok(TableValues { headers:$headers, rows:$rows, names:$names }), $calls)) };
    (@exec $state:ident; reject($guard:expr, $exec:expr, $err:expr); $($next:tt)*) => {{
        if $guard { return Err($exec); }
        table_steps!(@exec $state; $($next)*)
    }};
    (@exec $state:ident; $value:ident : $ty:ty = $s:ident.$method:ident($($arg:expr),*) / $declared:expr; $($next:tt)*) => {{
        let $value = $s.$method($($arg,)* #[cfg(verus_keep_ghost)] $state)?;
        table_steps!(@exec $state; $($next)*)
    }};
    (@exec $state:ident; $value:ident = $s:ident$(.$method:ident)?($($arg:expr),*) / $declared:expr; $($next:tt)*) => {{
        let $value = $s$(.$method)?($($arg),*);
        table_steps!(@exec $state; $($next)*)
    }};
    (@exec $state:ident; result($headers:expr, $rows:expr, $names:expr)) => { Ok(Tables { headers:$headers, rows:$rows, names:$names }) };
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == terminated(names@),))]
fn is_terminated(names: &[u8]) -> bool {
    names.is_empty() || (names[0] == 0 && names[names.len() - 1] == 0)
}

verus! {

pub(super) type Request = (u64, u64);
pub(super) type Terminal = Option<(Request, Option<ReadFailure>)>;
pub(super) type Observation<T, E> = (Result<T, E>, Seq<Request>);

pub(super) open spec fn map_ok<T,U,E>(result: Result<T,E>, map: spec_fn(T) -> U) -> Result<U,E> {
    match result { Ok(value) => Ok(map(value)), Err(e) => Err(e) }
}

pub(super) trait Trace {
    spec fn calls(&self) -> Seq<Request>;
    spec fn terminal(&self) -> Terminal;
}

// The wire denotation supplies the result and ordered requests when no
// physical read fails. A failure shortens that plan at its observed request.
pub(super) open spec fn refines<T,E>(observation: Observation<T,E>,
    actual: Result<T, E>, performed: Seq<Request>, terminal: Terminal,
    read_failure: spec_fn(E) -> Option<ReadFailure>,
) -> bool {
    let (expected,planned) = observation;
    match terminal {
        None => actual == expected && performed == planned,
        Some((key, error)) => actual matches Err(e) && read_failure(e) == error &&
            performed.len() > 0 && performed.last() == key && performed.is_prefix_of(planned),
    }
}

pub(super) open spec fn step_refines<T,E,S:Trace>(observation: Observation<T,E>,
    actual: Result<T, E>, before: &S, after: &S, read_failure: spec_fn(E) -> Option<ReadFailure>,
) -> bool {
    &&& before.calls().is_prefix_of(after.calls())
    &&& after.terminal() is Some ==> before.calls().len() < after.calls().len()
    &&& refines((observation.0,before.calls() + observation.1),actual,after.calls(),after.terminal(),read_failure)
}

broadcast proof fn append_has_prefix(a: Seq<Request>, b: Seq<Request>)
    ensures a.is_prefix_of(#[trigger] (a + b)),
{
    assert(a =~= (a + b).take(a.len() as int));
}

broadcast proof fn prefix_transitive(a: Seq<Request>, b: Seq<Request>, c: Seq<Request>)
    requires #[trigger] a.is_prefix_of(b), #[trigger] b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert(a =~= c.take(a.len() as int));
}

pub(super) open spec fn observe<T,U,E>(read: Observation<T,E>, prior: Seq<Request>,
    next: spec_fn(T,Seq<Request>) -> Observation<U,E>,
) -> Observation<U,E> {
    let calls = prior + read.1;
    match read.0 { Ok(value) => next(value,calls), Err(e) => (Err(e),calls) }
}

pub(super) open spec fn terminated(names: Seq<u8>) -> bool {
    names.len() == 0 || (names.first() == 0 && names.last() == 0)
}

// The result and logical read prefix are two projections of one admission.
pub(super) open spec fn inspection<'a, S: Source<'a>>(
    s: &S, h: Declared, before: Seq<Request>,
) -> Observation<TableValues,S::Error> {
    table_steps!(spec, s, h, before)
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires source.ready(old(state)), old(state).terminal() is None,
    old(state).calls() == seq![(0u64,64u64)],
    source.section_file() == (header.section_offset,header.file_size),
    ensures source.ready(final(state)), r matches Ok(t) ==> t.headers.valid() && t.headers.size == header.file_size,
        final(state).terminal() is Some ==> old(state).calls().len() < final(state).calls().len(),
        refines(inspection(source,header,old(state).calls()),values(r),final(state).calls(),final(state).terminal(),|e| S::read_failure(e)),
))]
pub(super) fn tables<'a, S: Source<'a>>(
    source: &S,
    header: Declared,
    #[cfg(verus_keep_ghost)] state: &mut S::State,
) -> Result<Tables<'a>, S::Error> {
    proof! { broadcast use append_has_prefix, prefix_transitive; }
    table_steps!(exec, source, header, state)
}
