//! ELF admission from the header, version policy and positioned observations.

use super::elf::{Headers, ObjectRow, Tables};
#[cfg(verus_keep_ghost)]
use super::metadata_cache::history::ReadFailure;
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
                refines(self.identified(), seq![(0u64, 64u64)], r,
                    final(state).calls(), final(state).terminal(), |e| Self::Observed::read_failure(e)),
                r matches Ok(h) ==> h.source.ready(final(state)),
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

type ObservedTables<'a, S> = Tables<'a, <<S as Start<'a>>::Observed as Source<'a>>::Raw>;

verus! {

pub(super) struct PolicyVisit {
    pub fields: ElfHeaderVersion,
    pub accepted: bool,
    pub before: Seq<Request>,
}

pub(super) open spec fn policy_visit<'a,S:Start<'a>>(start:S, calls:Seq<Request>, terminal:Terminal)
    -> Option<PolicyVisit> {
    if start.size() < 64 || (calls.len() == 1 && terminal is Some) { None }
    else if let Ok(h) = start.identified() {
        if h.version.version > 1 {
            Some(PolicyVisit { fields:h.version, accepted:start.policy(h.version), before:seq![(0u64,64u64)] })
        } else { None }
    } else { None }
}

pub(super) open spec fn admission<'a, S: Start<'a>>(start: S) -> Result<ObservedTables<'a, S>, S::Error> {
    if start.size() < 64 { Err(S::diagnostic(Rejection::Malformed)) }
    else { match start.identified() {
        Err(error) => Err(error),
        Ok(h) => if h.version.version == 0 { Err(S::diagnostic(Rejection::Malformed)) }
        else if h.version.version != 1 && !start.policy(h.version) {
            Err(S::diagnostic(Rejection::UnsupportedVersion))
        } else { inspect(&h.source, h.declared) },
    } }
}

pub(super) open spec fn admission_reads<'a, S: Start<'a>>(start: S) -> Seq<Request> {
    if start.size() < 64 { Seq::empty() } else {
        let header = seq![(0u64, 64u64)];
        match start.identified() {
            Ok(h) if h.version.version == 1 || h.version.version > 1 && start.policy(h.version) =>
                through(&h.source, inspection(&h.source, h.declared).1, header),
            _ => header,
        }
    }
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start.ready(old(state)), old(state).calls() == Seq::empty(), old(state).terminal() is None,
        old(visit)@ is None,
    ensures start.ready(final(state)), final(visit)@ == policy_visit(start,final(state).calls(),final(state).terminal()),
        refines(admission(start), admission_reads(start), r,
        final(state).calls(), final(state).terminal(), |e| S::Observed::read_failure(e)),
))]
pub(super) fn admit<'a, S: Start<'a>>(
    start: S,
    #[cfg(verus_keep_ghost)] state: &mut <S::Observed as Source<'a>>::State,
    #[cfg(verus_keep_ghost)] visit: &mut Ghost<Option<PolicyVisit>>,
) -> Result<ObservedTables<'a, S>, S::Error> {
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
    proof_decl! { let ghost header_calls = state.calls(); }
    let result = tables(
        &header.source,
        header.declared,
        #[cfg(verus_keep_ghost)]
        state,
    );
    proof! {
        initial.observed_ready(state);
        let stage = inspection(&header.source, header.declared).1;
        plan_prepend(&header.source, stage, header_calls);
    }
    result
}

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
            type State: Trace;
            spec fn ready(&self, state: &Self::State) -> bool;
            spec fn reads(&self, phase: Phase) -> Seq<Request>;
            spec fn read_failure(error: Self::Error) -> Option<ReadFailure>;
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
        fn sections(&self, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<&'a [Self::Raw], Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
            ensures self.ready(final(state)), r matches Ok(rows) ==> 64 * rows.len() <= u64::MAX,
                phase_refines(self.section_rows(), self.reads(Phase::Sections), r, old(state), final(state), |e| Self::read_failure(e)),
        }
        fn name_index(&self, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<usize, Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
            ensures self.ready(final(state)),
                phase_refines(self.index(), self.reads(Phase::NameIndex), r, old(state), final(state), |e| Self::read_failure(e)),
        }
        fn kind(&self, row: &Self::Raw) -> (r: RowKind) { ensures r == self.row_kind(row), }
        fn strings(&self, row: &Self::Raw, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<&'a [u8], Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
                self.section_rows() matches Ok(rows) && self.index() matches Ok(i) &&
                i < rows.len() && *row == rows@[i as int],
            ensures self.ready(final(state)),
                phase_refines(self.string_bytes(row), self.reads(Phase::Strings), r, old(state), final(state), |e| Self::read_failure(e)),
        }
        fn program_count(&self, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<u32, Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
            ensures self.ready(final(state)),
                phase_refines(self.resolved_program_count(), self.reads(Phase::ProgramCount), r, old(state), final(state), |e| Self::read_failure(e)),
        }
        fn programs(&self, #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<u64, Self::Error>) {
            requires self.ready(old(state)), old(state).terminal() is None,
            ensures self.ready(final(state)),
                phase_refines(self.program_bytes(), self.reads(Phase::Programs), r, old(state), final(state), |e| Self::read_failure(e)),
        }
        fn malformed(&self) -> (r: Self::Error) { ensures r == Self::format_error(), }
        fn compressed_names(&self) -> (r: Self::Error) { ensures r == Self::compressed_names_error(), }
    }
}

verus! {

pub(super) type Request = (u64, u64);
pub(super) type Terminal = Option<(Request, ReadFailure)>;

pub(super) trait Trace {
    spec fn calls(&self) -> Seq<Request>;
    spec fn terminal(&self) -> Terminal;
}

// The wire denotation supplies the result and ordered requests when no
// physical read fails. A failure shortens that plan at its observed request.
pub(super) open spec fn refines<T, E>(expected: Result<T, E>, planned: Seq<Request>,
    actual: Result<T, E>, performed: Seq<Request>, terminal: Terminal,
    read_failure: spec_fn(E) -> Option<ReadFailure>,
) -> bool {
    match terminal {
        None => actual == expected && performed == planned,
        Some((key, error)) => actual matches Err(e) && read_failure(e) == Some(error) &&
            performed.len() > 0 && performed.last() == key && performed.is_prefix_of(planned),
    }
}

pub(super) open spec fn phase_refines<T, E, S: Trace>(expected: Result<T, E>, planned: Seq<Request>,
    actual: Result<T, E>, before: &S, after: &S, read_failure: spec_fn(E) -> Option<ReadFailure>,
) -> bool {
    &&& before.calls().is_prefix_of(after.calls())
    &&& after.terminal() is Some ==> before.calls().len() < after.calls().len()
    &&& refines(expected, before.calls() + planned, actual, after.calls(), after.terminal(), read_failure)
}

pub(super) enum Phase { Sections, NameIndex, Strings, ProgramCount, Programs }

pub(super) open spec fn through<'a, S: Source<'a>>(s: &S, phase: nat, first: Seq<Request>) -> Seq<Request> {
    let rows = if phase >= 1 { first + s.reads(Phase::Sections) } else { first };
    let index = if phase >= 2 { rows + s.reads(Phase::NameIndex) } else { rows };
    let names = if phase >= 3 { index + s.reads(Phase::Strings) } else { index };
    let count = if phase >= 4 { names + s.reads(Phase::ProgramCount) } else { names };
    if phase >= 5 { count + s.reads(Phase::Programs) } else { count }
}

broadcast proof fn append_assoc(a: Seq<Request>, b: Seq<Request>, c: Seq<Request>)
    ensures #[trigger] (a + (b + c)) == (a + b) + c,
{ assert((a + (b + c)) =~= (a + b) + c); }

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

proof fn plan_prefix<'a, S: Source<'a>>(s: &S, earlier: nat, later: nat, first: Seq<Request>)
    requires earlier <= later <= 5,
    ensures through(s, earlier, first).is_prefix_of(through(s, later, first)),
    decreases later,
{
    broadcast use append_has_prefix, prefix_transitive;
    if earlier < later {
        plan_prefix(s, earlier, (later - 1) as nat, first);
    }
}

broadcast proof fn plan_prepend<'a, S: Source<'a>>(s: &S, stage: nat, first: Seq<Request>)
    ensures #[trigger] (first + through(s, stage, Seq::empty())) == through(s, stage, first),
{
    broadcast use append_assoc;
    assert(first + Seq::<Request>::empty() =~= first);
}

pub(super) open spec fn terminated(names: Seq<u8>) -> bool {
    names.len() == 0 || (names.first() == 0 && names.last() == 0)
}

// Each result depends on the first missing observation in file order.
// The names and section rows stay borrowed from the observations that admitted them.
pub(super) open spec fn inspect<'a, S: Source<'a>>(s: &S, h: Declared) -> Result<Tables<'a, S::Raw>, S::Error> {
    inspection(s, h).0
}

pub(super) open spec fn inspection<'a, S: Source<'a>>(s: &S, h: Declared) -> (Result<Tables<'a, S::Raw>, S::Error>, nat) {
    if h.header_size < 64 || h.direct_sections >= 0xff00 { (Err(S::format_error()), 0) }
    else { match s.section_rows() {
        Err(e) => (Err(e), 1),
        Ok(rows) => if rows.len() == 0 || s.row_kind(&rows[0]).kind != 0 { (Err(S::format_error()), 1) }
        else { match s.index() {
            Err(e) => (Err(e), 2),
            Ok(i) => if !(0 < i < rows.len()) || s.row_kind(&rows[i as int]).kind != 3 { (Err(S::format_error()), 2) }
            else if s.row_kind(&rows[i as int]).compressed { (Err(S::compressed_names_error()), 2) }
            else { match s.string_bytes(&rows[i as int]) {
                Err(e) => (Err(e), 3),
                Ok(names) => if !terminated(names@) { (Err(S::format_error()), 3) } else {
                    match s.resolved_program_count() {
                        Err(e) => (Err(e), 4),
                        Ok(n) => if (h.program_offset != 0) != (n > 0) { (Err(S::format_error()), 4) }
                        else { match s.program_bytes() {
                            Err(e) => (Err(e), 5),
                            Ok(bytes) => (Ok(Tables {headers: Headers {
                                size: h.file_size,
                                header_size: h.header_size,
                                section_headers: (h.section_offset, (64 * rows.len()) as u64),
                                program_headers: (h.program_offset, bytes),
                            }, rows, names}), 5),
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

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires source.ready(old(state)), old(state).terminal() is None,
    ensures source.ready(final(state)), phase_refines(inspect(source, header),
        through(source, inspection(source, header).1, Seq::empty()), r, old(state), final(state), |e| S::read_failure(e)),
))]
pub(super) fn tables<'a, S: Source<'a>>(
    source: &S,
    header: Declared,
    #[cfg(verus_keep_ghost)] state: &mut S::State,
) -> Result<Tables<'a, S::Raw>, S::Error> {
    proof_decl! { let ghost first = state.calls(); }
    proof! { broadcast use prefix_transitive, plan_prepend; }
    if header.header_size < 64 || header.direct_sections >= 0xff00 {
        return Err(source.malformed());
    }
    proof! { plan_prefix(source, 1, inspection(source, header).1, first); }
    let rows = source.sections(
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    if rows.is_empty() || source.kind(&rows[0]).kind != 0 {
        return Err(source.malformed());
    }
    proof! { plan_prefix(source, 2, inspection(source, header).1, first); }
    let index = source.name_index(
        #[cfg(verus_keep_ghost)]
        state,
    )?;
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
    proof! { plan_prefix(source, 3, inspection(source, header).1, first); }
    let names = source.strings(
        names,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    if !names.is_empty() && (names[0] != 0 || names[names.len() - 1] != 0) {
        return Err(source.malformed());
    }
    proof! { plan_prefix(source, 4, inspection(source, header).1, first); }
    if (header.program_offset == 0)
        != (source.program_count(
            #[cfg(verus_keep_ghost)]
            state,
        )? == 0)
    {
        return Err(source.malformed());
    }
    proof! { plan_prefix(source, 5, inspection(source, header).1, first); }
    let programs = source.programs(
        #[cfg(verus_keep_ghost)]
        state,
    )?;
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
