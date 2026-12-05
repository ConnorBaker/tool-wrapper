//! Concrete witnesses for thin-archive acceptance and callback order.

use super::*;

verus! {
    // Two GNU thin headers with different full-width names and a zero-size field.
    spec fn sample_raw(ch: u8) -> Raw {
        [
            ch, ch, ch, ch, ch, ch, ch, ch, ch, ch, ch, ch, ch, ch, ch, ch,
            32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
            32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
            48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 96, 10,
        ]
    }

    spec fn sample_log() -> Seq<layout::Member> {
        seq![layout::Member { offset: 8, declared: 0, table: false },
             layout::Member { offset: 68, declared: 0, table: false }]
    }
    spec fn sample_image() -> Seq<u8> { b"!<thin>\n"@ + sample_raw(b'a')@ + sample_raw(b'b')@ }

    proof fn no_trailing_space(field:Seq<u8>)
        requires field.len() > 0, !header::space(field.last()),
        ensures header::trim_end(field) == field.len(),
    {
        assert(header::trimmed(field,field.len() as int));
        let n = header::trim_end(field);
        assert(header::trimmed(field,n));
        if n < field.len() { assert(header::space(field[field.len()-1])); }
    }

    spec fn zero_size_field() -> Seq<u8> { Seq::new(10, |_| b'0') }

    proof fn sample_header(ch:u8)
        requires ch == b'a' || ch == b'b',
        ensures ({
            let raw = sample_raw(ch)@;
            let field = raw.take(16);
            &&& header::describes(raw,0,false) && header::decoded(raw) == Some((0u64,false))
            &&& kind(field) is Ordinary && index::nested_offset(field) is None
            &&& index::named(field,Seq::empty(),field)
        }),
    {
        let raw = sample_raw(ch);
        let field = raw@.take(16);
        let size = raw@.subrange(48,58);
        assert(size =~= zero_size_field());
        assert(crate::decimal::number(zero_size_field()) == 0) by (compute_only);
        assert forall|i:int| 0 <= i < 10 implies 48 <= #[trigger] size[i] <= 57 by {}
        no_trailing_space(field);
        no_trailing_space(size);
        assert(field.take(16) =~= field);
        assert(size.take(10) =~= size);
        assert forall|i:int| 0 <= i < 16 implies #[trigger] field[i] == ch by {}
        field.index_of_first_ensures(b' ');
        assert(field.take(field.len() as int) =~= field);
    }

    proof fn sample_layout()
        ensures wire(sample_log(),sample_image(),8,128), {
            let plan = project(sample_log(),sample_image());
            &&& plan.table is None
            &&& plan.entries.len() == 2 && plan.entries[0].visit && plan.entries[1].visit
            &&& plan.entries[0].offset == 8 && plan.entries[0].raw == sample_raw(b'a')
            &&& plan.entries[1].offset == 68 && plan.entries[1].raw == sample_raw(b'b')
        },
    {
        let log = sample_log();
        let image = sample_image();
        sample_header(b'a');
        sample_header(b'b');
        assert(sample_raw(b'a')@.take(16) != sample_raw(b'b')@.take(16)) by { assert(sample_raw(b'a')@[0] != sample_raw(b'b')@[0]); }
        assert(image.subrange(8,68) =~= sample_raw(b'a')@ && image.subrange(68,128) =~= sample_raw(b'b')@);
        reveal_with_fuel(layout::trajectory,3);
        assert(layout::members(image,8,128,true) == Some(log)) by {
            assert(seq![log[0]] + (seq![log[1]] + Seq::empty()) =~= log);
        }
        reveal_with_fuel(project,3);
        read_at(image,8,sample_raw(b'a'));
        read_at(image,68,sample_raw(b'b'));
        assert(project(log,image).valid);
        reveal(wire);
    }
    proof fn delivered_pair(entries:Seq<Indexed>, table:&Table, candidates:spec_fn(u64)->Option<Seq<u8>>,
        paths:Seq<Seq<u8>>, first:Seq<u8>, second:Seq<u8>)
        requires entries.len() == 2, entries[0].visit, entries[1].visit,
            resolution(entries[0],table.bytes@,candidates) == Some(first),
            resolution(entries[1],table.bytes@,candidates) == Some(second),
            delivered(entries,table,candidates,paths),
        ensures paths == seq![first,second],
    {
        reveal_with_fuel(delivered,3);
        assert(paths =~= seq![first,second]);
    }

    #[verifier::rlimit(30)]
    proof fn two_paths<S:Source>(paths:Seq<Seq<u8>>, ok:bool)
        requires ({
            let entries = project(sample_log(), sample_image()).entries;
            let names = S::candidates(128, entries, 0, Seq::empty());
            &&& S::object_accepts(128, entries, 0, Seq::empty())
            &&& names(8) == Some(sample_raw(b'a')@.take(16))
            &&& names(68) == Some(sample_raw(b'b')@.take(16))
        }),
        ensures supported::<S>(sample_image(),8,128),
            finished::<S>(sample_image(),8,128,paths,ok, true) ==>
                ok && paths == seq![sample_raw(b'a')@.take(16),sample_raw(b'b')@.take(16)],
    {
        let log = sample_log();
        let image = sample_image();
        reveal(wire);
        sample_layout();
        sample_header(b'a');
        sample_header(b'b');
        let entries = project(log,image).entries;
        let names = S::candidates(128,entries,0,Seq::empty());
        assert forall|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).visit implies usable(entries[i],Seq::empty(),names)
            by { assert(i==0 || i==1); }
        assert(image.subrange(0,0) =~= Seq::empty());
        assert(paths_valid(entries,Seq::empty(),names));
        assert(supported::<S>(image,8,128));
        if finished::<S>(image,8,128,paths,ok, true) {
            let t = choose|t:Table| #[trigger] index::from_range(image,None,&t) && delivery(entries,&t,S::candidates(128,entries,t.start,t.bytes@),paths,ok);
            assert(t.bytes@ =~= Seq::empty());
            assert(t.start == 0 && ok);
            assert(delivered(entries,&t,names,paths));
            delivered_pair(entries,&t,names,paths,sample_raw(b'a')@.take(16),sample_raw(b'b')@.take(16));
        }
    }
}

// The dependency gate provides hash-checked source from the locked object crate.
#[cfg(pinned_archive)]
#[path = "archive_admission.rs"]
mod admission;
