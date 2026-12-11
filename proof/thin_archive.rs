//! Physical thin-member selection and witnesses for acceptance and callback order.

use super::*;
use vstd::std_specs::cmp::PartialEqSpec;

verus! {
    // The standard set's insertion relation uses Rust equality. Array equality
    // examines all sixteen bytes, exactly the archive's physical-key relation.
    pub(super) proof fn inserted(before:&HashSet<[u8;16]>, after:&HashSet<[u8;16]>, key:[u8;16], fresh:bool)
        requires hash::obeys_key_model::<[u8;16]>(), hash::hash_set_wf(before),
            hash::hash_set_insert_ensures(before,after,key,fresh),
        ensures after@ == before@.insert(key), fresh == !before@.contains(key),
            forall|k:[u8;16]| k@ == key@ ==> #[trigger] after@.contains(k),
    {
        broadcast use hash::group_hash_axioms;
        reveal(vstd::laws_eq::obeys_concrete_eq);
        assert forall|x:[u8;16], y:[u8;16]| #[trigger] x.eq_spec(&y) <==> x == y by {
            if x.eq_spec(&y) { assert(x@ =~= y@); assert(x =~= y); }
        }
        assert(vstd::laws_eq::obeys_concrete_eq::<[u8;16]>());
        assert(hash::hash_set_inv(before));
        assert(after@ == before@.insert(key));
        assert forall|k:[u8;16]| k@ == key@ implies #[trigger] after@.contains(k) by { assert(k =~= key); }
    }

    // An ordinal observes exactly the same prefix when later members are appended.
    pub(super) proof fn same_prefix(a:Seq<layout::Member>, b:Seq<layout::Member>, image:Seq<u8>, n:int)
        requires 0 <= n <= a.len(), n <= b.len(), a.take(n) == b.take(n),
        ensures
            forall|k:Seq<u8>| #[trigger] earlier(a,image,n,k) == earlier(b,image,n,k),
            preceding_table(a,image,n) == preceding_table(b,image,n),
            forall|i:int| 0 <= i < n ==> #[trigger] valid_at(a,image,i) == valid_at(b,image,i)
                && retained(a,image)(i) == retained(b,image)(i),
    {
        assert forall|i:int| 0 <= i < n implies #[trigger] field_at(a,image,i) == field_at(b,image,i) by {
            assert(a[i] == a.take(n)[i]); assert(b[i] == b.take(n)[i]);
        }
        assert forall|i:int, key:Seq<u8>| 0 <= i <= n implies #[trigger] earlier(a,image,i,key) == earlier(b,image,i,key) by {
            if earlier(a,image,i,key) {
                let j = choose|j:int| 0 <= j < i && #[trigger] field_at(a,image,j) == key;
                assert(earlier(b,image,i,key));
            }
            if earlier(b,image,i,key) {
                let j = choose|j:int| 0 <= j < i && #[trigger] field_at(b,image,j) == key;
                assert(field_at(a,image,j) == field_at(b,image,j));
                assert(earlier(a,image,i,key));
            }
        }
        assert forall|i:int| 0 <= i <= n implies #[trigger] preceding_table(a,image,i) == preceding_table(b,image,i) by {
            if preceding_table(a,image,i) {
                let j = choose|j:int| 0 <= j < i && #[trigger] table_at(a,image,j);
                assert(field_at(a,image,j) == field_at(b,image,j));
                assert(table_at(b,image,j));
                assert(preceding_table(b,image,i));
            }
            if preceding_table(b,image,i) {
                let j = choose|j:int| 0 <= j < i && #[trigger] table_at(b,image,j);
                assert(field_at(a,image,j) == field_at(b,image,j));
                assert(table_at(a,image,j));
                assert(preceding_table(a,image,i));
            }
        }
        assert forall|i:int| 0 <= i < n implies #[trigger] valid_at(a,image,i) == valid_at(b,image,i)
            && retained(a,image)(i) == retained(b,image)(i) by {
            assert(a[i] == a.take(n)[i]); assert(b[i] == b.take(n)[i]);
        }
    }

    pub(super) proof fn append_member(log:Seq<layout::Member>, m:layout::Member, image:Seq<u8>)
        requires project(log,image).valid,
        ensures ({
            let p=project(log,image);
            let q=project(log.push(m),image);
            let field=raw_at(image,m.offset)@.take(16);
            let k=kind(field);
            let visit=ordinary(field) && !earlier(log,image,log.len() as int,field);
            &&& q.valid == (header::describes(raw_at(image,m.offset)@,m.declared,m.table) && !(k is Invalid)
                    && (k is Names ==> p.table is None) && (k is Reference ==> p.table is Some))
            &&& forall|key:Seq<u8>| #[trigger] earlier(log.push(m),image,log.len() as int+1,key) == (earlier(log,image,log.len() as int,key) || field == key)
            &&& q.entries == if log.len() < PROBE_HEADERS || visit {
                p.entries.push(Indexed {offset:m.offset,raw:raw_at(image,m.offset),visit})
            } else { p.entries }
            &&& q.valid ==> q.table == (if k is Names {Some(stored_range(m))} else {p.table})
        }),
    {
        let n=log.len() as int;
        let next=log.push(m);
        assert(log.take(n) =~= next.take(n));
        same_prefix(log,next,image,n);
        let old=project(log,image);
        let field=field_at(next,image,n);
        let old_names=retained(log,image);
        let names=retained(next,image);
        let ix=positions(next.len());
        ix.lemma_filter_map_take_succ(names,n);
        assert(ix.take(n) =~= positions(log.len()));
        assert(ix.take(n+1) =~= ix);
        assert forall|j:int| 0 <= j < n implies old_names(j) == #[trigger] names(j) by {
            assert(valid_at(log,image,j) == valid_at(next,image,j));
        }
        filter_agreement(positions(log.len()), old_names, names);
        assert forall|key:Seq<u8>| #[trigger] earlier(next,image,n+1,key) == (earlier(next,image,n,key) || field == key) by {
            if earlier(next,image,n+1,key) {
                let j=choose|j:int| 0 <= j < n+1 && #[trigger] field_at(next,image,j) == key;
                if j < n { assert(earlier(next,image,n,key)); }
            }
        }
        let p=old;
        let q=project(next,image);
        let k=kind(field);
        let visit=ordinary(field) && !earlier(log,image,n,field);
        assert forall|j:int| 0 <= j < n implies #[trigger] valid_at(next,image,j) by {
            assert(valid_at(log,image,j));
        }
        assert(q.valid == valid_at(next,image,n));
        assert(preceding_table(log,image,n) == (p.table is Some));
        assert(q.valid == (header::describes(raw_at(image,m.offset)@,m.declared,m.table) && !(k is Invalid)
                    && (k is Names ==> p.table is None) && (k is Reference ==> p.table is Some)));
        assert(q.entries == if log.len() < PROBE_HEADERS || visit {
                p.entries.push(Indexed {offset:m.offset,raw:raw_at(image,m.offset),visit})
            } else { p.entries });
        if q.valid && preceding_table(next,image,n+1) {
            let j=choose|j:int| 0 <= j < next.len() && #[trigger] table_at(next,image,j);
            assert(q.table == Some(stored_range(next[j])));
            if k is Names {
                if j < n { assert(preceding_table(next,image,n)); }
                assert(j==n); assert(next[j] == m); assert(q.table == Some(stored_range(m)));
            } else {
                assert(j<n); assert(log[j] == next[j]); assert(table_at(log,image,j));
                assert(preceding_table(log,image,n));
                let h=choose|h:int| 0 <= h < log.len() && #[trigger] table_at(log,image,h);
                if h<j { assert(preceding_table(log,image,j)); assert(valid_at(log,image,j)); }
                if j<h { assert(preceding_table(log,image,h)); assert(valid_at(log,image,h)); }
                assert(j==h);
                assert(p.table == Some(stored_range(log[h]))); assert(q.table == p.table);
            }
        } else if q.valid {
            if k is Names {assert(table_at(next,image,n)); assert(preceding_table(next,image,n+1));}
            assert(q.table is None);
            if preceding_table(log,image,n) {
                let h=choose|h:int| 0 <= h < n && #[trigger] table_at(log,image,h);
                assert(next[h]==log[h]); assert(table_at(next,image,h)); assert(preceding_table(next,image,n+1));
            }
            assert(p.table is None);
        }
        assert(q.valid ==> q.table == (if k is Names {Some(stored_range(m))} else {p.table}));
    }

    proof fn filter_agreement(ix:Seq<int>, f:spec_fn(int)->Option<Indexed>, g:spec_fn(int)->Option<Indexed>)
        requires forall|i:int| 0 <= i < ix.len() ==> #[trigger] f(ix[i]) == g(ix[i]),
        ensures ix.filter_map(f) == ix.filter_map(g),
        decreases ix.len(),
    {
        if ix.len()==0 { reveal(Seq::filter_map); } else {
            let n=ix.len()-1;
            filter_agreement(ix.take(n),f,g);
            ix.lemma_filter_map_take_succ(f,n);
            ix.lemma_filter_map_take_succ(g,n);
            assert(ix.take(n+1) =~= ix);
        }
    }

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
        reveal_with_fuel(layout::projected,3);
        assert(layout::members(image,8,128,true) == Some(log)) by {
            assert(seq![log[0]] + (seq![log[1]] + Seq::empty()) =~= log);
        }
        append_member(Seq::empty(),log[0],image);
        append_member(seq![log[0]],log[1],image);
        assert(seq![log[0]].push(log[1]) =~= log);
        read_at(image,8,sample_raw(b'a'));
        read_at(image,68,sample_raw(b'b'));
        assert(project(log,image).valid);
        reveal(wire);
    }
    #[verifier::rlimit(30)]
    proof fn two_paths<S:Source>(paths:Seq<Seq<u8>>, ok:bool)
        requires ({
            let entries = project(sample_log(), sample_image()).entries;
            let names = S::candidates(sample_image(),128, entries, 0, Seq::empty());
            &&& S::object_accepts(sample_image(),128, entries, 0, Seq::empty())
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
        let names = S::candidates(image,128,entries,0,Seq::empty());
        assert forall|i:int| 0 <= i < entries.len() && (#[trigger] entries[i]).visit implies resolution(entries[i],Seq::empty(),names) is Some
            by { assert(i==0 || i==1); }
        assert(image.subrange(0,0) =~= Seq::empty());
        assert(paths_valid(entries,Seq::empty(),names));
        assert(supported::<S>(image,8,128));
        if finished::<S>(image,8,128,paths,ok, true) {
            let t = choose|t:Table| #[trigger] index::from_range(image,None,&t) && delivery(entries,&t,S::candidates(image,128,entries,t.start,t.bytes@),paths,ok);
            assert(t.bytes@ =~= Seq::empty());
            assert(t.start == 0 && ok);
            assert(delivered(entries,2,&t,names,paths));
            let names_at = selected_name(t.bytes@,names);
            entries.lemma_filter_map_take_succ(names_at,0);
            entries.lemma_filter_map_take_succ(names_at,1);
            assert(entries.take(2) =~= entries);
        }
    }
}

// The dependency gate provides hash-checked source from the locked object crate.
#[cfg(pinned_archive)]
#[path = "archive_admission.rs"]
pub(crate) mod admission;
