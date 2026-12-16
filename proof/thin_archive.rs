//! Prefix and extension laws for selecting physical thin archive members.

use super::*;

verus! {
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
}
