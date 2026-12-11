//! Pinned hashbrown triangular probe coverage and slot coordinates.

use vstd::arithmetic::div_mod::{
    lemma_add_mod_noop_right, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
    lemma_mod_mod, lemma_mod_multiples_vanish,
};
use vstd::arithmetic::power::pow;
use vstd::arithmetic::power2::{lemma_pow2_pos, lemma_pow2_unfold, pow2};
use vstd::bits::{lemma_low_bits_mask_values, lemma_usize_low_bits_mask_is_mod, low_bits_mask};
use vstd::prelude::*;

verus! {

pub open spec fn triangle(i: int) -> int { i * (i + 1) / 2 }
proof fn twice_triangle(i: int)
    ensures 2 * triangle(i) == i * (i + 1),
{
    lemma_fundamental_div_mod(i, 2);
    let q = i / 2;
    let r = i % 2;
    let t = q*(i+1)+r*(q+1);
    assert(r*r == r) by(nonlinear_arith) requires 0 <= r < 2, {}
    assert(i*(i+1) == 2*t) by(nonlinear_arith)
        requires i == 2*q+r, r*r == r, t == q*(i+1)+r*(q+1), {}
}

spec fn other_half(r: int, half: int) -> int {
    if r < half { r + half } else { r - half }
}

proof fn same_residue(x: int, y: int, half: int)
    requires 0 < half, 0 <= x < 2 * half, 0 <= y < 2 * half, x % half == y % half,
    ensures y == x || y == other_half(x, half),
{
    let a = if x < half { 0int } else { 1int };
    let b = if y < half { 0int } else { 1int };
    lemma_fundamental_div_mod_converse(x,half,a,x-a*half);
    lemma_fundamental_div_mod_converse(y,half,b,y-b*half);
}

proof fn reflection(i: int, half: int)
    requires 0 <= i < half,
    ensures triangle(2 * half - 1 - i) % (2 * half)
        == other_half(triangle(i) % (2 * half), half),
{
    let j = 2 * half - 1 - i;
    let a = triangle(i);
    let b = triangle(j);
    let q = half - 1 - i;
    let m = 2 * half;
    twice_triangle(i);
    twice_triangle(j);
    assert(b == a + half + q * m) by(nonlinear_arith)
        requires j == 2 * half - 1 - i, q == half - 1 - i, m == 2 * half,
            2 * a == i * (i + 1), 2 * b == j * (j + 1),
    {}
    lemma_mod_multiples_vanish(q, a + half, m);
    let r = a % m;
    lemma_add_mod_noop_right(half,a,m);
    lemma_fundamental_div_mod_converse(r+half,m,if r<half {0} else {1},other_half(r,half));
}

pub proof fn visit_group(level: nat, target: int) -> (i: int)
    requires 0 <= target < pow2(level),
    ensures 0 <= i < pow2(level), triangle(i) % (pow2(level) as int) == target,
    decreases level,
{
    if level == 0 {
        reveal(pow2);
        reveal(pow);
        assert(pow2(0) == 1);
        lemma_fundamental_div_mod_converse(0,1,0,0);
        0
    } else {
        lemma_pow2_unfold(level);
        let lower = (level - 1) as nat;
        let half = pow2(lower) as int;
        lemma_pow2_pos(lower);
        assert(pow2(level) == 2 * half);
        let i = visit_group(lower, target % half);
        let r = triangle(i) % (2 * half);
        lemma_mod_mod(triangle(i), half, 2);
        same_residue(r, target, half);
        if r == target { i } else {
            reflection(i, half);
            2 * half - 1 - i
        }
    }
}

// A control load begins at a primary bucket. For a short table, the region
// between the last primary control and the next group boundary is empty.
pub open spec fn control_lane(n:usize, width:usize, pos:usize, lane:usize) -> Option<usize> {
    let at = pos as int + lane;
    if n >= width { Some((at % (n as int)) as usize) }
    else if at < n { Some(at as usize) }
    else if at >= width { Some((at - width) as usize) }
    else { None }
}

pub open spec fn empty_lane(n:usize, width:usize, pos:usize, lane:usize, occupied:Set<usize>) -> bool {
    match control_lane(n,width,pos,lane) {
        Some(bucket) => !occupied.contains(bucket),
        None => true,
    }
}

pub proof fn short_table_lane(width:usize, n:usize, pos:usize, vacant:usize) -> (lane:usize)
    requires 0 < n < width, pos < n, vacant < n,
    ensures lane < width, control_lane(n,width,pos,lane) == Some(vacant),
{
    if vacant >= pos { (vacant - pos) as usize }
    else { (width as int + vacant - pos) as usize }
}

pub proof fn short_aligned_first_empty(width:usize, n:usize, occupied:Set<usize>, vacant:usize, first:usize)
    requires
        0 < n < width, vacant < n, !occupied.contains(vacant), first < width,
        empty_lane(n,width,0,first,occupied),
        forall|i:usize| i < first ==> !#[trigger] empty_lane(n,width,0,i,occupied),
    ensures first < n, !occupied.contains(first),
{
    assert(control_lane(n,width,0,vacant) == Some(vacant));
    assert(empty_lane(n,width,0,vacant,occupied));
    assert(first <= vacant);
}

proof fn triangle_step(i: int)
    ensures triangle(i + 1) == triangle(i) + i + 1,
{
    twice_triangle(i);
    twice_triangle(i + 1);
    assert(triangle(i + 1) == triangle(i) + i + 1) by(nonlinear_arith)
        requires
            2 * triangle(i) == i * (i + 1),
            2 * triangle(i + 1) == (i + 1) * (i + 2),
    {}
}

pub open spec fn probe_pos(start: int, step: int, width: int, buckets: int) -> int {
    (start + triangle(step) * width) % buckets
}

pub proof fn visit_bucket(level: nat, width: int, start: int, vacant: int) -> (witness:(int,int))
    requires width > 0, 0 <= start < pow2(level) * width, 0 <= vacant < pow2(level) * width,
    ensures
        0 <= witness.0 < pow2(level), 0 <= witness.1 < width,
        (probe_pos(start,witness.0,width,pow2(level) * width) + witness.1)
            % (pow2(level) * width) == vacant,
{
    lemma_pow2_pos(level);
    let groups = pow2(level) as int;
    let n = groups * width;
    assert(n > 0) by(nonlinear_arith) requires groups > 0, width > 0, n == groups * width, {}
    let delta = (vacant - start) % n;
    let shift = delta / width;
    let lane = delta % width;
    lemma_fundamental_div_mod(delta,width);
    assert(0 <= shift < groups) by(nonlinear_arith)
        requires
            0 <= delta < n, shift == delta / width, 0 <= lane < width,
            delta == width * shift + lane, n == groups * width, width > 0,
    {}
    let i = visit_group(level,shift);
    let t = triangle(i);
    let a = t / groups;
    let b = (vacant - start) / n;
    lemma_fundamental_div_mod(t,groups);
    lemma_fundamental_div_mod(vacant-start,n);
    assert(start+t*width+lane == n*(a-b)+vacant) by(nonlinear_arith)
        requires
            n == groups * width,
            t == groups * a + shift,
            vacant-start == n*b+delta,
            delta == width*shift+lane,
    {}
    lemma_fundamental_div_mod_converse(start+t*width+lane,n,a-b,vacant);
    lemma_add_mod_noop_right(lane,start+t*width,n);
    (i,lane)
}

pub proof fn visit_vacancy(group_level:nat, n:usize, width:usize, start:usize, vacant:usize)
    -> (witness:(int,usize))
    requires 0 < n, 0 < width, start < n, vacant < n,
        n >= width ==> n == pow2(group_level) * width,
    ensures
        0 <= witness.0 < (if n < width { 1int } else { pow2(group_level) as int }),
        witness.1 < width,
        control_lane(n,width,probe_pos(start as int,witness.0,width as int,n as int) as usize,witness.1)
            == Some(vacant),
{
    if n < width {
        lemma_fundamental_div_mod_converse(start as int,n as int,0,start as int);
        assert(probe_pos(start as int,0,width as int,n as int) == start);
        let lane = short_table_lane(width,n,start,vacant);
        (0,lane)
    } else {
        let (step,lane) = visit_bucket(group_level,width as int,start as int,vacant as int);
        let pos = probe_pos(start as int,step,width as int,n as int);
        assert(0 <= pos < n);
        assert((pos + lane) % (n as int) == vacant);
        assert(control_lane(n,width,pos as usize,lane as usize) == Some(vacant));
        (step,lane as usize)
    }
}

pub struct Probe {
    pub pos: usize,
    pub stride: usize,
}

pub fn start_probe(hash:u64, bucket_mask:usize, Ghost(level):Ghost<nat>, Ghost(width):Ghost<int>)
    -> (probe:Probe)
    requires level < usize::BITS, bucket_mask < usize::MAX,
        bucket_mask + 1 == pow2(level),
    ensures probe.stride == 0, probe.pos == ((hash as usize) as int) % (pow2(level) as int),
        probe.pos <= bucket_mask,
        probe.pos == probe_pos(probe.pos as int,0,width,pow2(level) as int),
{
    let probe = native!("probe_start");
    proof {
        lemma_pow2_pos(level);
        lemma_low_bits_mask_values();
        lemma_usize_low_bits_mask_is_mod(hash as usize,level);
        assert(bucket_mask == low_bits_mask(level) as usize);
        assert(probe.pos == ((hash as usize) & bucket_mask));
        assert(probe.pos == (hash as usize) % (pow2(level) as usize));
        assert(pow2(level) as usize as int == pow2(level) as int);
        assert(probe.pos as int == (hash as usize as int) % (pow2(level) as int));
        lemma_fundamental_div_mod_converse(probe.pos as int,pow2(level) as int,0,probe.pos as int);
    }
    probe
}

pub fn move_next(probe: &mut Probe, bucket_mask: usize, width: usize,
    Ghost(level): Ghost<nat>, Ghost(start): Ghost<int>, Ghost(step): Ghost<int>)
    requires
        width > 0, level < usize::BITS,
        bucket_mask + 1 == pow2(level),
        0 <= start < pow2(level),
        step >= 0, old(probe).stride == step * width,
        old(probe).stride <= bucket_mask,
        old(probe).pos == probe_pos(start,step,width as int,pow2(level) as int),
        2 * bucket_mask + width <= usize::MAX,
    ensures
        final(probe).stride == (step+1) * width,
        final(probe).pos == probe_pos(start,step+1,width as int,pow2(level) as int),
{
    let ghost before = *probe;
    let ghost n = pow2(level) as int;
    let ghost x = start+triangle(step)*(width as int);
    let ghost added = before.pos as int+(step+1)*(width as int);
    let ghost q = x/n;
    proof {
        lemma_pow2_pos(level);
        triangle_step(step);
        lemma_fundamental_div_mod(x,n);
        lemma_low_bits_mask_values();
    }
    let ghost advance = (step+1)*(width as int);
    proof {
        assert(x+advance == n*q+added) by(nonlinear_arith)
            requires n == pow2(level), x == n*q+before.pos, added == before.pos+advance,
        {}
        lemma_mod_multiples_vanish(q,added,n);
        assert(start + triangle(step+1)*(width as int) == x+advance) by(nonlinear_arith)
            requires triangle(step+1) == triangle(step)+step+1,
                x == start+triangle(step)*(width as int), advance == (step+1)*(width as int),
        {}
        assert(advance == before.stride + width) by(nonlinear_arith)
            requires before.stride == step * width, advance == (step+1)*(width as int),
        {}
        assert(before.pos <= bucket_mask);
        assert(0 <= added <= usize::MAX);
    }
    native!("probe_move");
    proof {
        lemma_usize_low_bits_mask_is_mod(added as usize, level);
    }
}

}
