//! Minimal validation that the vendored sound DEEP-ALI prover round-trips
//! in stark-stir-swarm and rejects a tampered trace.
use ark_goldilocks::Goldilocks as F;
use ark_ff::Zero;
use deep_ali::sound::Ext;
use deep_ali::sound::bound::{prove_bound, verify_bound, serialize_bound, BoundAir};

fn main() {
    let (n, blowup, queries, mask_deg, deg_bound) = (64usize, 32usize, 20usize, 56usize, 256usize);
    // one secret column, constant across rows; constraint nxt[0]-cur[0]=0 on rows 0..n-1
    let col = vec![F::from(7u64); n];
    let trace = vec![col];
    let groups: Vec<(usize, Vec<usize>)> = vec![(1, (0..n-1).collect())];
    let nxt_cols = [0usize];
    let air = BoundAir {
        n_trace: n, blowup, width: 1, secret_cols: 1, nxt_cols: &nxt_cols,
        groups: &groups, deg_bound, queries, mask_deg,
        coset: <F as ark_ff::FftField>::GENERATOR,
    };
    let eval_f = |cur: &[F], nxt: &[F]| vec![nxt[0] - cur[0]];
    let eval_e = |cur: &[Ext], nxt: &[Ext]| vec![nxt[0] - cur[0]];
    let ph = [1u8; 32]; let seed = [2u8; 32]; let ds = b"selftest";

    let proof = prove_bound(&air, &trace, ph, ds, &seed, eval_f, eval_e);
    let bytes = serialize_bound(&proof);
    let ok = verify_bound(&air, &proof, ph, ds, &[], eval_e).is_ok();
    println!("honest: verify={ok}, proof_bytes={}", bytes.len());
    assert!(ok, "honest proof must verify");

    // tamper: a trace that violates the transition at one row
    let mut bad_col = vec![F::from(7u64); n];
    bad_col[3] = F::from(8u64); // breaks nxt[0]-cur[0] at rows 2 and 3
    let bad_trace = vec![bad_col];
    let bad_proof = prove_bound(&air, &bad_trace, ph, ds, &seed, eval_f, eval_e);
    let bad_ok = verify_bound(&air, &bad_proof, ph, ds, &[], eval_e).is_ok();
    println!("tampered: verify={bad_ok}");
    assert!(!bad_ok, "SOUNDNESS BROKEN: tampered trace verified");
    let _ = F::zero();
    println!("=> vendored sound engine round-trips and rejects tampering in stark-stir-swarm");
}
