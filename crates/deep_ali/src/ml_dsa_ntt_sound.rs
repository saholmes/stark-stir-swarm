//! Field-generic (sound-prover) ML-DSA chained-NTT sub-AIR.
//!
//! The base `ml_dsa_ntt_chained_air::eval_per_row` is deeply ROW-indexed:
//! `butterfly_schedule(row)` chooses the twiddle `ζ` and the two state
//! cells `(j, j+len)` the butterfly operates on, and the constraint reads
//! `cur[col_state(j)]` for a per-row `j`.  The sound DEEP quotient
//! evaluates the constraint at an out-of-domain point `z` where there is
//! no row index, so a single row-indexed evaluator cannot be used.
//!
//! This module re-architects the butterfly so the per-row schedule is
//! carried by PUBLIC COLUMNS (the schedule is public — the verifier knows
//! `butterfly_schedule`), exactly as Ed25519's SHA-512 lifted its round
//! constants to columns:
//!
//!   * `zeta`              — the row's twiddle ζ (1 public column);
//!   * `lo[0..N]`/`hi[0..N]`— one-hot selectors for the butterfly's low
//!     and high state cells (`lo[j]=1`, `hi[j+len]=1`), 2N public columns;
//!   * `AL, AH, NL, NH`    — four dedicated secret operand columns: the
//!     low/high inputs (from the current state) and outputs (next state).
//!
//! All constraints are then over FIXED columns, degree ≤ 2:
//!
//!   routing (bind operands to the selected state cells):
//!     AL − Σ_i lo_i·cur[state_i] = 0        AH − Σ_i hi_i·cur[state_i] = 0
//!     NL − Σ_i lo_i·nxt[state_i] = 0        NH − Σ_i hi_i·nxt[state_i] = 0
//!   butterfly (on the fixed operand columns):
//!     ζ·AH − t − k_mul·q = 0
//!     AL + t − NL − k_add·q = 0
//!     AL − t − NH + k_sub·q = 0
//!     k_add·(k_add−1) = 0     k_sub·(k_sub−1) = 0
//!   passthrough (every unselected cell is unchanged):
//!     (1 − lo_i − hi_i)·(nxt[state_i] − cur[state_i]) = 0   for each i
//!
//! Wrapped in `BoundAir` (masking + blinder = ZK), this gives a
//! trace-bound, zero-knowledge proof that the committed state evolves by
//! the canonical FIPS-204 NTT.  It is the shared kernel of the INTT
//! sub-AIR (4 chained instances) and V17's Region C.
#![allow(non_snake_case)]

use ark_ff::Field;
use ark_goldilocks::Goldilocks as F;
use core::ops::{Add, Mul, Sub};

use crate::sound::Ext;
use crate::tower_field::TowerField;

use crate::ml_dsa::params::{N, Q};
use crate::ml_dsa_ntt::compute_zetas;
use crate::ml_dsa_ntt_chained_air::{
    butterfly_schedule, col_state, fill_trace as base_fill_trace, BUTTERFLIES_PER_NTT, COL_K_ADD,
    COL_K_MUL, COL_K_SUB, COL_T, WIDTH as BASE_WIDTH,
};

pub use crate::ml_dsa_coeff_sound::MlDsaAlg;

// ── Column layout ─────────────────────────────────────────────────────
// Secret:  state[0..N] | T,K_MUL,K_ADD,K_SUB (= BASE_WIDTH) | AL,AH,NL,NH
pub const COL_AL: usize = BASE_WIDTH; // N+4
pub const COL_AH: usize = BASE_WIDTH + 1;
pub const COL_NL: usize = BASE_WIDTH + 2;
pub const COL_NH: usize = BASE_WIDTH + 3;
pub const SECRET_COLS: usize = BASE_WIDTH + 4; // N+8
// Public:  zeta | lo[0..N] | hi[0..N]
pub const OFF_ZETA: usize = SECRET_COLS;
pub const OFF_LO: usize = SECRET_COLS + 1;
pub const OFF_HI: usize = SECRET_COLS + 1 + N;
pub const WIDTH: usize = SECRET_COLS + 1 + 2 * N; // 3N+9
pub const NUM_CONSTRAINTS: usize = 5 + 4 + N; // butterfly + routing + passthrough

pub struct NttConsts<A> {
    zero: A,
    one: A,
    q: A,
}
impl<A: MlDsaAlg> NttConsts<A> {
    pub fn new() -> Self {
        NttConsts { zero: A::embed(F::ZERO), one: A::embed(F::ONE), q: A::embed(F::from(Q as u64)) }
    }
}
impl<A: MlDsaAlg> Default for NttConsts<A> {
    fn default() -> Self {
        Self::new()
    }
}

/// UNGATED field-generic chained-NTT constraints (butterfly + routing +
/// passthrough), emitted every row; `ntt_sound_groups` gates them to the
/// active butterfly rows.
pub fn eval_ntt_sound_g<A: MlDsaAlg>(cur: &[A], nxt: &[A], k: &NttConsts<A>) -> Vec<A> {
    let mut out = Vec::with_capacity(NUM_CONSTRAINTS);

    let zeta = cur[OFF_ZETA];
    let AL = cur[COL_AL];
    let AH = cur[COL_AH];
    let NL = cur[COL_NL];
    let NH = cur[COL_NH];
    let t = cur[COL_T];
    let k_mul = cur[COL_K_MUL];
    let k_add = cur[COL_K_ADD];
    let k_sub = cur[COL_K_SUB];

    // Butterfly (5) on fixed operand columns.
    out.push(zeta * AH - t - k_mul * k.q);
    out.push(AL + t - NL - k_add * k.q);
    out.push(AL - t - NH + k_sub * k.q);
    out.push(k_add * (k_add - k.one));
    out.push(k_sub * (k_sub - k.one));

    // Routing (4): bind operands to the selected state cells.
    let mut al_sel = k.zero;
    let mut ah_sel = k.zero;
    let mut nl_sel = k.zero;
    let mut nh_sel = k.zero;
    for i in 0..N {
        let lo = cur[OFF_LO + i];
        let hi = cur[OFF_HI + i];
        al_sel = al_sel + lo * cur[col_state(i)];
        ah_sel = ah_sel + hi * cur[col_state(i)];
        nl_sel = nl_sel + lo * nxt[col_state(i)];
        nh_sel = nh_sel + hi * nxt[col_state(i)];
    }
    out.push(AL - al_sel);
    out.push(AH - ah_sel);
    out.push(NL - nl_sel);
    out.push(NH - nh_sel);

    // Passthrough (N): every unselected cell is unchanged.
    for i in 0..N {
        let lo = cur[OFF_LO + i];
        let hi = cur[OFF_HI + i];
        out.push((k.one - lo - hi) * (nxt[col_state(i)] - cur[col_state(i)]));
    }

    debug_assert_eq!(out.len(), NUM_CONSTRAINTS);
    out
}

/// One group: all constraints gated to the butterfly transition rows
/// `0..BUTTERFLIES_PER_NTT` (padding/output rows unconstrained).
pub fn ntt_sound_groups() -> Vec<(usize, Vec<usize>)> {
    vec![(NUM_CONSTRAINTS, (0..BUTTERFLIES_PER_NTT).collect())]
}

/// The two public schedule columns `lo`/`hi` (one-hot over state cells)
/// and `zeta`, on the trace domain of `height` rows.  Returned in the
/// order `verify_bound` expects: `public_cols[k]` = column `SECRET_COLS+k`.
pub fn public_columns(height: usize) -> Vec<Vec<F>> {
    let zetas = compute_zetas();
    let mut zeta = vec![F::ZERO; height];
    let mut lo = vec![vec![F::ZERO; height]; N];
    let mut hi = vec![vec![F::ZERO; height]; N];
    for r in 0..BUTTERFLIES_PER_NTT.min(height) {
        let (j, len, kz) = butterfly_schedule(r);
        zeta[r] = F::from(zetas[kz] as u64);
        lo[j][r] = F::ONE;
        hi[j + len][r] = F::ONE;
    }
    let mut cols = Vec::with_capacity(1 + 2 * N);
    cols.push(zeta);
    cols.extend(lo);
    cols.extend(hi);
    cols
}

/// Build the full sound trace (secret state+workspace+operands, then the
/// public schedule columns appended) for one NTT over `input`.
pub fn build_trace(input: &[u32; N], height: usize) -> Vec<Vec<F>> {
    assert!(height >= BUTTERFLIES_PER_NTT + 1 && height.is_power_of_two());
    // Base fill gives state[0..N] + T,K_MUL,K_ADD,K_SUB.
    let mut base: Vec<Vec<F>> = (0..BASE_WIDTH).map(|_| vec![F::ZERO; height]).collect();
    base_fill_trace(&mut base, height, input);

    let mut trace: Vec<Vec<F>> = Vec::with_capacity(WIDTH);
    trace.extend(base); // state + workspace (BASE_WIDTH cols)
    // AL,AH,NL,NH operand columns.
    let mut al = vec![F::ZERO; height];
    let mut ah = vec![F::ZERO; height];
    let mut nl = vec![F::ZERO; height];
    let mut nh = vec![F::ZERO; height];
    for r in 0..BUTTERFLIES_PER_NTT {
        let (j, len, _) = butterfly_schedule(r);
        al[r] = trace[col_state(j)][r];
        ah[r] = trace[col_state(j + len)][r];
        nl[r] = trace[col_state(j)][r + 1];
        nh[r] = trace[col_state(j + len)][r + 1];
    }
    trace.push(al);
    trace.push(ah);
    trace.push(nl);
    trace.push(nh);
    // Public schedule columns.
    trace.extend(public_columns(height));
    debug_assert_eq!(trace.len(), WIDTH);
    trace
}

/// Rows occupied by one NTT instance (1024 butterflies + 1 output row).
pub const ROWS_PER_INSTANCE: usize = BUTTERFLIES_PER_NTT + 1; // 1025

// ── Multi-instance (INTT sub-AIR = K chained NTTs in one trace) ───────

/// Public schedule columns for `instances` NTTs stacked at
/// `ROWS_PER_INSTANCE`-row blocks (the INTT sub-AIR proves one forward
/// NTT per coefficient vector `k`).
pub fn public_columns_multi(height: usize, instances: usize) -> Vec<Vec<F>> {
    let zetas = compute_zetas();
    let mut zeta = vec![F::ZERO; height];
    let mut lo = vec![vec![F::ZERO; height]; N];
    let mut hi = vec![vec![F::ZERO; height]; N];
    for inst in 0..instances {
        let base = inst * ROWS_PER_INSTANCE;
        for r in 0..BUTTERFLIES_PER_NTT {
            let (j, len, kz) = butterfly_schedule(r);
            let gr = base + r;
            if gr >= height {
                break;
            }
            zeta[gr] = F::from(zetas[kz] as u64);
            lo[j][gr] = F::ONE;
            hi[j + len][gr] = F::ONE;
        }
    }
    let mut cols = Vec::with_capacity(1 + 2 * N);
    cols.push(zeta);
    cols.extend(lo);
    cols.extend(hi);
    cols
}

/// Groups for a multi-instance trace: butterfly constraints gate to each
/// instance's butterfly rows `[base, base+BUTTERFLIES_PER_NTT)`.
pub fn ntt_sound_groups_multi(instances: usize) -> Vec<(usize, Vec<usize>)> {
    let mut rows = Vec::new();
    for inst in 0..instances {
        let base = inst * ROWS_PER_INSTANCE;
        rows.extend(base..base + BUTTERFLIES_PER_NTT);
    }
    vec![(NUM_CONSTRAINTS, rows)]
}

/// Build a multi-instance sound trace: one forward NTT per input.
pub fn build_trace_multi(inputs: &[[u32; N]], height: usize) -> Vec<Vec<F>> {
    let instances = inputs.len();
    assert!(height >= instances * ROWS_PER_INSTANCE && height.is_power_of_two());
    let mut trace: Vec<Vec<F>> = (0..SECRET_COLS).map(|_| vec![F::ZERO; height]).collect();
    let tmp_h = ROWS_PER_INSTANCE.next_power_of_two(); // 2048
    for (inst, input) in inputs.iter().enumerate() {
        let base = inst * ROWS_PER_INSTANCE;
        // Fill one instance's state + workspace in a temp, copy into block.
        let mut tmp: Vec<Vec<F>> = (0..BASE_WIDTH).map(|_| vec![F::ZERO; tmp_h]).collect();
        base_fill_trace(&mut tmp, tmp_h, input);
        for c in 0..BASE_WIDTH {
            for r in 0..ROWS_PER_INSTANCE {
                trace[c][base + r] = tmp[c][r];
            }
        }
        // Operand columns for this instance.
        for r in 0..BUTTERFLIES_PER_NTT {
            let (j, len, _) = butterfly_schedule(r);
            let gr = base + r;
            trace[COL_AL][gr] = trace[col_state(j)][gr];
            trace[COL_AH][gr] = trace[col_state(j + len)][gr];
            trace[COL_NL][gr] = trace[col_state(j)][gr + 1];
            trace[COL_NH][gr] = trace[col_state(j + len)][gr + 1];
        }
    }
    for pc in public_columns_multi(height, instances) {
        trace.push(pc);
    }
    debug_assert_eq!(trace.len(), WIDTH);
    trace
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
    use std::time::Instant;

    fn sample_input() -> [u32; N] {
        let mut input = [0u32; N];
        for i in 0..N {
            input[i] = ((i as u64 * 12345 + 7) % Q as u64) as u32;
        }
        input
    }

    #[test]
    fn ntt_sound_complete() {
        let height = (BUTTERFLIES_PER_NTT + 1).next_power_of_two(); // 2048
        let input = sample_input();
        let trace = build_trace(&input, height);
        let k = NttConsts::<F>::new();
        // Every constraint vanishes on every active butterfly row.
        for r in 0..BUTTERFLIES_PER_NTT {
            let cur: Vec<F> = trace.iter().map(|c| c[r]).collect();
            let nxt: Vec<F> = trace.iter().map(|c| c[r + 1]).collect();
            let cv = eval_ntt_sound_g(&cur, &nxt, &k);
            assert_eq!(cv.len(), NUM_CONSTRAINTS);
            for (i, v) in cv.iter().enumerate() {
                assert!(*v == F::ZERO, "constraint {i} nonzero at butterfly row {r}");
            }
        }
    }

    #[test]
    #[ignore]
    fn ntt_sound_measure() {
        let height = (BUTTERFLIES_PER_NTT + 1).next_power_of_two(); // 2048
        let input = sample_input();
        let trace = build_trace(&input, height);

        let groups = ntt_sound_groups();
        let total: usize = groups.iter().map(|g| g.0).sum();
        let cf = NttConsts::<F>::new();
        let ce = NttConsts::<Ext>::new();
        let eval_f = |c: &[F], n: &[F]| eval_ntt_sound_g(c, n, &cf);
        let eval_e = |c: &[Ext], n: &[Ext]| eval_ntt_sound_g(c, n, &ce);
        // nxt_cols: the N state columns are read shifted.
        let nxt_cols: Vec<usize> = (0..N).map(col_state).collect();

        let (queries, mask_deg) = (55usize, 128usize);
        let deg_bound = (2 * (height + mask_deg)).next_power_of_two();
        let mut blowup = 8usize;
        while 4 * deg_bound > height * blowup {
            blowup *= 2;
        }
        let air = BoundAir {
            n_trace: height, blowup, width: WIDTH, secret_cols: SECRET_COLS,
            nxt_cols: &nxt_cols, groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        let pubcols = public_columns(height);
        eprintln!(
            "ML-DSA NTT sound: width={WIDTH} secret={SECRET_COLS} public={} height={height} blowup={blowup} r={queries} deg_bound={deg_bound} cons={total}",
            pubcols.len()
        );

        let ph = [4u8; 32];
        let seed = [2u8; 32];
        let ds = b"ml-dsa-ntt-sound";
        let t = Instant::now();
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let prove_s = t.elapsed().as_secs_f64();
        let bytes = serialize_bound(&proof);
        let t = Instant::now();
        let ok = verify_bound(&air, &proof, ph, ds, &pubcols, &eval_e).is_ok();
        let verify_s = t.elapsed().as_secs_f64();
        eprintln!(
            "HONEST: verify={ok} proof={:.3} MiB prove={prove_s:.2}s verify={verify_s:.3}s",
            bytes.len() as f64 / 1048576.0
        );
        assert!(ok, "honest NTT sound proof must verify");

        // Tamper an interior state cell mid-NTT.
        let mut bad = trace.clone();
        bad[col_state(100)][500] = bad[col_state(100)][500] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &pubcols, &eval_e).is_ok();
        eprintln!("TAMPERED (state[100]@500): verify={bad_ok}");
        assert!(!bad_ok, "tampered NTT trace must reject");
    }

    fn intt_inputs() -> Vec<[u32; N]> {
        use crate::ml_dsa::params::K;
        (0..K)
            .map(|kk| {
                let mut a = [0u32; N];
                for i in 0..N {
                    a[i] = ((i as u64 * (7 + kk as u64) + kk as u64 * 101 + 3) % Q as u64) as u32;
                }
                a
            })
            .collect()
    }

    #[test]
    fn intt_sound_complete() {
        let inputs = intt_inputs();
        let instances = inputs.len();
        let height = (instances * ROWS_PER_INSTANCE).next_power_of_two(); // 8192
        let trace = build_trace_multi(&inputs, height);
        let k = NttConsts::<F>::new();
        for (cnt_rows, rows) in ntt_sound_groups_multi(instances) {
            let _ = cnt_rows;
            for &r in &rows {
                let cur: Vec<F> = trace.iter().map(|c| c[r]).collect();
                let nxt: Vec<F> = trace.iter().map(|c| c[r + 1]).collect();
                for (i, v) in eval_ntt_sound_g(&cur, &nxt, &k).iter().enumerate() {
                    assert!(*v == F::ZERO, "INTT constraint {i} nonzero at row {r}");
                }
            }
        }
    }

    #[test]
    #[ignore]
    fn intt_sound_measure() {
        let inputs = intt_inputs();
        let instances = inputs.len();
        let height = (instances * ROWS_PER_INSTANCE).next_power_of_two(); // 8192
        let trace = build_trace_multi(&inputs, height);

        let groups = ntt_sound_groups_multi(instances);
        let total: usize = groups.iter().map(|g| g.0).sum();
        let cf = NttConsts::<F>::new();
        let ce = NttConsts::<Ext>::new();
        let eval_f = |c: &[F], n: &[F]| eval_ntt_sound_g(c, n, &cf);
        let eval_e = |c: &[Ext], n: &[Ext]| eval_ntt_sound_g(c, n, &ce);
        let nxt_cols: Vec<usize> = (0..N).map(col_state).collect();

        let (queries, mask_deg) = (55usize, 128usize);
        let deg_bound = (2 * (height + mask_deg)).next_power_of_two();
        let mut blowup = 8usize;
        while 4 * deg_bound > height * blowup {
            blowup *= 2;
        }
        let air = BoundAir {
            n_trace: height, blowup, width: WIDTH, secret_cols: SECRET_COLS,
            nxt_cols: &nxt_cols, groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        let pubcols = public_columns_multi(height, instances);
        eprintln!(
            "ML-DSA INTT sound ({instances}× NTT): width={WIDTH} height={height} blowup={blowup} r={queries} deg_bound={deg_bound} cons={total}"
        );
        let ph = [4u8; 32];
        let seed = [2u8; 32];
        let ds = b"ml-dsa-intt-sound";
        let t = Instant::now();
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let prove_s = t.elapsed().as_secs_f64();
        let bytes = serialize_bound(&proof);
        let t = Instant::now();
        let ok = verify_bound(&air, &proof, ph, ds, &pubcols, &eval_e).is_ok();
        let verify_s = t.elapsed().as_secs_f64();
        eprintln!(
            "HONEST: verify={ok} proof={:.3} MiB prove={prove_s:.2}s verify={verify_s:.3}s",
            bytes.len() as f64 / 1048576.0
        );
        assert!(ok, "honest INTT sound proof must verify");

        let mut bad = trace.clone();
        bad[col_state(50)][ROWS_PER_INSTANCE + 400] = bad[col_state(50)][ROWS_PER_INSTANCE + 400] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &pubcols, &eval_e).is_ok();
        eprintln!("TAMPERED (instance 1 state[50]): verify={bad_ok}");
        assert!(!bad_ok, "tampered INTT trace must reject");
    }
}
