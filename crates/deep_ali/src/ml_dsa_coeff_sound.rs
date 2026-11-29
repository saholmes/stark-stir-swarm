//! Field-generic (sound-prover) ML-DSA COEFF sub-AIRs: Decompose,
//! UseHint, W1Encode.
//!
//! Faithful field-generic ports of the base-field `eval_per_row`
//! evaluators in `ml_dsa_decompose_air` / `ml_dsa_use_hint_air` /
//! `ml_dsa_w1_encode_air`, evaluable over the extension field `Ext` as
//! the OOD DEEP quotient requires.  Each is a PURE per-row AIR (no
//! transitions, no row-indexing), so wrapping it in the sound `BoundAir`
//! prover (masking + blinder = ZK) gives a trace-bound, zero-knowledge
//! proof of the per-coefficient Decompose / UseHint / W1Encode relations
//! — one of the five ML-DSA verification sub-AIRs (COEFF).  Each sub-AIR
//! is proved separately and later tied to V17 / INTT / TRANSCRIPT by the
//! F2b cross-region binding (`open/verify_trace_row_at_raw_position`).
//!
//! Each generic evaluator is validated bit-identical to its base-field
//! counterpart over F (see tests).
#![allow(non_snake_case)]

use ark_ff::Field;
use ark_goldilocks::Goldilocks as F;
use core::ops::{Add, Mul, Sub};

use crate::sound::Ext;
use crate::tower_field::TowerField;

use crate::ml_dsa::params::{GAMMA2, Q};
use crate::ml_dsa_decompose_air::{
    col_r, col_r0, col_r0_abs, col_r0_abs_bit, col_r0_sign, col_r1, col_r1_bit, col_snap,
    R0_ABS_RANGE_BITS, R1_RANGE_BITS,
};
use crate::ml_dsa_use_hint_air::{
    col_adj_bit, col_slack_bit, COL_ADJUSTED_R1, COL_DELTA, COL_H, COL_R0_SIGN, COL_R1,
    COL_SLACK, COL_WRAP_NEG, COL_WRAP_POS, M, RANGE_BITS,
};
use crate::ml_dsa_w1_encode_air::{col_bit as w1_col_bit, col_r1 as w1_col_r1, W1_BITS};

pub trait MlDsaAlg: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> {
    fn embed(x: F) -> Self;
}
impl MlDsaAlg for F {
    fn embed(x: F) -> Self {
        x
    }
}
impl MlDsaAlg for Ext {
    fn embed(x: F) -> Self {
        <Ext as TowerField>::from_fp(x)
    }
}

/// Embedded constants shared by the COEFF evaluators.
pub struct CoeffConsts<A> {
    zero: A,
    one: A,
    two: A,
    q: A,
    two_g2: A,
    m: A,
}
impl<A: MlDsaAlg> CoeffConsts<A> {
    pub fn new() -> Self {
        CoeffConsts {
            zero: A::embed(F::ZERO),
            one: A::embed(F::ONE),
            two: A::embed(F::from(2u64)),
            q: A::embed(F::from(Q as u64)),
            two_g2: A::embed(F::from((2 * GAMMA2) as u64)),
            m: A::embed(F::from(M as u64)),
        }
    }
}
impl<A: MlDsaAlg> Default for CoeffConsts<A> {
    fn default() -> Self {
        Self::new()
    }
}

/// Field-generic port of `ml_dsa_decompose_air::eval_per_row`.
pub fn eval_decompose_g<A: MlDsaAlg>(cur: &[A], k: &CoeffConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let r = cur[col_r()];
    let r1 = cur[col_r1()];
    let r0 = cur[col_r0()];
    let r0_sign = cur[col_r0_sign()];
    let r0_abs = cur[col_r0_abs()];
    let snap = cur[col_snap()];

    // r1 bit booleans + decomposition
    let mut acc = k.zero;
    let mut pow = k.one;
    for i in 0..R1_RANGE_BITS {
        let bit = cur[col_r1_bit(i)];
        out.push(bit * (bit - k.one));
        acc = acc + bit * pow;
        pow = pow * k.two;
    }
    out.push(acc - r1);

    // r0_abs bit booleans + decomposition
    let mut acc = k.zero;
    let mut pow = k.one;
    for i in 0..R0_ABS_RANGE_BITS {
        let bit = cur[col_r0_abs_bit(i)];
        out.push(bit * (bit - k.one));
        acc = acc + bit * pow;
        pow = pow * k.two;
    }
    out.push(acc - r0_abs);

    // r0_sign boolean, snap boolean
    out.push(r0_sign * (r0_sign - k.one));
    out.push(snap * (snap - k.one));

    // r0 lift: r0 = (1 - sign)·r0_abs + sign·(q - r0_abs)
    out.push((k.one - r0_sign) * r0_abs + r0_sign * (k.q - r0_abs) - r0);

    // recomposition: r1·2γ₂ + r0 + (snap − sign)·q − r = 0
    out.push(r1 * k.two_g2 + r0 + (snap - r0_sign) * k.q - r);

    // r1 < NUM_R1_VALUES — base-field stub constraint (F::zero()).
    out.push(k.zero);

    out
}

/// Field-generic port of `ml_dsa_use_hint_air::eval_per_row`.
pub fn eval_use_hint_g<A: MlDsaAlg>(cur: &[A], k: &CoeffConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let r1 = cur[COL_R1];
    let r0_sign = cur[COL_R0_SIGN];
    let h = cur[COL_H];
    let delta = cur[COL_DELTA];
    let wrap_pos = cur[COL_WRAP_POS];
    let wrap_neg = cur[COL_WRAP_NEG];
    let adj = cur[COL_ADJUSTED_R1];
    let slack = cur[COL_SLACK];

    out.push(h * (h - k.one)); // 1 h boolean
    out.push(r0_sign * (r0_sign - k.one)); // 2 r0_sign boolean
    out.push(delta - h * (k.two * r0_sign - k.one)); // 3 delta
    out.push(wrap_pos * (wrap_pos - k.one)); // 4
    out.push(wrap_neg * (wrap_neg - k.one)); // 5
    out.push(wrap_pos * wrap_neg); // 6 mutual exclusivity
    // 7 adjusted_r1 gate
    out.push(adj - r1 - delta - k.m * wrap_pos + k.m * wrap_neg);

    // 8 adj bit booleans
    for b in 0..RANGE_BITS {
        let v = cur[col_adj_bit(b)];
        out.push(v * (v - k.one));
    }
    // 9 adj reconstruction
    {
        let mut acc = k.zero;
        let mut pow = k.one;
        for b in 0..RANGE_BITS {
            acc = acc + cur[col_adj_bit(b)] * pow;
            pow = pow * k.two;
        }
        out.push(adj - acc);
    }
    // 10 slack bit booleans
    for b in 0..RANGE_BITS {
        let v = cur[col_slack_bit(b)];
        out.push(v * (v - k.one));
    }
    // 11 slack reconstruction
    {
        let mut acc = k.zero;
        let mut pow = k.one;
        for b in 0..RANGE_BITS {
            acc = acc + cur[col_slack_bit(b)] * pow;
            pow = pow * k.two;
        }
        out.push(slack - acc);
    }
    // 12 adjusted_r1 + slack + 1 = M
    out.push(adj + slack + k.one - k.m);

    out
}

/// Field-generic port of `ml_dsa_w1_encode_air::eval_per_row`.
pub fn eval_w1_encode_g<A: MlDsaAlg>(cur: &[A], k: &CoeffConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let mut acc = k.zero;
    let mut pow = k.one;
    for i in 0..W1_BITS {
        let bit = cur[w1_col_bit(i)];
        out.push(bit * (bit - k.one));
        acc = acc + bit * pow;
        pow = pow * k.two;
    }
    out.push(acc - cur[w1_col_r1()]);
    out
}

/// One group per sub-AIR: all constraints gated to the active rows
/// `0..active` (pure per-row AIR, padding rows unconstrained).
pub fn coeff_groups(num_constraints: usize, active: usize) -> Vec<(usize, Vec<usize>)> {
    vec![(num_constraints, (0..active).collect())]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
    use std::time::Instant;

    use crate::ml_dsa::params::{GAMMA2 as G2, Q as QQ};
    use crate::ml_dsa_decompose_air as dec;
    use crate::ml_dsa_use_hint_air as uh;
    use crate::ml_dsa_w1_encode_air as w1;
    use crate::ml_dsa_w1_encode_air::W1_BITS as W1B;

    /// Representative valid inputs for each COEFF sub-AIR.
    fn dec_values(n: usize) -> Vec<u32> {
        (0..n).map(|i| ((i as u64 * 2654435761) % QQ as u64) as u32).collect()
    }
    fn uh_inputs(n: usize) -> Vec<(u32, u32, u32)> {
        // (r1, r0_sign, h): r1 in [0, M), signs/hints boolean.
        (0..n)
            .map(|i| (((i as u32) % M), (i as u32) & 1, ((i >> 1) as u32) & 1))
            .collect()
    }
    fn w1_values(n: usize) -> Vec<u32> {
        (0..n).map(|i| (i as u32) % crate::ml_dsa_decompose::NUM_R1_VALUES).collect()
    }

    #[test]
    fn coeff_gadgets_match_base_field() {
        let n = 64usize;
        let height = n.next_power_of_two();
        // decompose
        let mut t = (0..dec::WIDTH).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        dec::fill_trace(&mut t, height, &dec_values(n));
        let k = CoeffConsts::<F>::new();
        for row in 0..n {
            let cur: Vec<F> = t.iter().map(|c| c[row]).collect();
            assert_eq!(dec::eval_per_row(&cur, &cur, row), eval_decompose_g(&cur, &k), "decompose row {row}");
        }
        // use_hint
        let mut t = (0..uh::WIDTH).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        uh::fill_trace(&mut t, height, &uh_inputs(n));
        for row in 0..n {
            let cur: Vec<F> = t.iter().map(|c| c[row]).collect();
            assert_eq!(uh::eval_per_row(&cur, &cur, row), eval_use_hint_g(&cur, &k), "use_hint row {row}");
        }
        // w1_encode
        let mut t = (0..w1::WIDTH).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        w1::fill_trace(&mut t, height, &w1_values(n));
        for row in 0..n {
            let cur: Vec<F> = t.iter().map(|c| c[row]).collect();
            assert_eq!(w1::eval_per_row(&cur, &cur, row), eval_w1_encode_g(&cur, &k), "w1_encode row {row}");
        }
        let _ = (G2,);
    }

    /// Prove one COEFF sub-AIR sound+ZK through BoundAir; honest accepts,
    /// a tampered interior cell rejects.
    fn run_one<FillFn>(
        label: &str,
        width: usize,
        num_cons: usize,
        active: usize,
        fill: FillFn,
        eval_name: fn(&[F], &CoeffConsts<F>) -> Vec<F>,
        eval_name_e: fn(&[Ext], &CoeffConsts<Ext>) -> Vec<Ext>,
        tamper_col: usize,
    ) where
        FillFn: Fn(&mut [Vec<F>], usize),
    {
        let height = active.next_power_of_two();
        let mut trace = (0..width).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        fill(&mut trace, height);

        let groups = coeff_groups(num_cons, active);
        let cf = CoeffConsts::<F>::new();
        let ce = CoeffConsts::<Ext>::new();
        let eval_f = |c: &[F], _n: &[F]| eval_name(c, &cf);
        let eval_e = |c: &[Ext], _n: &[Ext]| eval_name_e(c, &ce);
        let nxt_cols: Vec<usize> = Vec::new();

        let (queries, mask_deg) = (55usize, 128usize);
        let deg_bound = (2 * (height + mask_deg)).next_power_of_two();
        let mut blowup = 16usize;
        while 4 * deg_bound > height * blowup {
            blowup *= 2;
        }
        let air = BoundAir {
            n_trace: height, blowup, width, secret_cols: width, nxt_cols: &nxt_cols,
            groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        let ph = [5u8; 32];
        let seed = [6u8; 32];
        let ds = b"ml-dsa-coeff-sound";
        let t = Instant::now();
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let prove_s = t.elapsed().as_secs_f64();
        let bytes = serialize_bound(&proof);
        let t = Instant::now();
        let ok = verify_bound(&air, &proof, ph, ds, &[], &eval_e).is_ok();
        let verify_s = t.elapsed().as_secs_f64();
        eprintln!(
            "ML-DSA COEFF/{label} sound: width={width} height={height} r={queries} cons={num_cons}; HONEST verify={ok} proof={:.4} MiB prove={prove_s:.2}s verify={verify_s:.3}s",
            bytes.len() as f64 / 1048576.0
        );
        assert!(ok, "honest {label} sound proof must verify");

        let mut bad = trace.clone();
        bad[tamper_col][0] = bad[tamper_col][0] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &[], &eval_e).is_ok();
        eprintln!("ML-DSA COEFF/{label}: TAMPERED verify={bad_ok}");
        assert!(!bad_ok, "tampered {label} must reject");
    }

    /// REAL ML-DSA cross-binding: the COEFF chain decompose → use_hint →
    /// w1_encode, all at height K·N, joined under one transcript with the
    /// actual shared columns bound (decompose.r1 == use_hint.r1;
    /// use_hint.adjusted_r1 == w1_encode.r1).  No reshaping needed (equal
    /// heights).  Honest binds; a mismatch in the shared r1 rejects.
    #[test]
    #[ignore]
    fn coeff_chain_joint_binding() {
        use crate::sound::bound::{
            prove_joint, verify_joint, BoundAir, JointBinding,
        };
        use ark_ff::PrimeField;
        let to_u32 = |f: F| -> u32 { f.into_bigint().0[0] as u32 };

        let active = (crate::ml_dsa::params::K * crate::ml_dsa::params::N).min(1024);
        let height = active.next_power_of_two();

        // 1. decompose on r values.
        let rvals = dec_values(active);
        let mut t_dec = (0..dec::WIDTH).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        dec::fill_trace(&mut t_dec, height, &rvals);
        // read r1, r0_sign.
        let r1: Vec<u32> = (0..active).map(|row| to_u32(t_dec[dec::col_r1()][row])).collect();
        let r0_sign: Vec<u32> = (0..active).map(|row| to_u32(t_dec[dec::col_r0_sign()][row])).collect();

        // 2. use_hint on (r1, r0_sign, h).
        let uh_in: Vec<(u32, u32, u32)> =
            (0..active).map(|i| (r1[i], r0_sign[i], (i as u32) & 1)).collect();
        let mut t_uh = (0..uh::WIDTH).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        uh::fill_trace(&mut t_uh, height, &uh_in);
        let adj: Vec<u32> = (0..active).map(|row| to_u32(t_uh[uh::COL_ADJUSTED_R1][row])).collect();

        // 3. w1_encode on adjusted_r1.
        let mut t_w1 = (0..w1::WIDTH).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        w1::fill_trace(&mut t_w1, height, &adj);

        // BoundAirs (one group each, all secret, no nxt).
        let g_dec = coeff_groups(dec::NUM_CONSTRAINTS, active);
        let g_uh = coeff_groups(uh::NUM_CONSTRAINTS, active);
        let g_w1 = coeff_groups(w1::NUM_CONSTRAINTS, active);
        let nxt: Vec<usize> = Vec::new();
        let mk = |w: usize, g: &'static Vec<(usize, Vec<usize>)>| -> BoundAir<'static> {
            let deg_bound = (2 * (height + 128)).next_power_of_two();
            let mut blowup = 16usize;
            while 4 * deg_bound > height * blowup {
                blowup *= 2;
            }
            BoundAir {
                n_trace: height, blowup, width: w, secret_cols: w, nxt_cols: &[],
                groups: g, deg_bound, queries: 55, mask_deg: 128,
                coset: <F as ark_ff::FftField>::GENERATOR,
            }
        };
        // leak the groups to 'static for the air refs.
        let g_dec: &'static _ = Box::leak(Box::new(g_dec));
        let g_uh: &'static _ = Box::leak(Box::new(g_uh));
        let g_w1: &'static _ = Box::leak(Box::new(g_w1));
        let air_dec = mk(dec::WIDTH, g_dec);
        let air_uh = mk(uh::WIDTH, g_uh);
        let air_w1 = mk(w1::WIDTH, g_w1);
        let _ = &nxt;
        let airs: Vec<&BoundAir> = vec![&air_dec, &air_uh, &air_w1];

        // mask ids: shared r1 (decompose col1 ↔ use_hint col0) and shared
        // adjusted_r1 (use_hint col6 ↔ w1 col0).
        const SH_R1: u64 = 1_000_000;
        const SH_ADJ: u64 = 2_000_000;
        let mut m_dec: Vec<u64> = (0..dec::WIDTH as u64).collect();
        m_dec[dec::col_r1()] = SH_R1;
        let mut m_uh: Vec<u64> = (100..100 + uh::WIDTH as u64).collect();
        m_uh[uh::COL_R1] = SH_R1;
        m_uh[uh::COL_ADJUSTED_R1] = SH_ADJ;
        let mut m_w1: Vec<u64> = (200..200 + w1::WIDTH as u64).collect();
        m_w1[w1::col_r1()] = SH_ADJ;
        let mask_ids = vec![m_dec, m_uh, m_w1];

        let cf = CoeffConsts::<F>::new();
        let ce = CoeffConsts::<Ext>::new();
        let ef_dec = move |c: &[F], _n: &[F]| eval_decompose_g(c, &cf);
        let ee_dec = move |c: &[Ext], _n: &[Ext]| eval_decompose_g(c, &ce);
        let cf2 = CoeffConsts::<F>::new();
        let ce2 = CoeffConsts::<Ext>::new();
        let ef_uh = move |c: &[F], _n: &[F]| eval_use_hint_g(c, &cf2);
        let ee_uh = move |c: &[Ext], _n: &[Ext]| eval_use_hint_g(c, &ce2);
        let cf3 = CoeffConsts::<F>::new();
        let ce3 = CoeffConsts::<Ext>::new();
        let ef_w1 = move |c: &[F], _n: &[F]| eval_w1_encode_g(c, &cf3);
        let ee_w1 = move |c: &[Ext], _n: &[Ext]| eval_w1_encode_g(c, &ce3);
        let evfs: Vec<&(dyn Fn(&[F], &[F]) -> Vec<F> + Sync)> = vec![&ef_dec, &ef_uh, &ef_w1];
        let eves: Vec<&(dyn Fn(&[Ext], &[Ext]) -> Vec<Ext>)> = vec![&ee_dec, &ee_uh, &ee_w1];

        let bindings = vec![
            JointBinding { a: 0, col_a: dec::col_r1(), b: 1, col_b: uh::COL_R1 },
            JointBinding { a: 1, col_a: uh::COL_ADJUSTED_R1, b: 2, col_b: w1::col_r1() },
        ];
        let pis = [[1u8; 32], [2u8; 32], [3u8; 32]];
        let ds: Vec<&[u8]> = vec![b"coeff-dec", b"coeff-uh", b"coeff-w1"];
        let seed = [4u8; 32];

        let td = t_dec.clone();
        let tu = t_uh.clone();
        let tw = t_w1.clone();
        let traces: Vec<&[Vec<F>]> = vec![&td, &tu, &tw];
        let jp = prove_joint(&airs, &traces, &pis, &ds, &mask_ids, &seed, &evfs, &eves, &bindings);
        let total: usize = jp.subs.iter()
            .map(|s| crate::sound::bound::serialize_bound(s).len())
            .sum();
        let pubcols: Vec<Vec<Vec<F>>> = vec![Vec::new(), Vec::new(), Vec::new()];
        let ok = verify_joint(&airs, &jp, &pis, &ds, &pubcols, &eves, &bindings).is_ok();
        eprintln!(
            "ML-DSA COEFF chain JOINT (decompose→use_hint→w1): 3 sub-proofs, total {:.3} MiB; HONEST bound verify={ok}",
            total as f64 / 1048576.0
        );
        assert!(ok, "honest COEFF chain joint binding must verify");

        // Tamper: break the shared r1 (decompose r1 ≠ use_hint r1) by
        // using a use_hint trace built from a different r1 at row 0.
        let mut uh_in2 = uh_in.clone();
        uh_in2[0].0 = (uh_in2[0].0 + 1) % crate::ml_dsa_use_hint_air::M;
        let mut t_uh2 = (0..uh::WIDTH).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        uh::fill_trace(&mut t_uh2, height, &uh_in2);
        let traces2: Vec<&[Vec<F>]> = vec![&td, &t_uh2, &tw];
        let jp2 = prove_joint(&airs, &traces2, &pis, &ds, &mask_ids, &seed, &evfs, &eves, &bindings);
        let bad = verify_joint(&airs, &jp2, &pis, &ds, &pubcols, &eves, &bindings);
        eprintln!("ML-DSA COEFF chain JOINT: tampered r1 → verify={:?}", bad.is_ok());
        assert!(bad.is_err(), "mismatched shared r1 must break the COEFF-chain binding");
    }

    #[test]
    fn coeff_sound_measure() {
        let active = (crate::ml_dsa::params::K * crate::ml_dsa::params::N).min(1024);
        run_one(
            "decompose", dec::WIDTH, dec::NUM_CONSTRAINTS, active,
            |t, h| dec::fill_trace(t, h, &dec_values(active)),
            eval_decompose_g, eval_decompose_g, dec::col_r1(),
        );
        run_one(
            "use_hint", uh::WIDTH, uh::NUM_CONSTRAINTS, active,
            |t, h| uh::fill_trace(t, h, &uh_inputs(active)),
            eval_use_hint_g, eval_use_hint_g, uh::COL_ADJUSTED_R1,
        );
        run_one(
            "w1_encode", w1::WIDTH, w1::NUM_CONSTRAINTS, active,
            |t, h| w1::fill_trace(t, h, &w1_values(active)),
            eval_w1_encode_g, eval_w1_encode_g, w1::col_r1(),
        );
        let _ = W1B;
    }
}
