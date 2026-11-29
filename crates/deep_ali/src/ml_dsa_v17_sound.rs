//! Field-generic (sound-prover) ML-DSA V17 sub-AIR, decomposed into its
//! three regions as separate sound+ZK sub-proofs (tied later by the F2b
//! cross-region binding):
//!
//!   * Region A — polynomial arithmetic `w_approx = Σ_l a·z_ntt − c·t1d`
//!     (`ml_dsa_verify_air`), pure per-row;
//!   * Region B — norm check `‖z‖∞ < γ₁ − β` (`ml_dsa_norm_check_air`),
//!     pure per-row;
//!   * Region C — `z_ntt[l] = NTT(z[l])` for `l ∈ [0,L)`, which is the
//!     sound NTT kernel (`ml_dsa_ntt_sound`) with L instances — see that
//!     module; no new code needed here.
//!
//! A and B are pure per-row AIRs (only `F::from(const)` + arithmetic), so
//! the generic ports are bit-identical to the base evaluators and wrap in
//! `BoundAir` exactly like the COEFF sub-AIRs.
#![allow(non_snake_case)]

use ark_ff::Field;
use ark_goldilocks::Goldilocks as F;

use crate::sound::Ext;
pub use crate::ml_dsa_coeff_sound::MlDsaAlg;

use crate::ml_dsa::params::{L, Q};
use crate::ml_dsa_norm_check::Z_BOUND;
use crate::ml_dsa_norm_check_air::{
    col_abs, col_abs_bit, col_c, col_sign, col_slack, col_slack_bit, RANGE_BITS,
};
use crate::ml_dsa_verify_air::{
    col_a_ntt, col_acc, col_acc_red, col_c_ntt, col_c_t1d_prod, col_c_t1d_red, col_final_red,
    col_t1d_ntt, col_w_approx_ntt, col_z_ntt,
};

pub struct V17Consts<A> {
    zero: A,
    one: A,
    two: A,
    q: A,
    bound: A,
}
impl<A: MlDsaAlg> V17Consts<A> {
    pub fn new() -> Self {
        V17Consts {
            zero: A::embed(F::ZERO),
            one: A::embed(F::ONE),
            two: A::embed(F::from(2u64)),
            q: A::embed(F::from(Q as u64)),
            bound: A::embed(F::from(Z_BOUND as u64)),
        }
    }
}
impl<A: MlDsaAlg> Default for V17Consts<A> {
    fn default() -> Self {
        Self::new()
    }
}

/// Region A — field-generic port of `ml_dsa_verify_air::eval_per_row`.
pub fn eval_poly_arith_g<A: MlDsaAlg>(cur: &[A], k: &V17Consts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let mut prev_acc = k.zero;
    for l in 0..L {
        let a = cur[col_a_ntt(l)];
        let z = cur[col_z_ntt(l)];
        let acc = cur[col_acc(l)];
        let red_k = cur[col_acc_red(l)];
        out.push(prev_acc + a * z - red_k * k.q - acc);
        prev_acc = acc;
    }
    let c = cur[col_c_ntt()];
    let t1d = cur[col_t1d_ntt()];
    let ct1d_prod = cur[col_c_t1d_prod()];
    let ct1d_red = cur[col_c_t1d_red()];
    out.push(c * t1d - ct1d_red * k.q - ct1d_prod);

    let acc_full = cur[col_acc(L - 1)];
    let w_approx = cur[col_w_approx_ntt()];
    let final_red = cur[col_final_red()];
    out.push(acc_full - ct1d_prod + final_red * k.q - w_approx);
    out
}

/// Region B — field-generic port of `ml_dsa_norm_check_air::eval_per_row`
/// (bound = `Z_BOUND`, carried by the consts).
pub fn eval_norm_g<A: MlDsaAlg>(cur: &[A], k: &V17Consts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let c = cur[col_c()];
    let sign = cur[col_sign()];
    let abs_v = cur[col_abs()];
    let slack = cur[col_slack()];

    out.push(sign * (sign - k.one));

    let mut acc = k.zero;
    let mut pow = k.one;
    for i in 0..RANGE_BITS {
        let bit = cur[col_abs_bit(i)];
        out.push(bit * (bit - k.one));
        acc = acc + bit * pow;
        pow = pow * k.two;
    }
    out.push(acc - abs_v);

    let mut acc = k.zero;
    let mut pow = k.one;
    for i in 0..RANGE_BITS {
        let bit = cur[col_slack_bit(i)];
        out.push(bit * (bit - k.one));
        acc = acc + bit * pow;
        pow = pow * k.two;
    }
    out.push(acc - slack);

    out.push((k.one - sign) * abs_v + sign * (k.q - abs_v) - c);
    out.push(slack + abs_v + k.one - k.bound);
    out
}

/// One group gating all constraints to the active rows `0..active`.
pub fn v17_region_groups(num_constraints: usize, active: usize) -> Vec<(usize, Vec<usize>)> {
    vec![(num_constraints, (0..active).collect())]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ml_dsa::params::{K, N};
    use crate::ml_dsa_field::{add_q, mul_q, sub_q};
    use crate::ml_dsa_ntt;
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
    use std::time::Instant;

    /// Build an internally-consistent V17 Region A input set.
    #[allow(clippy::type_complexity)]
    fn region_a_inputs() -> (
        Box<[[[u32; N]; L]; K]>,
        Box<[[u32; N]; L]>,
        Box<[u32; N]>,
        Box<[[u32; N]; K]>,
        Box<[[u32; N]; K]>,
        Vec<[u32; N]>, // z cleartext per l (for norm + ntt)
    ) {
        // Small centred z, lifted.
        let mut z_clear = vec![[0u32; N]; L];
        for l in 0..L {
            for i in 0..N {
                let signed = ((i as i32 + l as i32 * 7) % 100) - 50;
                z_clear[l][i] = if signed >= 0 { signed as u32 } else { (signed + Q as i32) as u32 };
            }
        }
        let mut z_ntt = Box::new([[0u32; N]; L]);
        for l in 0..L {
            let mut tmp = z_clear[l];
            ml_dsa_ntt::ntt(&mut tmp);
            z_ntt[l] = tmp;
        }
        let mut a_ntt = Box::new([[[0u32; N]; L]; K]);
        for kk in 0..K {
            for l in 0..L {
                for i in 0..N {
                    a_ntt[kk][l][i] = (1000 + i as u32 * 17 + l as u32 * 31 + kk as u32 * 41) % Q;
                }
            }
        }
        let mut c_ntt = Box::new([0u32; N]);
        for i in 0..N {
            c_ntt[i] = (1 + i as u32 * 23) % Q;
        }
        let mut t1d_ntt = Box::new([[0u32; N]; K]);
        for kk in 0..K {
            for i in 0..N {
                t1d_ntt[kk][i] = (5 + i as u32 * 11 + kk as u32 * 13) % Q;
            }
        }
        let mut w_approx_ntt = Box::new([[0u32; N]; K]);
        for kk in 0..K {
            for i in 0..N {
                let mut acc = 0u32;
                for l in 0..L {
                    acc = add_q(acc, mul_q(a_ntt[kk][l][i], z_ntt[l][i]));
                }
                w_approx_ntt[kk][i] = sub_q(acc, mul_q(c_ntt[i], t1d_ntt[kk][i]));
            }
        }
        (a_ntt, z_ntt, c_ntt, t1d_ntt, w_approx_ntt, z_clear)
    }

    #[test]
    fn v17_region_gadgets_match_base_field() {
        use crate::ml_dsa_verify_air as va;
        use crate::ml_dsa_norm_check_air as nc;
        let (a_ntt, z_ntt, c_ntt, t1d_ntt, w_approx_ntt, z_clear) = region_a_inputs();
        let k = V17Consts::<F>::new();

        // Region A
        let active = K * N;
        let h = active.next_power_of_two();
        let mut t = (0..va::WIDTH).map(|_| vec![F::ZERO; h]).collect::<Vec<_>>();
        va::fill_trace(&mut t, h, &a_ntt, &z_ntt, &c_ntt, &t1d_ntt, &w_approx_ntt);
        for row in 0..active {
            let cur: Vec<F> = t.iter().map(|c| c[row]).collect();
            assert_eq!(va::eval_per_row(&cur, &cur, row), eval_poly_arith_g(&cur, &k), "A row {row}");
        }

        // Region B (norm of z cleartext, all L·N coefficients)
        let coeffs: Vec<u32> = (0..L).flat_map(|l| z_clear[l].to_vec()).collect();
        let active_b = coeffs.len();
        let hb = active_b.next_power_of_two();
        let mut tb = (0..nc::WIDTH).map(|_| vec![F::ZERO; hb]).collect::<Vec<_>>();
        nc::fill_trace(&mut tb, hb, &coeffs, Z_BOUND);
        for row in 0..active_b {
            let cur: Vec<F> = tb.iter().map(|c| c[row]).collect();
            assert_eq!(nc::eval_per_row(&cur, &cur, row, Z_BOUND), eval_norm_g(&cur, &k), "B row {row}");
        }
    }

    fn run_region<FillFn>(
        label: &str, width: usize, num_cons: usize, active: usize, fill: FillFn,
        eval_f_fn: fn(&[F], &V17Consts<F>) -> Vec<F>,
        eval_e_fn: fn(&[Ext], &V17Consts<Ext>) -> Vec<Ext>,
        tamper_col: usize,
    ) where
        FillFn: Fn(&mut [Vec<F>], usize),
    {
        let height = active.next_power_of_two();
        let mut trace = (0..width).map(|_| vec![F::ZERO; height]).collect::<Vec<_>>();
        fill(&mut trace, height);
        let groups = v17_region_groups(num_cons, active);
        let cf = V17Consts::<F>::new();
        let ce = V17Consts::<Ext>::new();
        let eval_f = |c: &[F], _n: &[F]| eval_f_fn(c, &cf);
        let eval_e = |c: &[Ext], _n: &[Ext]| eval_e_fn(c, &ce);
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
        let ph = [1u8; 32];
        let seed = [9u8; 32];
        let ds = b"ml-dsa-v17-sound";
        let t = Instant::now();
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let prove_s = t.elapsed().as_secs_f64();
        let bytes = serialize_bound(&proof);
        let ok = verify_bound(&air, &proof, ph, ds, &[], &eval_e).is_ok();
        eprintln!(
            "ML-DSA V17/{label} sound: width={width} height={height} r={queries} cons={num_cons}; HONEST verify={ok} proof={:.3} MiB prove={prove_s:.2}s",
            bytes.len() as f64 / 1048576.0
        );
        assert!(ok, "honest V17/{label} must verify");
        let mut bad = trace.clone();
        bad[tamper_col][0] = bad[tamper_col][0] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &[], &eval_e).is_ok();
        eprintln!("ML-DSA V17/{label}: TAMPERED verify={bad_ok}");
        assert!(!bad_ok, "tampered V17/{label} must reject");
    }

    #[test]
    #[ignore]
    fn v17_sound_measure() {
        use crate::ml_dsa_norm_check_air as nc;
        use crate::ml_dsa_verify_air as va;
        let (a_ntt, z_ntt, c_ntt, t1d_ntt, w_approx_ntt, z_clear) = region_a_inputs();
        // Region A
        run_region(
            "poly-arith", va::WIDTH, va::NUM_CONSTRAINTS, K * N,
            move |t, h| va::fill_trace(t, h, &a_ntt, &z_ntt, &c_ntt, &t1d_ntt, &w_approx_ntt),
            eval_poly_arith_g, eval_poly_arith_g, col_acc(0),
        );
        // Region B
        let coeffs: Vec<u32> = (0..L).flat_map(|l| z_clear[l].to_vec()).collect();
        let active_b = coeffs.len();
        run_region(
            "norm", nc::WIDTH, nc::NUM_CONSTRAINTS, active_b,
            move |t, h| nc::fill_trace(t, h, &coeffs, Z_BOUND),
            eval_norm_g, eval_norm_g, col_abs(),
        );
        eprintln!("ML-DSA V17/ntt(z): Region C = ml_dsa_ntt_sound multi with L={L} instances (see intt_sound_measure, same kernel).");
    }
}
