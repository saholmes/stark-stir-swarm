//! Field-generic RSA-2048 exponentiation AIR constraints for the sound
//! DEEP-ALI prover (`crate::sound::bound`).  The constraint logic is a
//! faithful, field-generic port of the base-field evaluators in
//! `rsa2048_field_air` / `rsa2048_exp_air`, regrouped (ungated) into
//! local / boundary / transition groups so the sound prover's `groups`
//! row-sets perform the gating.  Evaluable over the base field (eval_f)
//! and the extension field (eval_e), as the OOD DEEP quotient requires.
#![allow(non_snake_case)]
use ark_goldilocks::Goldilocks as F;
use ark_ff::Field;
use core::ops::{Add, Mul, Sub};
use crate::sound::Ext;
use crate::tower_field::TowerField;
use crate::rsa2048_field_air::{
    rsa_mul_carry_bit_cell, RsaMulGadgetLayout, RSA_CARRY_BITS, RSA_CARRY_OFFSET,
    RSA_CARRY_POSITIONS, RSA_CROSS_SLOTS, RSA_LIMB_BITS, RSA_MUL_GADGET_CONSTRAINTS, RSA_NUM_LIMBS,
};
use crate::rsa2048_exp_air::{RsaExpMultirowLayout, RSA_EXP_OUTPUT_ROW, RSA_EXP_PER_ROW_CONSTRAINTS};

/// Minimal field abstraction: base field and its extension.
pub trait RsaAlg: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> {
    fn embed(x: F) -> Self;
}
impl RsaAlg for F { fn embed(x: F) -> Self { x } }
impl RsaAlg for Ext { fn embed(x: F) -> Self { <Ext as TowerField>::from_fp(x) } }

/// Public constants of the RSA constraint system in the evaluation field.
pub struct RsaConsts<A> {
    zero: A,
    one: A,
    pow2_limb: Vec<A>,
    pow2_carry: Vec<A>,
    radix: A,
    carry_offset: A,
}
impl<A: RsaAlg> RsaConsts<A> {
    pub fn new() -> Self {
        RsaConsts {
            zero: A::embed(F::ZERO),
            one: A::embed(F::ONE),
            pow2_limb: (0..RSA_LIMB_BITS).map(|b| A::embed(F::from(1u64 << b))).collect(),
            pow2_carry: (0..RSA_CARRY_BITS as u32).map(|b| A::embed(F::from(1u64 << b))).collect(),
            radix: A::embed(F::from(1u64 << RSA_LIMB_BITS)),
            carry_offset: A::embed(F::from(RSA_CARRY_OFFSET as u64)),
        }
    }
}

fn eval_mul_gadget<A: RsaAlg>(cur: &[A], layout: &RsaMulGadgetLayout, k: &RsaConsts<A>, out: &mut Vec<A>) {
    let lb = RSA_LIMB_BITS as usize;
    let mut range_check = |out: &mut Vec<A>, limbs_base: usize, bits_base: usize| {
        for i in 0..RSA_NUM_LIMBS {
            for b in 0..lb {
                let cell = cur[bits_base + i * lb + b];
                out.push(cell * (k.one - cell));
            }
        }
        for i in 0..RSA_NUM_LIMBS {
            let mut s = k.zero;
            for b in 0..lb {
                s = s + k.pow2_limb[b] * cur[bits_base + i * lb + b];
            }
            out.push(cur[limbs_base + i] - s);
        }
    };
    range_check(out, layout.c_limbs_base, layout.c_bits_base);
    range_check(out, layout.q_limbs_base, layout.q_bits_base);

    let signed_carry = |kk: usize| -> A {
        if kk >= RSA_CARRY_POSITIONS { return k.zero; }
        let mut biased = k.zero;
        for b in 0..RSA_CARRY_BITS {
            biased = biased + k.pow2_carry[b] * cur[rsa_mul_carry_bit_cell(layout, kk, b)];
        }
        biased - k.carry_offset
    };

    for kk in 0..RSA_CROSS_SLOTS {
        let mut p_ab = k.zero;
        let mut p_qn = k.zero;
        let i_lo = kk.saturating_sub(RSA_NUM_LIMBS - 1);
        let i_hi = core::cmp::min(RSA_NUM_LIMBS - 1, kk);
        for i in i_lo..=i_hi {
            let j = kk - i;
            p_ab = p_ab + cur[layout.a_limbs_base + i] * cur[layout.b_limbs_base + j];
            p_qn = p_qn + cur[layout.q_limbs_base + i] * cur[layout.n_limbs_base + j];
        }
        let c_k = if kk < RSA_NUM_LIMBS { cur[layout.c_limbs_base + kk] } else { k.zero };
        let carry_in = if kk == 0 { k.zero } else { signed_carry(kk - 1) };
        let carry_out = signed_carry(kk);
        out.push(p_ab - p_qn - c_k + carry_in - k.radix * carry_out);
    }

    for kk in 0..RSA_CARRY_POSITIONS {
        for b in 0..RSA_CARRY_BITS {
            let cell = cur[rsa_mul_carry_bit_cell(layout, kk, b)];
            out.push(cell * (k.one - cell));
        }
    }
}

/// All per-row RSA exp constraints, UNGATED, in group order
/// [local | boundary(em-output) | transition].  Gating is by `rsa_exp_groups`.
pub fn eval_rsa_exp_all<A: RsaAlg>(cur: &[A], nxt: &[A], layout: &RsaExpMultirowLayout, k: &RsaConsts<A>) -> Vec<A> {
    let mut out = Vec::with_capacity(RSA_EXP_PER_ROW_CONSTRAINTS);
    // local: phase booleanity + select + mul gadget
    let phase = cur[layout.phase_cell];
    out.push(phase * (k.one - phase));
    for i in 0..RSA_NUM_LIMBS {
        let s_i = cur[layout.s_base + i];
        let a_i = cur[layout.acc_base + i];
        let op_i = cur[layout.op2_base + i];
        out.push(op_i - (phase * (s_i - a_i) + a_i));
    }
    eval_mul_gadget(cur, &layout.mul, k, &mut out);
    // boundary: row-16 chain output == public EM
    for i in 0..RSA_NUM_LIMBS {
        out.push(cur[layout.mul.c_limbs_base + i] - cur[layout.em_base + i]);
    }
    // transition: acc chains from product; s/n/em constant
    for i in 0..RSA_NUM_LIMBS { out.push(nxt[layout.acc_base + i] - cur[layout.mul.c_limbs_base + i]); }
    for i in 0..RSA_NUM_LIMBS { out.push(nxt[layout.s_base + i] - cur[layout.s_base + i]); }
    for i in 0..RSA_NUM_LIMBS { out.push(nxt[layout.n_base + i] - cur[layout.n_base + i]); }
    for i in 0..RSA_NUM_LIMBS { out.push(nxt[layout.em_base + i] - cur[layout.em_base + i]); }
    out
}

/// Row-sets for the three groups (local all rows; boundary at row 16; transition all but last).
pub fn rsa_exp_groups(n: usize) -> Vec<(usize, Vec<usize>)> {
    let local = 1 + RSA_NUM_LIMBS + RSA_MUL_GADGET_CONSTRAINTS;
    vec![
        (local, (0..n).collect()),
        (RSA_NUM_LIMBS, vec![RSA_EXP_OUTPUT_ROW]),
        (4 * RSA_NUM_LIMBS, (0..n - 1).collect()),
    ]
}

#[cfg(test)]
mod sound_measure {
    use super::*;
    use crate::rsa2048_exp_air::{build_rsa_exp_multirow_layout, fill_rsa_exp_multirow};
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
    use crate::sound::Ext;
    use ark_ff::Field;
    use num_bigint::BigUint;
    use rand::{Rng, SeedableRng};
    use std::time::Instant;

    fn gen_biguint(rng: &mut rand::rngs::StdRng, bits: u32) -> BigUint {
        let bytes = ((bits + 7) / 8) as usize;
        let mut v = vec![0u8; bytes];
        rng.fill(&mut v[..]);
        let mut x = BigUint::from_bytes_le(&v);
        x &= (BigUint::from(1u8) << bits) - BigUint::from(1u8);
        x
    }
    fn gen_biguint_below(rng: &mut rand::rngs::StdRng, n: &BigUint) -> BigUint {
        let bits = n.bits() as u32;
        loop {
            let c = gen_biguint(rng, bits);
            if &c < n {
                return c;
            }
        }
    }

    /// L1/L3/L5 proof-size / timing for the sound RSA-2048 exponentiation
    /// `s^65537 mod n`.  Env: SOUND_QUERIES (55/81/108), SOUND_MASK_DEG
    /// (128/192/256).
    #[test]
    #[ignore]
    fn rsa_sound_measure() {
        // Query count and hiding-mask degree are DERIVED from the low-degree-test
        // code rate ρ0 = deg_bound/|H0| (= 1/4 at check_shape's shape bound), NOT
        // inherited as the ESORICS/basic-AIR constant (which held at ρ0 = 1/32, where
        // d0+1 = T): masking inflates deg_bound far above the trace length, so the
        // tested rate is coarser and r must track it or the Johnson query term
        // (√ρ0+η0)^r falls short of the NIST target. Env SOUND_QUERIES / SOUND_MASK_DEG
        // may only RAISE these above the rate-safe floors, never lower them.
        let q_override = std::env::var("SOUND_QUERIES").ok().and_then(|v| v.parse::<usize>().ok());
        let m_override = std::env::var("SOUND_MASK_DEG").ok().and_then(|v| v.parse::<usize>().ok());
        // Target inverse code rate 1/ρ0 (default 32 = analysed rate 1/32, r=55/81/108,
        // the thesis headline matching Theorem 5.3's ρ0=2^-R, R=5; set SOUND_INV_RATE=4
        // for the deployment-efficient 1/4 variant, r=144/212/283). r and the domain
        // both derive from it so they always stay consistent.
        let inv_rate = std::env::var("SOUND_INV_RATE").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(32);
        let r_floor = crate::stark_level::num_queries_for_blowup(inv_rate); // Johnson floor at ρ0 = 1/inv_rate
        let queries = q_override.map_or(r_floor, |q| q.max(r_floor));
        let mask_deg = {
            let floor = 2 * queries + 2 * crate::permutation_argument::EXT_DEGREE + 1;
            m_override.map_or(floor, |m| m.max(floor))
        };
        let level = match crate::stark_level::NIST_LEVEL { 1 => "L1", 3 => "L3", 5 => "L5", _ => "custom" };

        let mut rng = rand::rngs::StdRng::seed_from_u64(0x12_3456_789A);
        let n = (gen_biguint(&mut rng, 2046) << 1) | BigUint::from(1u8);
        let s = gen_biguint_below(&mut rng, &n);
        let em = s.modpow(&BigUint::from(65_537u32), &n);

        let n_trace = 32usize;
        let (layout, width) = build_rsa_exp_multirow_layout(0);
        let mut trace = (0..width).map(|_| vec![F::ZERO; n_trace]).collect::<Vec<_>>();
        fill_rsa_exp_multirow(&mut trace, &layout, n_trace, &n, &s, &em);

        let groups = rsa_exp_groups(n_trace);
        let total: usize = groups.iter().map(|g| g.0).sum();
        let cf = RsaConsts::<F>::new();
        let ce = RsaConsts::<Ext>::new();
        let eval_f = |c: &[F], nx: &[F]| eval_rsa_exp_all(c, nx, &layout, &cf);
        let eval_e = |c: &[Ext], nx: &[Ext]| eval_rsa_exp_all(c, nx, &layout, &ce);
        let mut nxt_cols: Vec<usize> = Vec::new();
        for base in [layout.acc_base, layout.s_base, layout.n_base, layout.em_base] {
            for i in 0..RSA_NUM_LIMBS {
                nxt_cols.push(base + i);
            }
        }
        let deg_bound = (2 * (n_trace + mask_deg)).next_power_of_two();
        let mut blowup = 16usize;
        while inv_rate * deg_bound > n_trace * blowup {
            blowup *= 2;
        }
        let air = BoundAir {
            n_trace, blowup, width, secret_cols: width, nxt_cols: &nxt_cols,
            groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        eprintln!(
            "RSA-2048 sound AIR [{level}]: width={width} n_trace={n_trace} blowup={blowup} r={queries} deg_bound={deg_bound} cons={total}"
        );
        let ph = [1u8; 32];
        let seed = [2u8; 32];
        let ds = b"rsa2048-sound";
        let t = Instant::now();
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let prove_s = t.elapsed().as_secs_f64();
        let bytes = serialize_bound(&proof);
        let t = Instant::now();
        let ok = verify_bound(&air, &proof, ph, ds, &[], &eval_e).is_ok();
        let verify_s = t.elapsed().as_secs_f64();
        eprintln!(
            "HONEST: verify={ok} proof={:.3} MiB prove={prove_s:.2}s verify={verify_s:.3}s",
            bytes.len() as f64 / 1048576.0
        );
        assert!(ok, "honest RSA sound proof must verify");
        let mut bad = trace.clone();
        bad[layout.acc_base][5] = bad[layout.acc_base][5] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &[], &eval_e).is_ok();
        eprintln!("TAMPERED (acc): verify={bad_ok}");
        assert!(!bad_ok, "tampered RSA trace must reject");
    }
}
