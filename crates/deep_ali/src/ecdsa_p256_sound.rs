//! Field-generic (sound-prover) P-256 ECDSA verify AIR gadget constraints.
//!
//! Faithful field-generic ports of the base-field gadget evaluators in
//! `p256_field_air` / `p256_group_air` / `p256_scalar_mul_air` and the
//! end-to-end multi-row composer in `p256_ecdsa_verify_multirow_air`,
//! evaluable over the extension field `Ext` as the OOD DEEP quotient
//! requires.  Each gadget is validated bit-identical to its base-field
//! counterpart over `F` (see tests), so wrapping the composer in the
//! sound `BoundAir` prover (masking + blinder = ZK) proves exactly the
//! same ECDSA-P256 verification relation the thesis measures, now with
//! trace-binding soundness (DEEP-ALI) instead of the per-query-recheck
//! gap.
//!
//! ECDSA-P256 has NO in-circuit hash: the message representative `e` and
//! the modular steps (`w = s^-1`, `u1 = e·w`, `u2 = r·w`) are computed by
//! the verifier; the scalar bits `u1`/`u2` enter the circuit as PUBLIC
//! inputs.  So the circuit is the double-scalar-mult `R = u1·G + u2·Q`
//! plus the inverse-free affine-x check `R.X ≡ r·R.Z (mod p)` (or `r+n`).
//!
//! Public-input binding (what makes the proof an ECDSA *verification*):
//!   * Row-constant publics (G, Q, r, n): baked as constants in the
//!     constraint evaluator — the verifier evaluates the same constants,
//!     so the pin `cur[base+i] - gx[i]` binds the trace column to the
//!     public value.  These are evaluable at the OOD point z.
//!   * Per-row-varying publics (the u1/u2 scalar bits): row-indexed, so
//!     they CANNOT be baked at z.  Two trailing PUBLIC columns carry them
//!     (checked by `verify_bound` against the verifier-supplied values);
//!     an equality pin ties the interior ladder `bit_cell` to the bound
//!     public column.
#![allow(non_snake_case)]

use ark_ff::Field;
use ark_goldilocks::Goldilocks as F;
use core::ops::{Add, Mul, Sub};

use crate::sound::Ext;
use crate::tower_field::TowerField;

use crate::p256_field::{LIMB_BITS, NUM_LIMBS, P_LIMBS_TIGHT};
use crate::p256_field_air::{
    mul_carry_bit_cell, AddGadgetLayout, FreezeGadgetLayout, MulGadgetLayout, SelectGadgetLayout,
    SubGadgetLayout, MUL_CARRY_BITS, MUL_CARRY_OFFSET, MUL_CARRY_POSITIONS,
    MUL_SCHOOLBOOK_POSITIONS,
};
use crate::p256_group_air::{GroupAddGadgetLayout, GroupDoubleGadgetLayout};
use crate::p256_scalar_mul_air::ScalarMulStepGadgetLayout;
use crate::p256_ecdsa_verify_multirow_air::{order_n_field, EcdsaVerifyMultirowLayout};

/// Algebra over which the ECDSA-P256 constraints are evaluated: the base
/// field `F` (honest trace / completeness) or the extension `Ext` (the
/// OOD DEEP quotient point `z`).
pub trait P256Alg: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> {
    fn embed(x: F) -> Self;
}
impl P256Alg for F {
    fn embed(x: F) -> Self {
        x
    }
}
impl P256Alg for Ext {
    fn embed(x: F) -> Self {
        <Ext as TowerField>::from_fp(x)
    }
}

const LB: usize = LIMB_BITS as usize; // 26

/// Public constants of the P-256 field constraint system in the
/// evaluation field.
pub struct P256Consts<A> {
    zero: A,
    one: A,
    /// 2^0 .. 2^(MUL_CARRY_BITS-1).  `pow2[LB]` = 2^26 is the limb radix.
    pow2: Vec<A>,
    /// The tight-form limbs of p, embedded.
    p: Vec<A>,
    /// The symmetric-carry bias `2^(MUL_CARRY_BITS-1)`, embedded.
    mul_carry_offset: A,
}
impl<A: P256Alg> P256Consts<A> {
    pub fn new() -> Self {
        P256Consts {
            zero: A::embed(F::ZERO),
            one: A::embed(F::ONE),
            pow2: (0..MUL_CARRY_BITS as u32)
                .map(|b| A::embed(F::from(1u64 << b)))
                .collect(),
            p: P_LIMBS_TIGHT.iter().map(|&v| A::embed(F::from(v as u64))).collect(),
            mul_carry_offset: A::embed(F::from(MUL_CARRY_OFFSET as u64)),
        }
    }
}
impl<A: P256Alg> Default for P256Consts<A> {
    fn default() -> Self {
        Self::new()
    }
}

/// Embedded public inputs of one ECDSA-P256 statement, plus the indices
/// of the two trailing public scalar-bit columns.
pub struct EcdsaPubConsts<A> {
    gx: Vec<A>,
    gy: Vec<A>,
    qx: Vec<A>,
    qy: Vec<A>,
    r: Vec<A>,
    n: Vec<A>,
    /// Trailing public column carrying the u1 scalar bits (MSB-first).
    pub pub_u1_col: usize,
    /// Trailing public column carrying the u2 scalar bits (MSB-first).
    pub pub_u2_col: usize,
}
impl<A: P256Alg> EcdsaPubConsts<A> {
    pub fn new(
        gx: &[F; NUM_LIMBS],
        gy: &[F; NUM_LIMBS],
        qx: &[F; NUM_LIMBS],
        qy: &[F; NUM_LIMBS],
        r: &[F; NUM_LIMBS],
        pub_u1_col: usize,
        pub_u2_col: usize,
    ) -> Self {
        let emb = |v: &[F; NUM_LIMBS]| v.iter().map(|&x| A::embed(x)).collect::<Vec<_>>();
        let n_fe = order_n_field();
        EcdsaPubConsts {
            gx: emb(gx),
            gy: emb(gy),
            qx: emb(qx),
            qy: emb(qy),
            r: emb(r),
            n: (0..NUM_LIMBS)
                .map(|i| A::embed(F::from(n_fe.limbs[i] as u64)))
                .collect(),
            pub_u1_col,
            pub_u2_col,
        }
    }
}

// ─────────────────────────────────────────────────────────────────────
//  ATOMIC FIELD GADGETS (field-generic ports of p256_field_air)
// ─────────────────────────────────────────────────────────────────────

/// 260 booleanity + 10 limb-pack range-check (booleanity first, then
/// pack) — matches `eval_element_range_check`.
fn range_check_g<A: P256Alg>(
    cur: &[A],
    limbs_base: usize,
    bits_base: usize,
    k: &P256Consts<A>,
    out: &mut Vec<A>,
) {
    for i in 0..NUM_LIMBS {
        for b in 0..LB {
            let cell = cur[bits_base + i * LB + b];
            out.push(cell * (k.one - cell));
        }
    }
    for i in 0..NUM_LIMBS {
        let mut s = k.zero;
        for b in 0..LB {
            s = s + k.pow2[b] * cur[bits_base + i * LB + b];
        }
        out.push(cur[limbs_base + i] - s);
    }
}

pub fn eval_add_gadget_g<A: P256Alg>(cur: &[A], layout: &AddGadgetLayout, k: &P256Consts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check_g(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    let radix = k.pow2[LB];
    for kk in 0..NUM_LIMBS {
        let a_k = cur[layout.a_limbs_base + kk];
        let b_k = cur[layout.b_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        let carry_k = cur[layout.carries_base + kk];
        let carry_in = if kk == 0 { k.zero } else { cur[layout.carries_base + kk - 1] };
        out.push(a_k + b_k + carry_in - c_k - radix * carry_k);
    }
    for kk in 0..NUM_LIMBS - 1 {
        let cy = cur[layout.carries_base + kk];
        out.push(cy * (k.one - cy));
    }
    out.push(cur[layout.carries_base + NUM_LIMBS - 1]);
    out
}

pub fn eval_sub_gadget_g<A: P256Alg>(cur: &[A], layout: &SubGadgetLayout, k: &P256Consts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check_g(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    let radix = k.pow2[LB];
    let net_out = |kk: usize| -> A { cur[layout.c_pos_base + kk] - cur[layout.c_neg_base + kk] };
    for kk in 0..NUM_LIMBS {
        let a_k = cur[layout.a_limbs_base + kk];
        let b_k = cur[layout.b_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        let p_k = k.p[kk];
        let carry_in = if kk == 0 { k.zero } else { net_out(kk - 1) };
        out.push(a_k + p_k - b_k + carry_in - c_k - radix * net_out(kk));
    }
    for kk in 0..NUM_LIMBS {
        let cp = cur[layout.c_pos_base + kk];
        out.push(cp * (k.one - cp));
    }
    for kk in 0..NUM_LIMBS {
        let cn = cur[layout.c_neg_base + kk];
        out.push(cn * (k.one - cn));
    }
    for kk in 0..NUM_LIMBS {
        out.push(cur[layout.c_pos_base + kk] * cur[layout.c_neg_base + kk]);
    }
    out.push(cur[layout.c_pos_base + NUM_LIMBS - 1] + cur[layout.c_neg_base + NUM_LIMBS - 1]);
    out
}

pub fn eval_mul_gadget_g<A: P256Alg>(cur: &[A], layout: &MulGadgetLayout, k: &P256Consts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check_g(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    range_check_g(cur, layout.q_limbs_base, layout.q_bits_base, k, &mut out);
    let signed_carry = |kk: usize| -> A {
        if kk >= MUL_CARRY_POSITIONS {
            return k.zero;
        }
        let mut biased = k.zero;
        for b in 0..MUL_CARRY_BITS {
            biased = biased + k.pow2[b] * cur[mul_carry_bit_cell(layout, kk, b)];
        }
        biased - k.mul_carry_offset
    };
    let radix = k.pow2[LB];
    for kk in 0..MUL_SCHOOLBOOK_POSITIONS {
        let mut p_ab = k.zero;
        let mut p_qp = k.zero;
        let i_lo = kk.saturating_sub(NUM_LIMBS - 1);
        let i_hi = core::cmp::min(NUM_LIMBS - 1, kk);
        for i in i_lo..=i_hi {
            let j = kk - i;
            p_ab = p_ab + cur[layout.a_limbs_base + i] * cur[layout.b_limbs_base + j];
            p_qp = p_qp + cur[layout.q_limbs_base + i] * k.p[j];
        }
        let c_k = if kk < NUM_LIMBS { cur[layout.c_limbs_base + kk] } else { k.zero };
        let carry_in = if kk == 0 { k.zero } else { signed_carry(kk - 1) };
        let carry_out = signed_carry(kk);
        out.push(p_ab - p_qp - c_k + carry_in - radix * carry_out);
    }
    for kk in 0..MUL_CARRY_POSITIONS {
        for b in 0..MUL_CARRY_BITS {
            let cell = cur[mul_carry_bit_cell(layout, kk, b)];
            out.push(cell * (k.one - cell));
        }
    }
    out
}

/// Square = mul with a == b (the base `eval_square_gadget` is literally
/// `eval_mul_gadget`).
pub fn eval_square_gadget_g<A: P256Alg>(cur: &[A], layout: &MulGadgetLayout, k: &P256Consts<A>) -> Vec<A> {
    eval_mul_gadget_g(cur, layout, k)
}

pub fn eval_select_gadget_g<A: P256Alg>(cur: &[A], layout: &SelectGadgetLayout, k: &P256Consts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check_g(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    let sel = cur[layout.sel_cell];
    for kk in 0..NUM_LIMBS {
        let a_k = cur[layout.a_limbs_base + kk];
        let b_k = cur[layout.b_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        out.push(c_k - b_k - sel * (a_k - b_k));
    }
    out.push(sel * (k.one - sel));
    out
}

pub fn eval_freeze_gadget_g<A: P256Alg>(cur: &[A], layout: &FreezeGadgetLayout, k: &P256Consts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check_g(cur, layout.diff_limbs_base, layout.diff_bits_base, k, &mut out);
    range_check_g(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    let radix = k.pow2[LB];
    let net_out = |kk: usize| -> A { cur[layout.c_pos_base + kk] - cur[layout.c_neg_base + kk] };
    for kk in 0..NUM_LIMBS {
        let a_k = cur[layout.a_limbs_base + kk];
        let p_k = k.p[kk];
        let diff_k = cur[layout.diff_limbs_base + kk];
        let carry_in = if kk == 0 { k.zero } else { net_out(kk - 1) };
        out.push(a_k - p_k - diff_k + carry_in - radix * net_out(kk));
    }
    for kk in 0..NUM_LIMBS {
        let cp = cur[layout.c_pos_base + kk];
        out.push(cp * (k.one - cp));
    }
    for kk in 0..NUM_LIMBS {
        let cn = cur[layout.c_neg_base + kk];
        out.push(cn * (k.one - cn));
    }
    for kk in 0..NUM_LIMBS {
        out.push(cur[layout.c_pos_base + kk] * cur[layout.c_neg_base + kk]);
    }
    out.push(cur[layout.c_pos_base + NUM_LIMBS - 1]);
    let c_neg_9 = cur[layout.c_neg_base + NUM_LIMBS - 1];
    for kk in 0..NUM_LIMBS {
        let a_k = cur[layout.a_limbs_base + kk];
        let diff_k = cur[layout.diff_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        out.push(c_k - diff_k - c_neg_9 * (a_k - diff_k));
    }
    out
}

// ─────────────────────────────────────────────────────────────────────
//  GROUP GADGETS (pure compositions of the field gadgets)
// ─────────────────────────────────────────────────────────────────────

pub fn eval_group_add_gadget_g<A: P256Alg>(
    cur: &[A],
    layout: &GroupAddGadgetLayout,
    k: &P256Consts<A>,
) -> Vec<A> {
    let mut out = Vec::new();
    for m in &layout.muls {
        out.extend(eval_mul_gadget_g(cur, m, k));
    }
    for a in &layout.adds {
        out.extend(eval_add_gadget_g(cur, a, k));
    }
    for s in &layout.subs {
        out.extend(eval_sub_gadget_g(cur, s, k));
    }
    for f in &layout.freezes_after_adds {
        out.extend(eval_freeze_gadget_g(cur, f, k));
    }
    for f in &layout.freezes_after_subs {
        out.extend(eval_freeze_gadget_g(cur, f, k));
    }
    out
}

pub fn eval_group_double_gadget_g<A: P256Alg>(
    cur: &[A],
    layout: &GroupDoubleGadgetLayout,
    k: &P256Consts<A>,
) -> Vec<A> {
    let mut out = Vec::new();
    for m in &layout.muls {
        out.extend(eval_mul_gadget_g(cur, m, k));
    }
    for a in &layout.adds {
        out.extend(eval_add_gadget_g(cur, a, k));
    }
    for s in &layout.subs {
        out.extend(eval_sub_gadget_g(cur, s, k));
    }
    for f in &layout.freezes_after_adds {
        out.extend(eval_freeze_gadget_g(cur, f, k));
    }
    for f in &layout.freezes_after_subs {
        out.extend(eval_freeze_gadget_g(cur, f, k));
    }
    out
}

pub fn eval_scalar_mul_step_gadget_g<A: P256Alg>(
    cur: &[A],
    layout: &ScalarMulStepGadgetLayout,
    k: &P256Consts<A>,
) -> Vec<A> {
    let mut out = Vec::new();
    out.extend(eval_group_double_gadget_g(cur, &layout.double_layout, k));
    out.extend(eval_group_add_gadget_g(cur, &layout.add_layout, k));
    out.extend(eval_select_gadget_g(cur, &layout.select_x, k));
    out.extend(eval_select_gadget_g(cur, &layout.select_y, k));
    out.extend(eval_select_gadget_g(cur, &layout.select_z, k));
    out
}

// ─────────────────────────────────────────────────────────────────────
//  END-TO-END MULTI-ROW COMPOSER (field-generic, UNGATED)
// ─────────────────────────────────────────────────────────────────────
//
// Emits every constraint on every row (no `if in_chain`); the sound
// prover's `groups` (see `ecdsa_verify_groups`) gate each block to its
// row-set with a complement-vanishing multiplier.  Emission order MUST
// match the group order below.

/// Field-generic port of `eval_ecdsa_verify_multirow_per_row`, UNGATED.
pub fn eval_ecdsa_verify_g<A: P256Alg>(
    cur: &[A],
    nxt: &[A],
    layout: &EcdsaVerifyMultirowLayout,
    k: &P256Consts<A>,
    pc: &EcdsaPubConsts<A>,
) -> Vec<A> {
    let nl = NUM_LIMBS;
    let mut out = Vec::new();

    // (1) DSM local: both scalar-mult step gadgets (fire on chain rows).
    out.extend(eval_scalar_mul_step_gadget_g(cur, &layout.dsm.step_a, k));
    out.extend(eval_scalar_mul_step_gadget_g(cur, &layout.dsm.step_b, k));

    // (2) DSM boundary: chain output == r_proj column (row k-1).
    let push_boundary = |out: &mut Vec<A>, chain_base: usize, proj_base: usize| {
        for i in 0..nl {
            out.push(cur[chain_base + i] - cur[proj_base + i]);
        }
    };
    push_boundary(&mut out, layout.dsm.step_a.select_x.c_limbs_base, layout.dsm.r_a_proj_x_base);
    push_boundary(&mut out, layout.dsm.step_a.select_y.c_limbs_base, layout.dsm.r_a_proj_y_base);
    push_boundary(&mut out, layout.dsm.step_a.select_z.c_limbs_base, layout.dsm.r_a_proj_z_base);
    push_boundary(&mut out, layout.dsm.step_b.select_x.c_limbs_base, layout.dsm.r_b_proj_x_base);
    push_boundary(&mut out, layout.dsm.step_b.select_y.c_limbs_base, layout.dsm.r_b_proj_y_base);
    push_boundary(&mut out, layout.dsm.step_b.select_z.c_limbs_base, layout.dsm.r_b_proj_z_base);

    // (3) DSM acc transition: acc[r+1] == select[r] (rows 0..k-2).
    for (acc, sel) in [
        (layout.dsm.step_a.acc_x_base, layout.dsm.step_a.select_x.c_limbs_base),
        (layout.dsm.step_a.acc_y_base, layout.dsm.step_a.select_y.c_limbs_base),
        (layout.dsm.step_a.acc_z_base, layout.dsm.step_a.select_z.c_limbs_base),
        (layout.dsm.step_b.acc_x_base, layout.dsm.step_b.select_x.c_limbs_base),
        (layout.dsm.step_b.acc_y_base, layout.dsm.step_b.select_y.c_limbs_base),
        (layout.dsm.step_b.acc_z_base, layout.dsm.step_b.select_z.c_limbs_base),
    ] {
        for i in 0..nl {
            out.push(nxt[acc + i] - cur[sel + i]);
        }
    }

    // (4) DSM r_proj column-constancy (rows 0..k-1, links k-1 -> k).
    for base in &[
        layout.dsm.r_a_proj_x_base, layout.dsm.r_a_proj_y_base, layout.dsm.r_a_proj_z_base,
        layout.dsm.r_b_proj_x_base, layout.dsm.r_b_proj_y_base, layout.dsm.r_b_proj_z_base,
    ] {
        for i in 0..nl {
            out.push(nxt[*base + i] - cur[*base + i]);
        }
    }

    // (5) TAIL (row k): R = R_a + R_b; r+n; r·R.Z; (r+n)·R.Z; select;
    //     R.X == selected; n column == n constant.
    out.extend(eval_group_add_gadget_g(cur, &layout.group_add, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_rn, k));
    out.extend(eval_freeze_gadget_g(cur, &layout.freeze_rn, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_r, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_rn, k));
    out.extend(eval_select_gadget_g(cur, &layout.select, k));
    for i in 0..nl {
        out.push(cur[layout.group_add.result_x3_limbs_base + i] - cur[layout.select.c_limbs_base + i]);
    }
    for i in 0..nl {
        out.push(cur[layout.n_const_base + i] - pc.n[i]);
    }

    // (6) PUBLIC-INPUT BINDING.
    //  (6a) scalar-bit equality pins: ladder bit == bound public column.
    out.push(cur[layout.dsm.step_a.bit_cell] - cur[pc.pub_u1_col]);
    out.push(cur[layout.dsm.step_b.bit_cell] - cur[pc.pub_u2_col]);
    //  (6b) G / Q base-point pins (baked public constants).
    let push_limb_pin = |out: &mut Vec<A>, base: usize, want: &[A]| {
        for i in 0..nl {
            out.push(cur[base + i] - want[i]);
        }
    };
    push_limb_pin(&mut out, layout.dsm.step_a.base_x_base, &pc.gx);
    push_limb_pin(&mut out, layout.dsm.step_a.base_y_base, &pc.gy);
    push_limb_pin(&mut out, layout.dsm.step_b.base_x_base, &pc.qx);
    push_limb_pin(&mut out, layout.dsm.step_b.base_y_base, &pc.qy);
    //  (6c) signature-r column pin (tail row).
    push_limb_pin(&mut out, layout.r_base, &pc.r);

    out
}

/// Row-gating groups for the ungated composer, in the exact emission
/// order of `eval_ecdsa_verify_g`.  `height` is the trace height (power
/// of two); `k = layout.k_steps` scalar-mult steps occupy rows `0..k`,
/// and the verify tail occupies row `k`.
pub fn ecdsa_verify_groups(
    layout: &EcdsaVerifyMultirowLayout,
    _height: usize,
) -> Vec<(usize, Vec<usize>)> {
    use crate::p256_scalar_mul_air::scalar_mul_step_gadget_constraints;
    let nl = NUM_LIMBS;
    let k = layout.k_steps;
    let range = |a: usize, b: usize| (a..b).collect::<Vec<_>>(); // [a, b)
    let single = |r: usize| vec![r];

    let step_cons = scalar_mul_step_gadget_constraints(&layout.dsm.step_a)
        + scalar_mul_step_gadget_constraints(&layout.dsm.step_b);
    let tail_cons = crate::p256_ecdsa_verify_multirow_air::ecdsa_verify_tail_constraints(layout);

    let mut g: Vec<(usize, Vec<usize>)> = Vec::new();
    // (1) DSM local, rows 0..k
    g.push((step_cons, range(0, k)));
    // (2) DSM boundary, row k-1
    g.push((6 * nl, single(k - 1)));
    // (3) DSM acc transition, rows 0..k-1
    g.push((2 * 3 * nl, range(0, k - 1)));
    // (4) DSM r_proj constancy, rows 0..k
    g.push((6 * nl, range(0, k)));
    // (5) TAIL, row k
    g.push((tail_cons, single(k)));
    // (6a) scalar-bit equality pins, rows 0..k
    g.push((2, range(0, k)));
    // (6b) G/Q base pins, rows 0..k
    g.push((4 * nl, range(0, k)));
    // (6c) signature-r pin, row k
    g.push((nl, single(k)));
    g
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::p256_ecdsa_verify_multirow_air::{
        build_ecdsa_verify_multirow_layout, ecdsa_verify_multirow_constraints,
        eval_ecdsa_verify_multirow_per_row, fill_ecdsa_verify_multirow, EcdsaVerifyPublicInputs,
    };
    use crate::p256_group::GENERATOR;
    use crate::p256_field::FieldElement;

    fn z_one() -> FieldElement {
        let mut t = FieldElement::zero();
        t.limbs[0] = 1;
        t
    }
    fn identity() -> (FieldElement, FieldElement, FieldElement) {
        let mut y = FieldElement::zero();
        y.limbs[0] = 1;
        (FieldElement::zero(), y, FieldElement::zero())
    }

    /// Build a filled honest trace for a small k and return
    /// (trace, layout, width, n_trace, pub_inputs, a_bits, b_bits).
    fn honest_trace(
        k: usize,
    ) -> (
        Vec<Vec<F>>,
        EcdsaVerifyMultirowLayout,
        usize,
        usize,
        EcdsaVerifyPublicInputs,
        Vec<bool>,
        Vec<bool>,
    ) {
        let (layout, total) = build_ecdsa_verify_multirow_layout(0, k);
        let n_trace = (k + 1).next_power_of_two();
        let g = *GENERATOR;
        let q = g.double();
        let zo = z_one();
        let (ix, iy, iz) = identity();

        let a_bits: Vec<bool> = (0..k).map(|i| i % 3 == 0).collect();
        let b_bits: Vec<bool> = (0..k).map(|i| i % 2 == 1).collect();

        // Compute R = u1·G + u2·Q natively (MSB-first double-and-add,
        // matching the in-circuit ladder) and set r = affine_x(R).  This
        // avoids a throwaway asserting fill.
        let ladder = |base: &crate::p256_group::AffinePoint, bits: &[bool]| {
            let mut acc = crate::p256_group::AffinePoint::identity();
            for &bit in bits {
                acc = acc.double();
                if bit {
                    acc = acc.add(base);
                }
            }
            acc
        };
        let r_a = ladder(&g, &a_bits);
        let r_b = ladder(&q, &b_bits);
        let big_r = r_a.add(&r_b);
        assert!(!big_r.infinity, "degenerate R = infinity; pick other bits");
        let mut r_fe = big_r.x;
        r_fe.freeze();

        let mut trace = vec![vec![F::ZERO; n_trace]; total];
        fill_ecdsa_verify_multirow(
            &mut trace, &layout, n_trace,
            (&ix, &iy, &iz), (&g.x, &g.y, &zo), &a_bits,
            (&ix, &iy, &iz), (&q.x, &q.y, &zo), &b_bits,
            &r_fe,
        );
        let pubin = EcdsaVerifyPublicInputs::new(&a_bits, &b_bits, &g.x, &g.y, &q.x, &q.y, &r_fe);
        (trace, layout, total, n_trace, pubin, a_bits, b_bits)
    }

    /// Each generic field/group gadget must be bit-identical to its
    /// base-field counterpart on an honest trace, every row.
    #[test]
    fn gadgets_match_base_field() {
        let k = 4usize;
        let (trace, layout, _total, n_trace, pubin, _a, _b) = honest_trace(k);
        let consts = P256Consts::<F>::new();

        for row in 0..n_trace {
            let cur: Vec<F> = trace.iter().map(|c| c[row]).collect();
            // step gadgets
            let base_a =
                crate::p256_scalar_mul_air::eval_scalar_mul_step_gadget(&cur, &layout.dsm.step_a);
            let gen_a = eval_scalar_mul_step_gadget_g(&cur, &layout.dsm.step_a, &consts);
            assert_eq!(base_a, gen_a, "step_a mismatch at row {row}");
            let base_b =
                crate::p256_scalar_mul_air::eval_scalar_mul_step_gadget(&cur, &layout.dsm.step_b);
            let gen_b = eval_scalar_mul_step_gadget_g(&cur, &layout.dsm.step_b, &consts);
            assert_eq!(base_b, gen_b, "step_b mismatch at row {row}");
            // tail group-add
            let base_ga = crate::p256_group_air::eval_group_add_gadget(&cur, &layout.group_add);
            let gen_ga = eval_group_add_gadget_g(&cur, &layout.group_add, &consts);
            assert_eq!(base_ga, gen_ga, "group_add mismatch at row {row}");
        }
        let _ = pubin;
    }

    /// On an honest trace, every group's constraints vanish on its
    /// row-set (completeness of the ungated composer + groups), and the
    /// per-row generic composer matches the base composer where the base
    /// fires.
    #[test]
    fn verify_sound_groups_complete() {
        let k = 4usize;
        let (trace, layout, _total, n_trace, pubin, _a, _b) = honest_trace(k);
        let consts = P256Consts::<F>::new();
        let base_w = layout.width;
        let pc = EcdsaPubConsts::<F>::new(
            &pubin.gx, &pubin.gy, &pubin.qx, &pubin.qy, &pubin.r, base_w, base_w + 1,
        );

        // Assemble cur/nxt including the two trailing public bit columns.
        let u1_col: Vec<F> = (0..n_trace).map(|r| if r < k { pubin.u1_bits[r] } else { F::ZERO }).collect();
        let u2_col: Vec<F> = (0..n_trace).map(|r| if r < k { pubin.u2_bits[r] } else { F::ZERO }).collect();
        let row_vec = |row: usize| -> Vec<F> {
            let mut v: Vec<F> = trace.iter().map(|c| c[row]).collect();
            v.push(u1_col[row]);
            v.push(u2_col[row]);
            v
        };

        let groups = ecdsa_verify_groups(&layout, n_trace);
        // sanity: group total == base composer constraint count.
        let total: usize = groups.iter().map(|g| g.0).sum();
        assert_eq!(
            total,
            ecdsa_verify_multirow_constraints(&layout),
            "group total != base composer constraint count"
        );

        for row in 0..n_trace {
            let cur = row_vec(row);
            let nxt = row_vec((row + 1) % n_trace);
            let cv = eval_ecdsa_verify_g(&cur, &nxt, &layout, &consts, &pc);
            assert_eq!(cv.len(), total, "constraint count at row {row}");
            // Walk groups; each constraint must be 0 on its firing rows.
            let mut j = 0usize;
            for (cnt, rows) in &groups {
                let fires = rows.contains(&row);
                for _ in 0..*cnt {
                    if fires {
                        assert_eq!(cv[j], F::ZERO, "group constraint {j} nonzero at firing row {row}");
                    }
                    j += 1;
                }
            }
        }
    }

    /// End-to-end sound (DEEP-ALI + masking/blinder = ZK) ECDSA-P256
    /// proof: honest accepts, a tampered interior witness rejects.
    /// Parameterised by `k` (scalar-mult steps).
    fn run_sound(k: usize, label: &str) {
        run_sound_params(k, 55, 128, label);
    }

    /// Full sound prove/verify/tamper with explicit security parameters.
    /// `queries` (r) and `mask_deg` select the Level-1/3/5 target
    /// (r = 55/81/108, mask_deg = 128/192/256).  `blowup` and `deg_bound`
    /// are derived to satisfy the shape bound at rate 1/4.
    fn run_sound_params(k: usize, queries: usize, mask_deg: usize, label: &str) {
        use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
        use crate::sound::Ext;
        use std::time::Instant;

        let (trace0, layout, width, n_trace, pubin, _a, _b) = honest_trace(k);
        let height = n_trace;
        assert!(height.is_power_of_two());

        let groups = ecdsa_verify_groups(&layout, height);
        let total: usize = groups.iter().map(|g| g.0).sum();

        // Append the two public scalar-bit columns.
        let (u1_off, u2_off) = (width, width + 1);
        let mut u1_col = vec![F::ZERO; height];
        let mut u2_col = vec![F::ZERO; height];
        for r in 0..k {
            u1_col[r] = pubin.u1_bits[r];
            u2_col[r] = pubin.u2_bits[r];
        }
        let mut trace = trace0;
        trace.push(u1_col.clone());
        trace.push(u2_col.clone());

        let cf = P256Consts::<F>::new();
        let ce = P256Consts::<Ext>::new();
        let pcf = EcdsaPubConsts::<F>::new(&pubin.gx, &pubin.gy, &pubin.qx, &pubin.qy, &pubin.r, u1_off, u2_off);
        let pce = EcdsaPubConsts::<Ext>::new(&pubin.gx, &pubin.gy, &pubin.qx, &pubin.qy, &pubin.r, u1_off, u2_off);
        let eval_f = |c: &[F], n: &[F]| eval_ecdsa_verify_g(c, n, &layout, &cf, &pcf);
        let eval_e = |c: &[Ext], n: &[Ext]| eval_ecdsa_verify_g(c, n, &layout, &ce, &pce);

        // Minimal nxt_cols: only acc (6×NL) + r_proj (6×NL) columns read shifted.
        let mut nxt_cols: Vec<usize> = Vec::new();
        for base in [
            layout.dsm.step_a.acc_x_base, layout.dsm.step_a.acc_y_base, layout.dsm.step_a.acc_z_base,
            layout.dsm.step_b.acc_x_base, layout.dsm.step_b.acc_y_base, layout.dsm.step_b.acc_z_base,
            layout.dsm.r_a_proj_x_base, layout.dsm.r_a_proj_y_base, layout.dsm.r_a_proj_z_base,
            layout.dsm.r_b_proj_x_base, layout.dsm.r_b_proj_y_base, layout.dsm.r_b_proj_z_base,
        ] {
            for i in 0..NUM_LIMBS {
                nxt_cols.push(base + i);
            }
        }

        // Derive deg_bound from the mask degree, then pick the smallest
        // blowup (>= the rate-1/4 floor) that admits it.
        let deg_bound = (2 * (height + mask_deg)).next_power_of_two();
        let mut blowup = 16usize;
        while 4 * deg_bound > height * blowup {
            blowup *= 2;
        }
        let n0 = height * blowup;
        let air = BoundAir {
            n_trace: height, blowup, width: width + 2, secret_cols: width,
            nxt_cols: &nxt_cols, groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        eprintln!(
            "ECDSA-P256 sound AIR [{label}]: k={k} width={} height={height} blowup={blowup} r={queries} deg_bound={deg_bound} constraints={total}",
            width + 2
        );

        let ph = [7u8; 32];
        let seed = [3u8; 32];
        let ds = b"ecdsa-p256-sound";
        let t = Instant::now();
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let prove_s = t.elapsed().as_secs_f64();
        let bytes = serialize_bound(&proof);
        let t = Instant::now();
        let ok = verify_bound(&air, &proof, ph, ds, &[u1_col.clone(), u2_col.clone()], &eval_e).is_ok();
        let verify_s = t.elapsed().as_secs_f64();
        eprintln!(
            "HONEST: verify={ok} proof={:.3} MiB prove={prove_s:.1}s verify={verify_s:.2}s",
            bytes.len() as f64 / 1048576.0
        );
        assert!(ok, "honest ECDSA-P256 sound proof must verify");

        // Tamper an interior witness cell: r_a_proj_x at row 0 (breaks the
        // r_proj column-constancy constraint).
        let mut bad = trace.clone();
        bad[layout.dsm.r_a_proj_x_base][0] = bad[layout.dsm.r_a_proj_x_base][0] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &[u1_col, u2_col], &eval_e).is_ok();
        eprintln!("TAMPERED (r_a_proj.x): verify={bad_ok}");
        assert!(!bad_ok, "tampered ECDSA-P256 trace must reject");
    }

    #[test]
    fn ecdsa_width_probe() {
        for k in [64usize, 256] {
            let (layout, total) = build_ecdsa_verify_multirow_layout(0, k);
            let height = (k + 1).next_power_of_two();
            let width = total + 2;
            let n0 = height * 16;
            let lde_gib = (width as f64) * (n0 as f64) * 8.0 / (1024.0 * 1024.0 * 1024.0);
            eprintln!(
                "k={k}: base_width={total} width={width} height={height} n0={n0} one-LDE≈{lde_gib:.2} GiB",
                );
            let _ = layout;
        }
    }

    #[test]
    fn ecdsa_sound_prove_verify() {
        run_sound(64, "validate");
    }

    /// K=256 L1/L3/L5 proof-size / timing measurement for Table 5.4.
    /// Width-dominated (~196k cols) ⇒ ~40–50 GiB peak RSS at K=256, an
    /// AWS (Graviton4 r8g.4xlarge) job, not a 16 GB Mac one.
    ///
    /// Env overrides (the AWS harness sweeps these):
    ///   ECDSA_K          number of scalar-mult steps        (default 256)
    ///   ECDSA_QUERIES    r: 55 / 81 / 108 = L1 / L3 / L5    (default 55)
    ///   ECDSA_MASK_DEG   128 / 192 / 256 for L1 / L3 / L5   (default 128)
    #[test]
    #[ignore]
    fn ecdsa_sound_measure() {
        let env_usize = |k: &str, d: usize| {
            std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
        };
        let k = env_usize("ECDSA_K", 256);
        // r and mask_deg are DERIVED from the masked LDT code rate ρ0 = deg_bound/|H0|
        // (= 1/4 at check_shape), not the ESORICS/basic-AIR 1/32 constant: masking
        // inflates deg_bound above the trace length, so r must track the coarser rate
        // (L1/L3/L5 → 144/212/283). Env may only raise r / mask_deg above the floors.
        let q_override = std::env::var("ECDSA_QUERIES").ok().and_then(|v| v.parse::<usize>().ok());
        let m_override = std::env::var("ECDSA_MASK_DEG").ok().and_then(|v| v.parse::<usize>().ok());
        let r_floor = crate::stark_level::num_queries_for_blowup(4);
        let queries = q_override.map_or(r_floor, |q| q.max(r_floor));
        let mask_deg = {
            let floor = 2 * queries + 2 * crate::permutation_argument::EXT_DEGREE + 1;
            m_override.map_or(floor, |m| m.max(floor))
        };
        let level = match crate::stark_level::NIST_LEVEL { 1 => "L1", 3 => "L3", 5 => "L5", _ => "custom" };
        run_sound_params(k, queries, mask_deg, level);
    }
}
