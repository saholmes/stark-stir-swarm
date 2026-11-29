//! Field-generic (sound-prover) Ed25519 AIR gadget constraints.
//! Faithful field-generic ports of the base-field gadget evaluators in
//! `ed25519_field_air` (and later group/scalar/SHA-512), evaluable over
//! the extension field as the OOD DEEP quotient requires.  Each gadget is
//! validated bit-identical to its base-field counterpart over F (see tests).
#![allow(non_snake_case)]
use ark_goldilocks::Goldilocks as F;
use ark_ff::Field;
use core::ops::{Add, Mul, Sub};
use crate::sound::Ext;
use crate::tower_field::TowerField;
use crate::ed25519_field::{NUM_LIMBS, LIMB_WIDTHS};
use crate::ed25519_field_air::{
    mul_partial_products_for_limb, p_limbs, AddGadgetLayout, FreezeGadgetLayout, MulGadgetLayout,
    SelectGadgetLayout, SubGadgetLayout, MUL_CARRY_BITS, MUL_CARRY_OFFSET,
};

pub trait EdAlg: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> {
    fn embed(x: F) -> Self;
}
impl EdAlg for F { fn embed(x: F) -> Self { x } }
impl EdAlg for Ext { fn embed(x: F) -> Self { <Ext as TowerField>::from_fp(x) } }

/// Public constants of the Ed25519 constraint system in the evaluation field.
pub struct EdConsts<A> {
    zero: A,
    one: A,
    pow2: Vec<A>,       // 2^0 .. 2^63
    c19: A,
    mul_carry_offset: A,
    p: Vec<A>,          // the 2^255-19 limbs, embedded
}
impl<A: EdAlg> EdConsts<A> {
    pub fn new() -> Self {
        let pl = p_limbs();
        EdConsts {
            zero: A::embed(F::ZERO),
            one: A::embed(F::ONE),
            pow2: (0..64u32).map(|b| A::embed(F::from(1u64 << b))).collect(),
            c19: A::embed(F::from(19u64)),
            mul_carry_offset: A::embed(F::from(MUL_CARRY_OFFSET)),
            p: pl.iter().map(|&v| A::embed(F::from(v as u64))).collect(),
        }
    }
}

#[inline] fn w(i: usize) -> usize { LIMB_WIDTHS[i] as usize }

/// Range check: 255 booleanity + 10 limb-pack, reading c-limbs at `limbs_base`, bits at `bits_base`.
fn range_check<A: EdAlg>(cur: &[A], limbs_base: usize, bits_base: usize, k: &EdConsts<A>, out: &mut Vec<A>) {
    let mut off = 0usize;
    for i in 0..NUM_LIMBS {
        for b in 0..w(i) { let c = cur[bits_base + off + b]; out.push(c * (k.one - c)); }
        off += w(i);
    }
    let mut off = 0usize;
    for i in 0..NUM_LIMBS {
        let mut s = k.zero;
        for b in 0..w(i) { s = s + k.pow2[b] * cur[bits_base + off + b]; }
        out.push(cur[limbs_base + i] - s);
        off += w(i);
    }
}

pub fn eval_add_gadget_g<A: EdAlg>(cur: &[A], layout: &AddGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    for kk in 0..NUM_LIMBS {
        let radix = k.pow2[w(kk)];
        let a_k = cur[layout.a_limbs_base + kk];
        let b_k = cur[layout.b_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        let carry_k = cur[layout.carries_base + kk];
        let carry_in = if kk == 0 { k.c19 * cur[layout.carries_base + NUM_LIMBS - 1] }
                       else { cur[layout.carries_base + kk - 1] };
        out.push(a_k + b_k + carry_in - c_k - radix * carry_k);
    }
    for kk in 0..NUM_LIMBS { let cy = cur[layout.carries_base + kk]; out.push(cy * (k.one - cy)); }
    out
}

pub fn eval_sub_gadget_g<A: EdAlg>(cur: &[A], layout: &SubGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    let net_out = |kk: usize| -> A { cur[layout.c_pos_base + kk] - cur[layout.c_neg_base + kk] };
    for kk in 0..NUM_LIMBS {
        let radix = k.pow2[w(kk)];
        let a_k = cur[layout.a_limbs_base + kk];
        let b_k = cur[layout.b_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        let net_in = if kk == 0 { k.c19 * net_out(NUM_LIMBS - 1) } else { net_out(kk - 1) };
        out.push(a_k - b_k - net_in - c_k + radix * net_out(kk));
    }
    for kk in 0..NUM_LIMBS { let cp = cur[layout.c_pos_base + kk]; out.push(cp * (k.one - cp)); }
    for kk in 0..NUM_LIMBS { let cn = cur[layout.c_neg_base + kk]; out.push(cn * (k.one - cn)); }
    for kk in 0..NUM_LIMBS { out.push(cur[layout.c_pos_base + kk] * cur[layout.c_neg_base + kk]); }
    out
}

pub fn eval_mul_gadget_g<A: EdAlg>(cur: &[A], layout: &MulGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    let pack_carry_signed = |kk: usize| -> A {
        let mut s = k.zero;
        for b in 0..MUL_CARRY_BITS { s = s + k.pow2[b] * cur[layout.carry_bits_base + kk * MUL_CARRY_BITS + b]; }
        s - k.mul_carry_offset
    };
    for kk in 0..NUM_LIMBS {
        let radix = k.pow2[w(kk)];
        let c_k = cur[layout.c_limbs_base + kk];
        let mut t_k = k.zero;
        for (i, j, factor) in mul_partial_products_for_limb(kk) {
            t_k = t_k + A::embed(F::from(factor as u64)) * cur[layout.a_limbs_base + i] * cur[layout.b_limbs_base + j];
        }
        let carry_in = if kk == 0 { k.c19 * pack_carry_signed(NUM_LIMBS - 1) } else { pack_carry_signed(kk - 1) };
        let carry_k = pack_carry_signed(kk);
        out.push(t_k + carry_in - c_k - radix * carry_k);
    }
    for kk in 0..NUM_LIMBS {
        for b in 0..MUL_CARRY_BITS { let c = cur[layout.carry_bits_base + kk * MUL_CARRY_BITS + b]; out.push(c * (k.one - c)); }
    }
    out
}

pub fn eval_square_gadget_g<A: EdAlg>(cur: &[A], layout: &MulGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    eval_mul_gadget_g(cur, layout, k)
}

pub fn eval_select_gadget_g<A: EdAlg>(cur: &[A], layout: &SelectGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let bit = cur[layout.bit_cell];
    out.push(bit * (k.one - bit));
    for kk in 0..NUM_LIMBS {
        let a_k = cur[layout.a_limbs_base + kk];
        let b_k = cur[layout.b_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        out.push(c_k - a_k - bit * (b_k - a_k));
    }
    out
}

pub fn eval_freeze_gadget_g<A: EdAlg>(cur: &[A], layout: &FreezeGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    range_check(cur, layout.c_limbs_base, layout.c_bits_base, k, &mut out);
    range_check(cur, layout.g_limbs_base, layout.g_bits_base, k, &mut out);
    let s = cur[layout.s_cell];
    for kk in 0..NUM_LIMBS {
        let radix = k.pow2[w(kk)];
        let inp_k = cur[layout.input_limbs_base + kk];
        let c_k = cur[layout.c_limbs_base + kk];
        let p_k = k.p[kk];
        let borrow_in = if kk == 0 { k.zero } else { cur[layout.sub_borrows_base + kk - 1] };
        let borrow_out_term = if kk < NUM_LIMBS - 1 { radix * cur[layout.sub_borrows_base + kk] } else { k.zero };
        out.push(inp_k - s * p_k - borrow_in - c_k + borrow_out_term);
    }
    for kk in 0..(NUM_LIMBS - 1) { let bo = cur[layout.sub_borrows_base + kk]; out.push(bo * (k.one - bo)); }
    out.push(s * (k.one - s));
    for kk in 0..NUM_LIMBS {
        let radix = k.pow2[w(kk)];
        let c_k = cur[layout.c_limbs_base + kk];
        let g_k = cur[layout.g_limbs_base + kk];
        let extra = if kk == 0 { k.c19 } else { k.zero };
        let carry_in = if kk == 0 { k.zero } else { cur[layout.add_carries_base + kk - 1] };
        let carry_out_term = if kk < NUM_LIMBS - 1 { radix * cur[layout.add_carries_base + kk] } else { k.zero };
        out.push(c_k + extra + carry_in - g_k - carry_out_term);
    }
    for kk in 0..(NUM_LIMBS - 1) { let cy = cur[layout.add_carries_base + kk]; out.push(cy * (k.one - cy)); }
    out
}


// ───────────────────────── group gadgets (compositions) ─────────────────────────
use crate::ed25519_field::{D, D2};
use crate::ed25519_group_air::{CondAddGadgetLayout, PointAddGadgetLayout, PointDecompressGadgetLayout, PointDoubleGadgetLayout};
use crate::ed25519_scalar_air::{ScalarReduceGadgetLayout, CARRY_BITS, CARRY_OFFSET, INPUT_LIMBS, L_LIMBS_16, LIMB_BITS, PRODUCT_LIMBS, Q_LIMBS, R_LIMBS};

pub fn eval_point_add_gadget_g<A: EdAlg>(cur: &[A], layout: &PointAddGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let d2 = *D2;
    for kk in 0..NUM_LIMBS { out.push(cur[layout.d2_base + kk] - A::embed(F::from(d2.limbs[kk] as u64))); }
    out.extend(eval_sub_gadget_g(cur, &layout.sub_ym1, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_ym2, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_yp1, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_yp2, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_A, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_B, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_tt, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_C, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_zz, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_D, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_E, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_F, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_G, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_H, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_X3, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_Y3, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_T3, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_Z3, k));
    out
}

pub fn eval_point_double_gadget_g<A: EdAlg>(cur: &[A], layout: &PointDoubleGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    out.extend(eval_mul_gadget_g(cur, &layout.sq_A, k));
    out.extend(eval_mul_gadget_g(cur, &layout.sq_B, k));
    out.extend(eval_mul_gadget_g(cur, &layout.sq_zz, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_C, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_H, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_xy, k));
    out.extend(eval_mul_gadget_g(cur, &layout.sq_xy, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_E, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_G, k));
    out.extend(eval_add_gadget_g(cur, &layout.add_F, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_X3, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_Y3, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_T3, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_Z3, k));
    out
}

pub fn eval_cond_add_gadget_g<A: EdAlg>(cur: &[A], layout: &CondAddGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    out.extend(eval_point_add_gadget_g(cur, &layout.add, k));
    out.extend(eval_select_gadget_g(cur, &layout.sel_x, k));
    out.extend(eval_select_gadget_g(cur, &layout.sel_y, k));
    out.extend(eval_select_gadget_g(cur, &layout.sel_z, k));
    out.extend(eval_select_gadget_g(cur, &layout.sel_t, k));
    out
}

pub fn eval_point_decompress_gadget_g<A: EdAlg>(cur: &[A], layout: &PointDecompressGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    let d = *D;
    for kk in 0..NUM_LIMBS { out.push(cur[layout.d_base + kk] - A::embed(F::from(d.limbs[kk] as u64))); }
    range_check(cur, layout.x_limbs, layout.x_bits, k, &mut out);
    out.extend(eval_mul_gadget_g(cur, &layout.sq_x, k));
    out.extend(eval_mul_gadget_g(cur, &layout.sq_y, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_dx2, k));
    out.extend(eval_mul_gadget_g(cur, &layout.mul_dxy, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_y2m1, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_lhs, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_eq, k));
    for kk in 0..NUM_LIMBS { out.push(cur[layout.sub_eq.c_limbs_base + kk]); }
    let sb = cur[layout.sign_bit];
    out.push(sb * (k.one - sb));
    out.push(cur[layout.x_bits] - sb);
    out
}

/// Uniform 16-bit-limb range check for the scalar-reduce gadget.
fn scalar_range_check<A: EdAlg>(cur: &[A], limbs_base: usize, bits_base: usize, n_limbs: usize, k: &EdConsts<A>, out: &mut Vec<A>) {
    for i in 0..n_limbs {
        for b in 0..LIMB_BITS { let c = cur[bits_base + i * LIMB_BITS + b]; out.push(c * (k.one - c)); }
    }
    for i in 0..n_limbs {
        let mut s = k.zero;
        for b in 0..LIMB_BITS { s = s + k.pow2[b] * cur[bits_base + i * LIMB_BITS + b]; }
        out.push(cur[limbs_base + i] - s);
    }
}

pub fn eval_scalar_reduce_gadget_g<A: EdAlg>(cur: &[A], layout: &ScalarReduceGadgetLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    scalar_range_check(cur, layout.q_limbs_base, layout.q_bits_base, Q_LIMBS, k, &mut out);
    scalar_range_check(cur, layout.r_limbs_base, layout.r_bits_base, R_LIMBS, k, &mut out);
    scalar_range_check(cur, layout.slack_limbs_base, layout.slack_bits_base, R_LIMBS, k, &mut out);
    for _ in 0..R_LIMBS { out.push(k.zero); }
    let radix = k.pow2[LIMB_BITS];
    let co = A::embed(F::from(CARRY_OFFSET));
    let pack_carry_signed = |kk: usize| -> A {
        let mut s = k.zero;
        for b in 0..CARRY_BITS { s = s + k.pow2[b] * cur[layout.carry_bits_base + kk * CARRY_BITS + b]; }
        s - co
    };
    for kk in 0..PRODUCT_LIMBS {
        let input_k = if kk < INPUT_LIMBS { cur[layout.input_limbs_base + kk] } else { k.zero };
        let mut sum_qL = k.zero;
        for i in 0..Q_LIMBS {
            if kk >= i && kk - i < R_LIMBS {
                let j = kk - i;
                sum_qL = sum_qL + cur[layout.q_limbs_base + i] * A::embed(F::from(L_LIMBS_16[j] as u64));
            }
        }
        let r_k = if kk < R_LIMBS { cur[layout.r_limbs_base + kk] } else { k.zero };
        let carry_in = if kk == 0 { k.zero } else { pack_carry_signed(kk - 1) };
        let carry_out_term = radix * pack_carry_signed(kk);
        out.push(input_k - sum_qL - r_k + carry_in - carry_out_term);
    }
    for kk in 0..PRODUCT_LIMBS {
        for b in 0..CARRY_BITS { let c = cur[layout.carry_bits_base + kk * CARRY_BITS + b]; out.push(c * (k.one - c)); }
    }
    out
}


// ───────────────────────── scalar-mult sub-evaluators ─────────────────────────
use crate::ed25519_scalar_mult_air::{canonicalised, ScalarMultRowLayout};
use crate::ed25519_group::EdwardsPoint;

pub fn eval_scalar_mult_per_row_g<A: EdAlg>(cur: &[A], layout: &ScalarMultRowLayout, k: &EdConsts<A>) -> Vec<A> {
    let mut out = Vec::new();
    out.extend(eval_point_double_gadget_g(cur, &layout.dbl, k));
    out.extend(eval_cond_add_gadget_g(cur, &layout.cond_add, k));
    out
}

pub fn eval_scalar_mult_transition_g<A: EdAlg>(cur: &[A], nxt: &[A], layout: &ScalarMultRowLayout) -> Vec<A> {
    let mut out = Vec::new();
    for kk in 0..NUM_LIMBS {
        out.push(nxt[layout.base_x + kk] - cur[layout.base_x + kk]);
        out.push(nxt[layout.base_y + kk] - cur[layout.base_y + kk]);
        out.push(nxt[layout.base_z + kk] - cur[layout.base_z + kk]);
        out.push(nxt[layout.base_t + kk] - cur[layout.base_t + kk]);
    }
    for kk in 0..NUM_LIMBS {
        out.push(nxt[layout.acc_x + kk] - cur[layout.cond_add.out_x + kk]);
        out.push(nxt[layout.acc_y + kk] - cur[layout.cond_add.out_y + kk]);
        out.push(nxt[layout.acc_z + kk] - cur[layout.cond_add.out_z + kk]);
        out.push(nxt[layout.acc_t + kk] - cur[layout.cond_add.out_t + kk]);
    }
    out
}

/// Identity-point F-limbs (X=0,Y=1,Z=1,T=0 canonicalised), computed once.
pub fn identity_limbs() -> ([F; NUM_LIMBS], [F; NUM_LIMBS], [F; NUM_LIMBS], [F; NUM_LIMBS]) {
    let id = EdwardsPoint::identity();
    let c = |fe: &crate::ed25519_field::FieldElement| -> [F; NUM_LIMBS] {
        let cc = canonicalised(fe);
        core::array::from_fn(|k| F::from(cc.limbs[k] as u64))
    };
    (c(&id.X), c(&id.Y), c(&id.Z), c(&id.T))
}

pub fn eval_scalar_mult_initial_acc_g<A: EdAlg>(cur: &[A], layout: &ScalarMultRowLayout) -> Vec<A> {
    let mut out = Vec::new();
    let (ix, iy, iz, it) = identity_limbs();
    for kk in 0..NUM_LIMBS {
        out.push(cur[layout.acc_x + kk] - A::embed(ix[kk]));
        out.push(cur[layout.acc_y + kk] - A::embed(iy[kk]));
        out.push(cur[layout.acc_z + kk] - A::embed(iz[kk]));
        out.push(cur[layout.acc_t + kk] - A::embed(it[kk]));
    }
    out
}


// ═════════════════════════ full Ed25519 verify composer (ungated) ═════════════════════════
use crate::ed25519_verify_air::VerifyAirLayoutV16;
use crate::ed25519_group::ED25519_BASEPOINT;
use crate::ed25519_field::FieldElement;
use crate::sha512_air::{eval_sha512_g, sha512_groups, Sha512Consts};
use crate::ed25519_field_air::MUL_GADGET_CONSTRAINTS;
use crate::ed25519_group_air::{POINT_ADD_CONSTRAINTS, POINT_DBL_CONSTRAINTS, POINT_DECOMP_CONSTRAINTS};
use crate::ed25519_scalar_mult_air::{SCALAR_MULT_PER_ROW_CONSTRAINTS, SCALAR_MULT_TRANSITION_CONSTRAINTS};

fn ed_embed_fe<A: EdAlg>(fe: &FieldElement) -> [A; NUM_LIMBS] {
    core::array::from_fn(|k| A::embed(F::from(fe.limbs[k] as u64)))
}

/// Flattened, field-generic, UNGATED Ed25519 verify constraints.
/// `k_lo_off`/`k_hi_off` are the appended SHA-512 round-constant public columns.
pub fn eval_verify_g<A: EdAlg + crate::sha512_air::ShaAlg>(
    cur: &[A], nxt: &[A], layout: &VerifyAirLayoutV16,
    k: &EdConsts<A>, sc: &Sha512Consts<A>, k_lo_off: usize, k_hi_off: usize,
) -> Vec<A> {
    let mut out: Vec<A> = Vec::new();
    let nl = NUM_LIMBS;
    let ks = layout.k_scalar;

    // (1-6) SHA-512
    out.extend(eval_sha512_g(cur, nxt, k_lo_off, k_hi_off, sc));
    // (7) scalar-reduce
    out.extend(eval_scalar_reduce_gadget_g(cur, &layout.reduce, k));
    // (8) format conversion (560)
    for kk in 0..8 { for i in 0..64 { let b = cur[layout.digest_bit_base + 64*kk + i]; out.push(b * (k.one - b)); } }
    for kk in 0..8 {
        let mut sl = k.zero; let mut sh = k.zero;
        for i in 0..32 { sl = sl + k.pow2[i] * cur[layout.digest_bit_base + 64*kk + i];
                         sh = sh + k.pow2[i] * cur[layout.digest_bit_base + 64*kk + 32 + i]; }
        out.push(cur[crate::sha512_air::OFF_H0_LO + 2*kk] - sl);
        out.push(cur[crate::sha512_air::OFF_H0_LO + 2*kk + 1] - sh);
    }
    for kk in 0..8 { for m in 0..4 {
        let lbb = 56 - 16*m; let hbb = lbb - 8;
        let mut sum = k.zero;
        for j in 0..8 { sum = sum + k.pow2[j] * cur[layout.digest_bit_base + 64*kk + lbb + j]; }
        for j in 0..8 { sum = sum + k.pow2[8 + j] * cur[layout.digest_bit_base + 64*kk + hbb + j]; }
        out.push(nxt[layout.reduce.input_limbs_base + 4*kk + m] - sum);
    }}
    // (9) decompress R, (10) decompress A
    out.extend(eval_point_decompress_gadget_g(cur, &layout.decomp, k));
    out.extend(eval_point_decompress_gadget_g(cur, &layout.decomp, k));
    // (11-13) sB ladder
    out.extend(eval_scalar_mult_per_row_g(cur, &layout.mult, k));
    out.extend(eval_scalar_mult_transition_g(cur, nxt, &layout.mult));
    out.extend(eval_scalar_mult_initial_acc_g(cur, &layout.mult));
    // (14-16) kA ladder
    out.extend(eval_scalar_mult_per_row_g(cur, &layout.mult, k));
    out.extend(eval_scalar_mult_transition_g(cur, nxt, &layout.mult));
    out.extend(eval_scalar_mult_initial_acc_g(cur, &layout.mult));
    // (17) sB base boundary (basepoint pins)
    let bp = *ED25519_BASEPOINT;
    let (bx, by, bz, bt) = (ed_embed_fe::<A>(&canonicalised(&bp.X)), ed_embed_fe::<A>(&canonicalised(&bp.Y)),
                            ed_embed_fe::<A>(&canonicalised(&bp.Z)), ed_embed_fe::<A>(&canonicalised(&bp.T)));
    for i in 0..nl { out.push(cur[layout.mult.base_x + i] - bx[i]); }
    for i in 0..nl { out.push(cur[layout.mult.base_y + i] - by[i]); }
    for i in 0..nl { out.push(cur[layout.mult.base_z + i] - bz[i]); }
    for i in 0..nl { out.push(cur[layout.mult.base_t + i] - bt[i]); }
    // (18) kA base boundary (public key A pins)
    let ax = ed_embed_fe::<A>(&layout.a_point_limbs[0]); let ay = ed_embed_fe::<A>(&layout.a_point_limbs[1]);
    let az = ed_embed_fe::<A>(&layout.a_point_limbs[2]); let at = ed_embed_fe::<A>(&layout.a_point_limbs[3]);
    for i in 0..nl { out.push(cur[layout.mult.base_x + i] - ax[i]); }
    for i in 0..nl { out.push(cur[layout.mult.base_y + i] - ay[i]); }
    for i in 0..nl { out.push(cur[layout.mult.base_z + i] - az[i]); }
    for i in 0..nl { out.push(cur[layout.mult.base_t + i] - at[i]); }
    // (19) R y/sign pin, (20) A y/sign pin
    let ry = ed_embed_fe::<A>(&layout.r_y);
    for i in 0..nl { out.push(cur[layout.decomp.y_limbs + i] - ry[i]); }
    out.push(cur[layout.decomp.sign_bit] - if layout.r_sign { k.one } else { k.zero });
    let ayl = ed_embed_fe::<A>(&layout.a_y);
    for i in 0..nl { out.push(cur[layout.decomp.y_limbs + i] - ayl[i]); }
    out.push(cur[layout.decomp.sign_bit] - if layout.a_sign { k.one } else { k.zero });
    // (21-23) sB scalar-block
    for i in 0..ks { let want = if layout.s_bits[i] { k.one } else { k.zero }; out.push(cur[layout.scalar_block_sB_base + i] - want); }
    out.push(cur[layout.mult.cond_add.bit_cell] - cur[layout.scalar_block_sB_base]);
    for i in 0..(ks-1) { out.push(nxt[layout.scalar_block_sB_base + i] - cur[layout.scalar_block_sB_base + i + 1]); }
    // (24-26) kA scalar-block
    for i in 0..ks { let want = if layout.k_bits[i] { k.one } else { k.zero }; out.push(cur[layout.scalar_block_kA_base + i] - want); }
    out.push(cur[layout.mult.cond_add.bit_cell] - cur[layout.scalar_block_kA_base]);
    for i in 0..(ks-1) { out.push(nxt[layout.scalar_block_kA_base + i] - cur[layout.scalar_block_kA_base + i + 1]); }
    // (27-29) r-thread
    for i in 0..ks { out.push(cur[layout.r_thread_base + i] - cur[layout.reduce.r_bits_base + (ks-1-i)]); }
    for i in 0..ks { out.push(nxt[layout.r_thread_base + i] - cur[layout.r_thread_base + i]); }
    for i in 0..ks { out.push(cur[layout.scalar_block_kA_base + i] - cur[layout.r_thread_base + i]); }
    // (30) v8 verdict
    for i in 0..nl { out.push(cur[layout.zero_const_base + i]); }
    out.extend(eval_sub_gadget_g(cur, &layout.sub_X, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_T, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_YZ, k));
    for i in 0..nl { out.push(cur[layout.sub_X.c_limbs_base + i]); }
    for i in 0..nl { out.push(cur[layout.sub_T.c_limbs_base + i]); }
    for i in 0..nl { out.push(cur[layout.sub_YZ.c_limbs_base + i]); }
    // (31) v9 dbl, (32) dbl-input chaining, (33) result binding
    out.extend(eval_point_double_gadget_g(cur, &layout.dbl, k));
    for i in 0..nl { out.push(nxt[layout.dbl_input_X_base + i] - cur[layout.dbl.mul_X3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.dbl_input_Y_base + i] - cur[layout.dbl.mul_Y3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.dbl_input_Z_base + i] - cur[layout.dbl.mul_Z3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.result_X_base + i] - cur[layout.dbl.mul_X3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.result_Y_base + i] - cur[layout.dbl.mul_Y3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.result_Z_base + i] - cur[layout.dbl.mul_Z3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.result_T_base + i] - cur[layout.dbl.mul_T3.c_limbs_base + i]); }
    // (34-35) sB thread
    for i in 0..nl { out.push(cur[layout.thread_sB_X_base + i] - cur[layout.mult.cond_add.out_x + i]); }
    for i in 0..nl { out.push(cur[layout.thread_sB_Y_base + i] - cur[layout.mult.cond_add.out_y + i]); }
    for i in 0..nl { out.push(cur[layout.thread_sB_Z_base + i] - cur[layout.mult.cond_add.out_z + i]); }
    for i in 0..nl { out.push(cur[layout.thread_sB_T_base + i] - cur[layout.mult.cond_add.out_t + i]); }
    for b in [layout.thread_sB_X_base, layout.thread_sB_Y_base, layout.thread_sB_Z_base, layout.thread_sB_T_base] {
        for i in 0..nl { out.push(nxt[b + i] - cur[b + i]); } }
    // (36-37) kA thread
    for i in 0..nl { out.push(cur[layout.thread_kA_X_base + i] - cur[layout.mult.cond_add.out_x + i]); }
    for i in 0..nl { out.push(cur[layout.thread_kA_Y_base + i] - cur[layout.mult.cond_add.out_y + i]); }
    for i in 0..nl { out.push(cur[layout.thread_kA_Z_base + i] - cur[layout.mult.cond_add.out_z + i]); }
    for i in 0..nl { out.push(cur[layout.thread_kA_T_base + i] - cur[layout.mult.cond_add.out_t + i]); }
    for b in [layout.thread_kA_X_base, layout.thread_kA_Y_base, layout.thread_kA_Z_base, layout.thread_kA_T_base] {
        for i in 0..nl { out.push(nxt[b + i] - cur[b + i]); } }
    // (38-41) R thread
    for i in 0..nl { out.push(cur[layout.thread_R_X_base + i] - cur[layout.decomp.x_limbs + i]); }
    for i in 0..nl { out.push(cur[layout.thread_R_Y_base + i] - cur[layout.decomp.y_limbs + i]); }
    for i in 0..nl { out.push(cur[layout.thread_R_Z_base + i] - cur[layout.one_const_R_base + i]); }
    for i in 0..nl { out.push(cur[layout.thread_R_T_base + i] - cur[layout.mul_R_T.c_limbs_base + i]); }
    let one_fe = ed_embed_fe::<A>(&FieldElement::one());
    for i in 0..nl { out.push(cur[layout.one_const_R_base + i] - one_fe[i]); }
    out.extend(eval_mul_gadget_g(cur, &layout.mul_R_T, k));
    for b in [layout.thread_R_X_base, layout.thread_R_Y_base, layout.thread_R_Z_base, layout.thread_R_T_base] {
        for i in 0..nl { out.push(nxt[b + i] - cur[b + i]); } }
    // (42-44) residual: zero_const_R1 pin + sub_negR + point_add_R1
    for i in 0..nl { out.push(cur[layout.zero_const_R1_base + i]); }
    out.extend(eval_sub_gadget_g(cur, &layout.sub_negR_X, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_negR_T, k));
    out.extend(eval_point_add_gadget_g(cur, &layout.point_add_R1, k));
    // (45-46) sub_negkA + point_add_R2
    out.extend(eval_sub_gadget_g(cur, &layout.sub_negkA_X, k));
    out.extend(eval_sub_gadget_g(cur, &layout.sub_negkA_T, k));
    out.extend(eval_point_add_gadget_g(cur, &layout.point_add_R2, k));
    // (47) residual -> dbl_1 input binding
    for i in 0..nl { out.push(nxt[layout.dbl_input_X_base + i] - cur[layout.point_add_R2.mul_X3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.dbl_input_Y_base + i] - cur[layout.point_add_R2.mul_Y3.c_limbs_base + i]); }
    for i in 0..nl { out.push(nxt[layout.dbl_input_Z_base + i] - cur[layout.point_add_R2.mul_Z3.c_limbs_base + i]); }

    out
}


/// Group sizes + row-sets for the sound Ed25519 verify AIR, matching
/// `eval_verify_g`'s block order exactly.  `height` is the trace height.
pub fn verify_groups(layout: &VerifyAirLayoutV16, height: usize) -> Vec<(usize, Vec<usize>)> {
    use crate::ed25519_field_air::{SUB_GADGET_CONSTRAINTS, MUL_GADGET_CONSTRAINTS};
    use crate::ed25519_group_air::{POINT_ADD_CONSTRAINTS, POINT_DBL_CONSTRAINTS, POINT_DECOMP_CONSTRAINTS};
    use crate::ed25519_scalar_air::SCALAR_REDUCE_CONSTRAINTS;
    use crate::ed25519_scalar_mult_air::{SCALAR_MULT_PER_ROW_CONSTRAINTS, SCALAR_MULT_TRANSITION_CONSTRAINTS};
    use crate::ed25519_verify_air::VERIFY_V1_FORMAT_CONS;
    let nl = NUM_LIMBS;
    let ks = layout.k_scalar;
    let k_hash = layout.k_hash;
    let hn = height.saturating_sub(1);        // no-wrap
    let single = |r: usize| vec![r];
    let range = |a: usize, b: usize| (a..b).collect::<Vec<_>>();   // [a, b)
    let rangei = |a: usize, b: usize| (a..=b).collect::<Vec<_>>(); // [a, b]
    let all_nw: Vec<usize> = (0..hn).collect();
    let sB0 = layout.sB_first_row; let sBl = layout.sB_last_row;
    let kA0 = layout.kA_first_row; let kAl = layout.kA_last_row;

    let mut g: Vec<(usize, Vec<usize>)> = Vec::new();
    // (1-6) SHA-512: sha512_groups filtered to {r : r+1 < k_hash}
    for (cnt, rows) in sha512_groups(k_hash, layout.n_blocks) {
        let rr: Vec<usize> = rows.into_iter().filter(|&r| r + 1 < k_hash).collect();
        g.push((cnt, rr));
    }
    // (7) scalar-reduce
    g.push((SCALAR_REDUCE_CONSTRAINTS, single(layout.reduce_row)));
    // (8) format
    g.push((VERIFY_V1_FORMAT_CONS, single(k_hash - 1)));
    // (9) decompress R, (10) decompress A
    g.push((POINT_DECOMP_CONSTRAINTS, single(layout.decompress_R_row)));
    g.push((POINT_DECOMP_CONSTRAINTS, single(layout.decompress_A_row)));
    // (11-13) sB ladder
    g.push((SCALAR_MULT_PER_ROW_CONSTRAINTS, rangei(sB0, sBl)));
    g.push((SCALAR_MULT_TRANSITION_CONSTRAINTS, range(sB0, sBl)));
    g.push((4 * nl, single(sB0)));
    // (14-16) kA ladder
    g.push((SCALAR_MULT_PER_ROW_CONSTRAINTS, rangei(kA0, kAl)));
    g.push((SCALAR_MULT_TRANSITION_CONSTRAINTS, range(kA0, kAl)));
    g.push((4 * nl, single(kA0)));
    // (17) sB base boundary, (18) kA base boundary
    g.push((4 * nl, single(sB0)));
    g.push((4 * nl, single(kA0)));
    // (19) R y/sign pin, (20) A y/sign pin
    g.push((nl + 1, single(layout.decompress_R_row)));
    g.push((nl + 1, single(layout.decompress_A_row)));
    // (21-23) sB scalar-block
    g.push((ks, single(sB0)));
    g.push((1, rangei(sB0, sBl)));
    g.push((ks - 1, range(sB0, sBl)));
    // (24-26) kA scalar-block
    g.push((ks, single(kA0)));
    g.push((1, rangei(kA0, kAl)));
    g.push((ks - 1, range(kA0, kAl)));
    // (27-29) r-thread
    g.push((ks, single(layout.reduce_row)));
    g.push((ks, all_nw.clone()));
    g.push((ks, single(kA0)));
    // (30) verdict
    g.push((nl + 3 * SUB_GADGET_CONSTRAINTS + 3 * nl, single(layout.result_row)));
    // (31) dbl, (32) dbl-input chaining, (33) result binding
    g.push((POINT_DBL_CONSTRAINTS, vec![layout.dbl_1_row, layout.dbl_2_row, layout.dbl_3_row]));
    g.push((3 * nl, vec![layout.dbl_1_row, layout.dbl_2_row]));
    g.push((4 * nl, single(layout.dbl_3_row)));
    // (34-35) sB thread
    g.push((4 * nl, single(sBl)));
    g.push((4 * nl, all_nw.clone()));
    // (36-37) kA thread
    g.push((4 * nl, single(kAl)));
    g.push((4 * nl, all_nw.clone()));
    // (38-41) R thread
    g.push((4 * nl, single(layout.decompress_R_row)));
    g.push((nl, single(layout.decompress_R_row)));
    g.push((MUL_GADGET_CONSTRAINTS, single(layout.decompress_R_row)));
    g.push((4 * nl, all_nw.clone()));
    // (42-44) residual R1
    g.push((nl, single(layout.residual_row)));
    g.push((2 * SUB_GADGET_CONSTRAINTS, single(layout.residual_row)));
    g.push((POINT_ADD_CONSTRAINTS, single(layout.residual_row)));
    // (45-46) residual R2
    g.push((2 * SUB_GADGET_CONSTRAINTS, single(layout.residual_row)));
    g.push((POINT_ADD_CONSTRAINTS, single(layout.residual_row)));
    // (47) residual -> dbl_1
    g.push((3 * nl, single(layout.residual_row)));
    g
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ed25519_field_air::{eval_add_gadget, eval_sub_gadget, eval_mul_gadget, eval_select_gadget, eval_freeze_gadget};
    use rand::{Rng, SeedableRng};
    fn rnd(n: usize) -> Vec<F> {
        let mut r = rand::rngs::StdRng::seed_from_u64(9);
        (0..n).map(|_| F::from(r.gen::<u64>())).collect()
    }
    #[test]
    fn gadgets_match_base_field() {
        let cf = EdConsts::<F>::new();
        let cur = rnd(4000);
        let add = AddGadgetLayout { a_limbs_base: 0, b_limbs_base: 10, c_limbs_base: 20, c_bits_base: 30, carries_base: 300 };
        assert_eq!(eval_add_gadget(&cur, &add), eval_add_gadget_g(&cur, &add, &cf), "add");
        let sub = SubGadgetLayout { a_limbs_base: 0, b_limbs_base: 10, c_limbs_base: 20, c_bits_base: 30, c_pos_base: 300, c_neg_base: 320 };
        assert_eq!(eval_sub_gadget(&cur, &sub), eval_sub_gadget_g(&cur, &sub, &cf), "sub");
        let mul = MulGadgetLayout { a_limbs_base: 0, b_limbs_base: 10, c_limbs_base: 20, c_bits_base: 30, carry_bits_base: 300 };
        assert_eq!(eval_mul_gadget(&cur, &mul), eval_mul_gadget_g(&cur, &mul, &cf), "mul");
        let sel = SelectGadgetLayout { bit_cell: 0, a_limbs_base: 1, b_limbs_base: 11, c_limbs_base: 21 };
        assert_eq!(eval_select_gadget(&cur, &sel), eval_select_gadget_g(&cur, &sel, &cf), "select");
        let fr = FreezeGadgetLayout { c_limbs_base: 0, c_bits_base: 10, g_limbs_base: 300, g_bits_base: 310, s_cell: 600, input_limbs_base: 601, sub_borrows_base: 620, add_carries_base: 640 };
        assert_eq!(eval_freeze_gadget(&cur, &fr), eval_freeze_gadget_g(&cur, &fr, &cf), "freeze");
    }
}
