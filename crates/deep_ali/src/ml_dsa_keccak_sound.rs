//! Field-generic (sound-prover) Keccak-f[1600] AIR — the core of the
//! ML-DSA TRANSCRIPT sub-AIR (SHAKE-256 of `µ ‖ w1Encode`).
//!
//! The base `keccak_f1600_air::eval_per_row` is row-structured in exactly
//! one place: the ι step XORs the per-round constant `RC[row]` into lane
//! (0,0).  θ/ρ/π/χ are all structural (fixed columns, compile-time
//! rotation/permutation constants), so they port to field-generic form
//! unchanged.  The round constant is lifted to 64 PUBLIC bit-columns
//! `rc_bit[0..64]` (the verifier knows `RC`), so the ι constraint becomes
//! `pi = pc ⊕ rc_bit` — degree 2 (`pc·rc_bit`, secret×public) — and is
//! evaluable at the OOD point `z`, same technique as the NTT twiddles and
//! Ed25519's SHA-512 round constants.
//!
//! Wrapped in `BoundAir` (masking + blinder = ZK) this proves the
//! committed state evolves by the 24-round Keccak-f permutation with
//! trace-binding soundness.
#![allow(non_snake_case)]

use ark_ff::Field;
use ark_goldilocks::Goldilocks as F;

use crate::sound::Ext;
pub use crate::ml_dsa_coeff_sound::MlDsaAlg;

use crate::keccak_f1600::{idx, NUM_LANES, RC, RHO_OFFSETS, ROUNDS};
use crate::keccak_f1600_air::{
    c_col, chi_aux_col, cols, d_col, post_chi_col, post_iota_col, post_rho_pi_col, post_theta_col,
    state_in_col, theta_aux_col, LANE_BITS, ROUND_WIDTH, STATE_BITS,
};

// Secret = ROUND_WIDTH; Public = 64 round-constant bit columns.
pub const SECRET_COLS: usize = ROUND_WIDTH;
pub const OFF_RC: usize = ROUND_WIDTH;
pub const WIDTH: usize = ROUND_WIDTH + LANE_BITS; // + 64
#[inline]
fn rc_bit(b: usize) -> usize {
    OFF_RC + b
}

/// Constraint count of steps 1–8 (everything except inter-round chaining).
pub const STEPS_1_8: usize = ROUND_WIDTH            // 1 bit-booleans
    + 5 * 4 * LANE_BITS                             // 2 θ tree
    + 5 * LANE_BITS                                 // 3 θ rotation
    + 5 * 5 * LANE_BITS                             // 4 θ apply
    + 5 * 5 * LANE_BITS                             // 5 ρπ
    + 5 * 5 * LANE_BITS                             // 6 χ aux
    + 5 * 5 * LANE_BITS                             // 7 χ apply
    + 5 * 5 * LANE_BITS; // 8 ι (all 25 lanes, (0,0) XOR rc, rest passthrough)
pub const NUM_CONSTRAINTS: usize = STEPS_1_8 + STATE_BITS; // + inter-round chaining

pub struct KeccakConsts<A> {
    one: A,
    two: A,
}
impl<A: MlDsaAlg> KeccakConsts<A> {
    pub fn new() -> Self {
        KeccakConsts { one: A::embed(F::ONE), two: A::embed(F::from(2u64)) }
    }
}
impl<A: MlDsaAlg> Default for KeccakConsts<A> {
    fn default() -> Self {
        Self::new()
    }
}

#[inline]
fn xor<A: MlDsaAlg + Copy>(a: A, b: A, c: A, k: &KeccakConsts<A>) -> A {
    // a ⊕ b = c   ⇔   a + b − 2ab − c = 0
    a + b - k.two * a * b - c
}

/// Steps 1–8 (boolean + θ/ρ/π/χ/ι) of the Keccak-f round, pushed onto
/// `out`.  `rc_off` is the base column of the 64 public round-constant
/// bits (so the transcript sub-AIR can place its own public columns after
/// them).  Shared by the permutation sub-AIR and the TRANSCRIPT absorb.
pub fn push_steps_1_8_g<A: MlDsaAlg>(cur: &[A], rc_off: usize, k: &KeccakConsts<A>, out: &mut Vec<A>) {
    let rc_bit = |b: usize| rc_off + b;
    // 1. Bit-boolean range checks on every bit cell.
    for c in 0..ROUND_WIDTH {
        let v = cur[c];
        out.push(v * (v - k.one));
    }
    // 2. θ tree-reduce.
    for x in 0..5 {
        for b in 0..LANE_BITS {
            let a0 = cur[state_in_col(x, 0, b)];
            let a1 = cur[state_in_col(x, 1, b)];
            let a2 = cur[state_in_col(x, 2, b)];
            let a3 = cur[state_in_col(x, 3, b)];
            let a4 = cur[state_in_col(x, 4, b)];
            let t0 = cur[theta_aux_col(x, 0, b)];
            let t1 = cur[theta_aux_col(x, 1, b)];
            let t2 = cur[theta_aux_col(x, 2, b)];
            let cv = cur[c_col(x, b)];
            out.push(xor(a0, a1, t0, k));
            out.push(xor(t0, a2, t1, k));
            out.push(xor(t1, a3, t2, k));
            out.push(xor(t2, a4, cv, k));
        }
    }
    // 3. θ rotation.
    for x in 0..5 {
        let xm = (x + 4) % 5;
        let xp = (x + 1) % 5;
        for b in 0..LANE_BITS {
            let bm = (b + LANE_BITS - 1) % LANE_BITS;
            let cm = cur[c_col(xm, b)];
            let cp = cur[c_col(xp, bm)];
            let dv = cur[d_col(x, b)];
            out.push(xor(cm, cp, dv, k));
        }
    }
    // 4. θ apply.
    for x in 0..5 {
        for y in 0..5 {
            for b in 0..LANE_BITS {
                let a = cur[state_in_col(x, y, b)];
                let dv = cur[d_col(x, b)];
                let p = cur[post_theta_col(x, y, b)];
                out.push(xor(a, dv, p, k));
            }
        }
    }
    // 5. ρ + π cell-equality.
    for x in 0..5 {
        for y in 0..5 {
            let new_x = y;
            let new_y = (2 * x + 3 * y) % 5;
            let off = RHO_OFFSETS[x][y] as usize;
            for b in 0..LANE_BITS {
                let bp = (b + off) % LANE_BITS;
                let src = cur[post_theta_col(x, y, b)];
                let dst = cur[post_rho_pi_col(new_x, new_y, bp)];
                out.push(dst - src);
            }
        }
    }
    // 6. χ aux.
    for x in 0..5 {
        for y in 0..5 {
            let xp1 = (x + 1) % 5;
            let xp2 = (x + 2) % 5;
            for b in 0..LANE_BITS {
                let bb = cur[post_rho_pi_col(xp1, y, b)];
                let cc = cur[post_rho_pi_col(xp2, y, b)];
                let t = cur[chi_aux_col(x, y, b)];
                out.push((k.one - bb) * cc - t);
            }
        }
    }
    // 7. χ apply.
    for x in 0..5 {
        for y in 0..5 {
            for b in 0..LANE_BITS {
                let a = cur[post_rho_pi_col(x, y, b)];
                let t = cur[chi_aux_col(x, y, b)];
                let p = cur[post_chi_col(x, y, b)];
                out.push(xor(a, t, p, k));
            }
        }
    }
    // 8. ι: lane (0,0) XORs the public round-constant bit; others pass.
    for b in 0..LANE_BITS {
        let pc = cur[post_chi_col(0, 0, b)];
        let pi = cur[post_iota_col(0, 0, b)];
        let rcb = cur[rc_bit(b)];
        out.push(xor(pc, rcb, pi, k));
    }
    for x in 0..5 {
        for y in 0..5 {
            if x == 0 && y == 0 {
                continue;
            }
            for b in 0..LANE_BITS {
                let pc = cur[post_chi_col(x, y, b)];
                let pi = cur[post_iota_col(x, y, b)];
                out.push(pi - pc);
            }
        }
    }
}

/// UNGATED field-generic Keccak-f[1600] round constraints (steps 1–8 then
/// inter-round chaining); `keccak_sound_groups` gates them.
pub fn eval_keccak_sound_g<A: MlDsaAlg>(cur: &[A], nxt: &[A], k: &KeccakConsts<A>) -> Vec<A> {
    let mut out = Vec::with_capacity(NUM_CONSTRAINTS);
    push_steps_1_8_g(cur, OFF_RC, k, &mut out);
    debug_assert_eq!(out.len(), STEPS_1_8);

    // 9. Inter-round chaining (ALWAYS emitted; gated to rows 0..ROUNDS-1).
    for c_off in 0..STATE_BITS {
        let pi = cur[cols::POST_IOTA_BASE + c_off];
        let nx = nxt[cols::STATE_IN_BASE + c_off];
        out.push(nx - pi);
    }

    debug_assert_eq!(out.len(), NUM_CONSTRAINTS);
    out
}

pub fn keccak_sound_groups(rounds_base: usize) -> Vec<(usize, Vec<usize>)> {
    let active: Vec<usize> = (rounds_base..rounds_base + ROUNDS).collect();
    let chain: Vec<usize> = (rounds_base..rounds_base + ROUNDS - 1).collect();
    vec![(STEPS_1_8, active), (STATE_BITS, chain)]
}

/// The 64 public round-constant bit columns on a `height`-row domain,
/// for one Keccak-f block starting at `rounds_base`.
pub fn public_columns(height: usize, rounds_base: usize) -> Vec<Vec<F>> {
    let mut cols: Vec<Vec<F>> = (0..LANE_BITS).map(|_| vec![F::ZERO; height]).collect();
    for r in 0..ROUNDS {
        let gr = rounds_base + r;
        if gr >= height {
            break;
        }
        for b in 0..LANE_BITS {
            if (RC[r] >> b) & 1 == 1 {
                cols[b][gr] = F::ONE;
            }
        }
    }
    cols
}

/// Build a full sound trace (base Keccak witness + appended rc columns)
/// for one Keccak-f block over `initial_state`.
pub fn build_trace(initial_state: &[u64; NUM_LANES], height: usize) -> Vec<Vec<F>> {
    assert!(height >= ROUNDS && height.is_power_of_two());
    let mut base: Vec<Vec<F>> = (0..ROUND_WIDTH).map(|_| vec![F::ZERO; height]).collect();
    crate::keccak_f1600_air::fill_trace(&mut base, height, initial_state);
    let mut trace = base;
    trace.extend(public_columns(height, 0));
    debug_assert_eq!(trace.len(), WIDTH);
    trace
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
    use std::time::Instant;

    fn sample_state() -> [u64; NUM_LANES] {
        let mut s = [0u64; NUM_LANES];
        s[0] = 0x0000_0000_0000_0001;
        s[7] = 0xDEAD_BEEF_CAFE_F00D;
        s[13] = 0x0123_4567_89AB_CDEF;
        s
    }

    #[test]
    fn keccak_sound_complete() {
        let height = 32usize;
        let trace = build_trace(&sample_state(), height);
        let k = KeccakConsts::<F>::new();
        let groups = keccak_sound_groups(0);
        let total: usize = groups.iter().map(|g| g.0).sum();
        for row in 0..ROUNDS {
            let cur: Vec<F> = trace.iter().map(|c| c[row]).collect();
            let nxt: Vec<F> = trace.iter().map(|c| c[(row + 1) % height]).collect();
            let cv = eval_keccak_sound_g(&cur, &nxt, &k);
            assert_eq!(cv.len(), total);
            // Walk groups; check each fires-zero on its rows.
            let mut j = 0usize;
            for (cnt, rows) in &groups {
                let fires = rows.contains(&row);
                for _ in 0..*cnt {
                    if fires {
                        assert!(cv[j] == F::ZERO, "keccak constraint {j} nonzero at round {row}");
                    }
                    j += 1;
                }
            }
        }
    }

    #[test]
    #[ignore]
    fn keccak_sound_measure() {
        let height = 32usize;
        let trace = build_trace(&sample_state(), height);
        let groups = keccak_sound_groups(0);
        let total: usize = groups.iter().map(|g| g.0).sum();
        let cf = KeccakConsts::<F>::new();
        let ce = KeccakConsts::<Ext>::new();
        let eval_f = |c: &[F], n: &[F]| eval_keccak_sound_g(c, n, &cf);
        let eval_e = |c: &[Ext], n: &[Ext]| eval_keccak_sound_g(c, n, &ce);
        let nxt_cols: Vec<usize> = (0..STATE_BITS).collect();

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
        let pubcols = public_columns(height, 0);
        eprintln!(
            "ML-DSA Keccak sound: width={WIDTH} secret={SECRET_COLS} public={} height={height} blowup={blowup} r={queries} deg_bound={deg_bound} cons={total}",
            pubcols.len()
        );
        let ph = [8u8; 32];
        let seed = [1u8; 32];
        let ds = b"ml-dsa-keccak-sound";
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
        assert!(ok, "honest Keccak sound proof must verify");

        let mut bad = trace.clone();
        bad[state_in_col(2, 3, 10)][5] = bad[state_in_col(2, 3, 10)][5] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &pubcols, &eval_e).is_ok();
        eprintln!("TAMPERED (state bit @round5): verify={bad_ok}");
        assert!(!bad_ok, "tampered Keccak trace must reject");
    }
}
