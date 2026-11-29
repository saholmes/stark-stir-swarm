//! Field-generic (sound-prover) ML-DSA TRANSCRIPT sub-AIR: the
//! multi-block SHAKE-256 absorb of `µ ‖ w1Encode(w1')`, whose squeezed
//! prefix is `c̃'`.
//!
//! Built on the sound Keccak-f core (`ml_dsa_keccak_sound::push_steps_1_8_g`):
//! `N` Keccak-f permutations are stacked (24 rows each) and chained with
//! an ABSORB constraint at each block boundary — `state_in_{b+1} =
//! post_iota_b ⊕ block_{b+1}`.  The absorbed message bits are SECRET
//! witness columns (`msg_bit`, one per state bit, non-zero only at the
//! boundary rows), later tied to the COEFF w1Encode output (and to the
//! public `µ`) by the F2b cross-region binding; the per-round constant is
//! the public `rc` columns as in the permutation sub-AIR.
//!
//!   layout:  secret [ state(ROUND_WIDTH) | msg(STATE_BITS) ] | public [ rc(64) ]
//!   per row: Keccak steps 1–8 ; msg booleanity ; absorb chaining
//!            nxt.state_in = post_iota ⊕ msg   (degree 2)
//!
//! The initial state (`state_in` at row 0 = block 0) is bound externally
//! (PI-hash / F2b), matching the base `ml_dsa_shake_absorb_multi_air`.
#![allow(non_snake_case)]

use ark_ff::Field;
use ark_goldilocks::Goldilocks as F;

use crate::sound::Ext;
pub use crate::ml_dsa_coeff_sound::MlDsaAlg;

use crate::keccak_f1600::{NUM_LANES, ROUNDS};
use crate::keccak_f1600_air::{cols, post_iota_col, state_in_col, LANE_BITS, ROUND_WIDTH, STATE_BITS};
use crate::ml_dsa_keccak_sound::{push_steps_1_8_g, KeccakConsts, STEPS_1_8};
use crate::ml_dsa_shake_absorb_multi_air::MultiAbsorbLayout;
use crate::ml_dsa_shake_absorb_air::SHAKE_256_RATE_BYTES;

/// c̃ is 256 bits = the squeezed SHAKE-256 prefix (lanes 0..4).
pub const CTILDE_BITS: usize = 256;
pub const OFF_MSG: usize = ROUND_WIDTH;
pub const SECRET_COLS: usize = ROUND_WIDTH + STATE_BITS;
pub const OFF_RC: usize = SECRET_COLS;
pub const OFF_CTILDE: usize = SECRET_COLS + LANE_BITS; // after the 64 rc cols
pub const WIDTH: usize = SECRET_COLS + LANE_BITS + CTILDE_BITS; // + 64 rc + 256 c̃
// steps 1–8 | msg booleanity | absorb chaining | c̃' == c̃ output pin
pub const NUM_CONSTRAINTS: usize = STEPS_1_8 + STATE_BITS + STATE_BITS + CTILDE_BITS;

/// UNGATED field-generic transcript constraints.
pub fn eval_transcript_sound_g<A: MlDsaAlg>(cur: &[A], nxt: &[A], k: &KeccakConsts<A>) -> Vec<A> {
    let mut out = Vec::with_capacity(NUM_CONSTRAINTS);
    // Keccak steps 1–8 (rc columns live at OFF_RC).
    push_steps_1_8_g(cur, OFF_RC, k, &mut out);
    debug_assert_eq!(out.len(), STEPS_1_8);
    let one = A::embed(F::ONE);
    // msg booleanity.
    for c in 0..STATE_BITS {
        let m = cur[OFF_MSG + c];
        out.push(m * (m - one));
    }
    // Absorb chaining: nxt.state_in = post_iota ⊕ msg  (msg = 0 in-block).
    let two = A::embed(F::from(2u64));
    for c in 0..STATE_BITS {
        let pi = cur[cols::POST_IOTA_BASE + c];
        let m = cur[OFF_MSG + c];
        let nx = nxt[cols::STATE_IN_BASE + c];
        // pi ⊕ m = nx  ⇔  pi + m − 2·pi·m − nx = 0
        out.push(pi + m - two * pi * m - nx);
    }
    // c̃' == c̃ output pin: the squeezed 256-bit prefix (post_iota of the
    // final round, lanes 0..4) equals the public challenge c̃.  Gated to
    // the last active round by the group.
    for b in 0..CTILDE_BITS {
        let pi = cur[cols::POST_IOTA_BASE + b];
        let ct = cur[OFF_CTILDE + b];
        out.push(pi - ct);
    }
    debug_assert_eq!(out.len(), NUM_CONSTRAINTS);
    out
}

/// Groups: steps 1–8 + msg booleanity on all active rounds `[0,24N)`;
/// absorb chaining on `[0,24N−1)` (last active round has no successor).
pub fn transcript_sound_groups(n_blocks: usize) -> Vec<(usize, Vec<usize>)> {
    let active_rows = n_blocks * ROUNDS;
    let all: Vec<usize> = (0..active_rows).collect();
    let chain: Vec<usize> = (0..active_rows.saturating_sub(1)).collect();
    let last = vec![active_rows - 1]; // final round carries the squeeze state
    vec![
        (STEPS_1_8, all.clone()),
        (STATE_BITS, all),
        (STATE_BITS, chain),
        (CTILDE_BITS, last),
    ]
}

/// Public columns: 64 round-constant bit columns (repeating `RC[round%24]`
/// across the `n_blocks` permutations) followed by the 256 bits of the
/// public challenge `c̃`, placed at the final active round (where the pin
/// checks them against the squeezed `c̃'`).
pub fn public_columns(height: usize, n_blocks: usize, ctilde: &[F]) -> Vec<Vec<F>> {
    use crate::keccak_f1600::RC;
    assert_eq!(ctilde.len(), CTILDE_BITS);
    let mut cols: Vec<Vec<F>> = (0..LANE_BITS).map(|_| vec![F::ZERO; height]).collect();
    for blk in 0..n_blocks {
        for r in 0..ROUNDS {
            let gr = blk * ROUNDS + r;
            if gr >= height {
                break;
            }
            for b in 0..LANE_BITS {
                if (RC[r] >> b) & 1 == 1 {
                    cols[b][gr] = F::ONE;
                }
            }
        }
    }
    let last = n_blocks * ROUNDS - 1;
    let mut ct: Vec<Vec<F>> = (0..CTILDE_BITS).map(|_| vec![F::ZERO; height]).collect();
    for b in 0..CTILDE_BITS {
        ct[b][last] = ctilde[b];
    }
    cols.extend(ct);
    cols
}

/// Build a full sound transcript trace for message `m_bytes` (SHAKE-256).
pub fn build_trace(m_bytes: &[u8], height: usize) -> (Vec<Vec<F>>, usize, Vec<F>) {
    let layout = MultiAbsorbLayout::new(m_bytes, SHAKE_256_RATE_BYTES);
    let n_blocks = layout.n_blocks;
    assert!(height >= n_blocks * ROUNDS && height.is_power_of_two());
    let rate_lanes = SHAKE_256_RATE_BYTES / 8; // 17

    // Base Keccak witness for the whole multi-block sponge.
    let mut trace: Vec<Vec<F>> = (0..ROUND_WIDTH).map(|_| vec![F::ZERO; height]).collect();
    crate::ml_dsa_shake_absorb_multi_air::fill_trace(&mut trace, height, &layout);

    // Secret msg columns: at boundary row 24b+23 (b<N-1), the absorbed
    // bits of block b+1 (rate lanes); zero elsewhere.
    let mut msg: Vec<Vec<F>> = (0..STATE_BITS).map(|_| vec![F::ZERO; height]).collect();
    for b in 0..n_blocks.saturating_sub(1) {
        let gr = b * ROUNDS + (ROUNDS - 1);
        let block = layout.block_bytes(b + 1);
        for lane in 0..NUM_LANES {
            let lane_val: u64 = if lane < rate_lanes {
                let mut bytes = [0u8; 8];
                bytes.copy_from_slice(&block[lane * 8..lane * 8 + 8]);
                u64::from_le_bytes(bytes)
            } else {
                0
            };
            for bit in 0..LANE_BITS {
                if (lane_val >> bit) & 1 == 1 {
                    // state bit column for (lane, bit) = lane*64 + bit.
                    msg[lane * LANE_BITS + bit][gr] = F::ONE;
                }
            }
        }
    }
    for m in msg {
        trace.push(m);
    }
    // c̃' = squeezed prefix = post_iota of the final active round, bits 0..256.
    let last = n_blocks * ROUNDS - 1;
    let ctilde: Vec<F> = (0..CTILDE_BITS)
        .map(|b| trace[cols::POST_IOTA_BASE + b][last])
        .collect();
    for pc in public_columns(height, n_blocks, &ctilde) {
        trace.push(pc);
    }
    debug_assert_eq!(trace.len(), WIDTH);
    let _ = (state_in_col, post_iota_col); // silence unused in some cfgs
    (trace, n_blocks, ctilde)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
    use std::time::Instant;

    // A message that pads to 2 SHAKE-256 blocks (so the absorb boundary
    // is exercised).
    fn sample_msg() -> Vec<u8> {
        (0..200u16).map(|i| (i as u8).wrapping_mul(37).wrapping_add(11)).collect()
    }

    #[test]
    fn transcript_sound_complete() {
        let height = 64usize;
        let (trace, n_blocks, ctilde) = build_trace(&sample_msg(), height);
        assert!(n_blocks >= 2, "want a multi-block message");
        let k = KeccakConsts::<F>::new();
        let groups = transcript_sound_groups(n_blocks);
        let total: usize = groups.iter().map(|g| g.0).sum();
        for row in 0..n_blocks * ROUNDS {
            let cur: Vec<F> = trace.iter().map(|c| c[row]).collect();
            let nxt: Vec<F> = trace.iter().map(|c| c[(row + 1) % height]).collect();
            let cv = eval_transcript_sound_g(&cur, &nxt, &k);
            assert_eq!(cv.len(), total);
            let mut j = 0usize;
            for (cnt, rows) in &groups {
                let fires = rows.contains(&row);
                for _ in 0..*cnt {
                    if fires {
                        assert!(cv[j] == F::ZERO, "transcript constraint {j} nonzero at row {row}");
                    }
                    j += 1;
                }
            }
        }
    }

    #[test]
    #[ignore]
    fn transcript_sound_measure() {
        let height = 64usize;
        let (trace, n_blocks, ctilde) = build_trace(&sample_msg(), height);
        let groups = transcript_sound_groups(n_blocks);
        let total: usize = groups.iter().map(|g| g.0).sum();
        let cf = KeccakConsts::<F>::new();
        let ce = KeccakConsts::<Ext>::new();
        let eval_f = |c: &[F], n: &[F]| eval_transcript_sound_g(c, n, &cf);
        let eval_e = |c: &[Ext], n: &[Ext]| eval_transcript_sound_g(c, n, &ce);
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
        let pubcols = public_columns(height, n_blocks, &ctilde);
        eprintln!(
            "ML-DSA TRANSCRIPT sound ({n_blocks}-block SHAKE-256): width={WIDTH} secret={SECRET_COLS} height={height} blowup={blowup} r={queries} deg_bound={deg_bound} cons={total}"
        );
        let ph = [3u8; 32];
        let seed = [7u8; 32];
        let ds = b"ml-dsa-transcript-sound";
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
        assert!(ok, "honest transcript sound proof must verify");

        // c̃' == c̃ binding: verifying the honest proof against a WRONG
        // public c̃ must reject (the output pin fails).
        let mut wrong_ct = ctilde.clone();
        wrong_ct[0] = wrong_ct[0] + F::ONE; // flip bit 0
        let wrong_pub = public_columns(height, n_blocks, &wrong_ct);
        let wrong_ok = verify_bound(&air, &proof, ph, ds, &wrong_pub, &eval_e).is_ok();
        eprintln!("WRONG c̃ (public challenge mismatch): verify={wrong_ok}");
        assert!(!wrong_ok, "proof must reject a mismatched public c̃");

        // Tamper a state bit in block 1 (post-absorb permutation).
        let mut bad = trace.clone();
        bad[state_in_col(1, 1, 5)][ROUNDS + 3] = bad[state_in_col(1, 1, 5)][ROUNDS + 3] + F::ONE;
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &pubcols, &eval_e).is_ok();
        eprintln!("TAMPERED (block-1 state bit): verify={bad_ok}");
        assert!(!bad_ok, "tampered transcript trace must reject");
    }
}
