//! Field-generic (sound-prover) RESHAPING sub-AIR: moves a committed
//! vector from one layout to another so that cross-height / cross-layout
//! ML-DSA bindings (e.g. w_approx between the INTT state cells and the
//! decompose `r` column, or z_ntt between V17-C and V17-A) can be made by
//! the joint prover, which binds only columns of equal height and layout.
//!
//! ## Why a routing network (not a permutation argument)
//!
//! A PLONK-style permutation (grand-product) argument would need
//! Fiat–Shamir challenges injected into the constraint evaluator AFTER
//! the trace is committed — surgery on the validated `BoundAir` eval
//! model (`Fn(&[A],&[A]) -> Vec<A>`, no challenge slot).  Instead we route
//! with a **conditional-swap network**: the target permutation is FIXED
//! and PUBLIC, so each layer's swap decisions are public control bits.  A
//! swap of a pair `(a, b)` under a boolean control `c` is
//!
//!   out_a = a + c·(b − a)        out_b = b − c·(b − a)
//!
//! degree 2 (public control × secret value), exactly the family already
//! used for the NTT butterfly routing.  Stacking `D` layers over a
//! butterfly/Beneš topology realises any permutation with no challenges,
//! so the reshaping composes with the existing joint prover unchanged.
//!
//! This module provides the core SWAP-LAYER primitive (one routing layer:
//! `nxt = conditional_swap(cur, public_controls)`), validated honest and
//! tamper.  A full reshape is a stack of these layers (one per trace row)
//! with the pairing stride fixed per layer; the control bits are computed
//! once, offline, for the required permutation (Beneš routing), and
//! enter as public columns — see `full-network assembly` below.
#![allow(non_snake_case)]

use ark_ff::Field;
use ark_goldilocks::Goldilocks as F;

use crate::sound::Ext;
pub use crate::ml_dsa_coeff_sound::MlDsaAlg;

/// One conditional-swap routing layer over an `L`-element vector laid out
/// as columns `0..L` (secret), with `L/2` public control columns at
/// `OFF_CTRL = L`.  At row `r` the pair `(2i, 2i+1)` is swapped into row
/// `r+1` iff control `i` is 1.  (This layer swaps adjacent pairs; other
/// strides are obtained by permuting the fixed column wiring, which is
/// public and costs no constraints.)
pub struct ReshapeLayer {
    pub l: usize,
}
impl ReshapeLayer {
    pub const fn width(&self) -> usize {
        self.l + self.l / 2
    }
    pub const fn off_ctrl(&self) -> usize {
        self.l
    }
    pub const fn secret_cols(&self) -> usize {
        self.l
    }
    /// Constraints per row: L/2 control booleanity + L swap identities.
    pub const fn num_constraints(&self) -> usize {
        self.l / 2 + self.l
    }
}

/// UNGATED field-generic swap-layer constraints (control booleanity +
/// the paired swap identities reading `nxt`).  Gated to the routing rows
/// by `reshape_groups`.
pub fn eval_reshape_layer_g<A: MlDsaAlg>(cur: &[A], nxt: &[A], layer: &ReshapeLayer) -> Vec<A> {
    let l = layer.l;
    let off = layer.off_ctrl();
    let one = A::embed(F::ONE);
    let mut out = Vec::with_capacity(layer.num_constraints());
    // control booleanity
    for i in 0..l / 2 {
        let c = cur[off + i];
        out.push(c * (c - one));
    }
    // swap identities: nxt[2i] = a + c(b-a); nxt[2i+1] = b - c(b-a)
    for i in 0..l / 2 {
        let a = cur[2 * i];
        let b = cur[2 * i + 1];
        let c = cur[off + i];
        let d = b - a;
        out.push(nxt[2 * i] - (a + c * d));
        out.push(nxt[2 * i + 1] - (b - c * d));
    }
    out
}

/// Groups for a reshape of `layers` routing transitions: all constraints
/// gated to the active routing rows `0..layers` (other rows are padding
/// and unconstrained).  A single swap layer uses `layers = 1`.
pub fn reshape_groups(layer: &ReshapeLayer, layers: usize) -> Vec<(usize, Vec<usize>)> {
    vec![(layer.num_constraints(), (0..layers).collect())]
}

/// Public control columns for a single swap layer applied at row 0:
/// `controls[i]` ∈ {0,1} says whether pair `(2i,2i+1)` swaps.
pub fn public_columns(layer: &ReshapeLayer, height: usize, controls: &[bool]) -> Vec<Vec<F>> {
    assert_eq!(controls.len(), layer.l / 2);
    let mut cols: Vec<Vec<F>> = (0..layer.l / 2).map(|_| vec![F::ZERO; height]).collect();
    for i in 0..layer.l / 2 {
        if controls[i] {
            cols[i][0] = F::ONE; // layer applied at the row-0 → row-1 transition
        }
    }
    cols
}

/// Build a 2-row sound trace: row 0 = `input`, row 1 = conditionally
/// swapped output, plus the public control columns.
pub fn build_trace(input: &[F], controls: &[bool], height: usize) -> Vec<Vec<F>> {
    let l = input.len();
    let layer = ReshapeLayer { l };
    assert_eq!(controls.len(), l / 2);
    assert!(height >= 2 && height.is_power_of_two());
    let mut trace: Vec<Vec<F>> = (0..layer.secret_cols()).map(|_| vec![F::ZERO; height]).collect();
    for c in 0..l {
        trace[c][0] = input[c];
    }
    // apply swap into row 1
    for i in 0..l / 2 {
        let (a, b) = (input[2 * i], input[2 * i + 1]);
        if controls[i] {
            trace[2 * i][1] = b;
            trace[2 * i + 1][1] = a;
        } else {
            trace[2 * i][1] = a;
            trace[2 * i + 1][1] = b;
        }
    }
    for pc in public_columns(&layer, height, controls) {
        trace.push(pc);
    }
    trace
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};

    #[test]
    fn reshape_layer_complete_and_sound() {
        let l = 8usize;
        let layer = ReshapeLayer { l };
        let height = 16usize; // small, power of two
        let input: Vec<F> = (0..l).map(|i| F::from((i * 7 + 1) as u64)).collect();
        let controls = vec![true, false, true, true]; // L/2 = 4
        let trace = build_trace(&input, &controls, height);

        // Completeness: constraints vanish on the routing transition row.
        let k = ();
        let _ = k;
        let cur: Vec<F> = trace.iter().map(|c| c[0]).collect();
        let nxt: Vec<F> = trace.iter().map(|c| c[1]).collect();
        for (i, v) in eval_reshape_layer_g(&cur, &nxt, &layer).iter().enumerate() {
            assert!(*v == F::ZERO, "reshape constraint {i} nonzero on honest swap");
        }
        // The output is the expected conditional swap.
        for i in 0..l / 2 {
            let (a, b) = (input[2 * i], input[2 * i + 1]);
            let (ea, eb) = if controls[i] { (b, a) } else { (a, b) };
            assert_eq!(trace[2 * i][1], ea);
            assert_eq!(trace[2 * i + 1][1], eb);
        }

        // Sound prove/verify + tamper.
        let groups = reshape_groups(&layer, 1);
        let eval_f = move |c: &[F], n: &[F]| eval_reshape_layer_g(c, n, &layer);
        let eval_e = move |c: &[Ext], n: &[Ext]| eval_reshape_layer_g(c, n, &ReshapeLayer { l });
        let nxt_cols: Vec<usize> = (0..l).collect();
        let (queries, mask_deg) = (55usize, 128usize);
        let deg_bound = (2 * (height + mask_deg)).next_power_of_two();
        let mut blowup = 16usize;
        while 4 * deg_bound > height * blowup {
            blowup *= 2;
        }
        let air = BoundAir {
            n_trace: height, blowup, width: ReshapeLayer { l }.width(), secret_cols: l,
            nxt_cols: &nxt_cols, groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        let pubcols = public_columns(&ReshapeLayer { l }, height, &controls);
        let ph = [6u8; 32];
        let seed = [1u8; 32];
        let ds = b"ml-dsa-reshape";
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let ok = verify_bound(&air, &proof, ph, ds, &pubcols, &eval_e).is_ok();
        let bytes = serialize_bound(&proof);
        eprintln!("ML-DSA reshape swap-layer sound: L={l} height={height}; HONEST verify={ok} proof={:.4} MiB", bytes.len() as f64 / 1048576.0);
        assert!(ok, "honest reshape proof must verify");

        let mut bad = trace.clone();
        bad[0][1] = bad[0][1] + F::ONE; // wrong output of the swap
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &pubcols, &eval_e).is_ok();
        eprintln!("ML-DSA reshape: TAMPERED output verify={bad_ok}");
        assert!(!bad_ok, "tampered reshape output must reject");
    }
}

// ═════════════════════════════════════════════════════════════════════
//  FULL MULTI-LAYER NETWORK (odd-even transposition reshape)
// ═════════════════════════════════════════════════════════════════════
//
// A stack of swap layers realises any fixed permutation.  The per-layer
// pairing alternates between EVEN stride — pairs (2i, 2i+1) — and ODD
// stride — pairs (2i+1, 2i+2), with lanes 0 and L-1 passing through.
// Over L such layers an odd-even transposition network reaches every
// permutation of L lanes.  The alternation is row-dependent STRUCTURE, so
// (exactly as the NTT and Keccak) the evaluator emits BOTH the even-stride
// and odd-stride swap constraints UNGATED, and `reshape_net_groups` gates
// the even set to even rows and the odd set to odd rows.
//
//   layout: secret [ value(L) ] | public [ ce(L/2) | co(L/2-1) ]
//   even row r: nxt = even-swap(cur, ce@row r)
//   odd  row r: nxt = odd-swap(cur, co@row r);  lanes 0, L-1 unchanged
//
// Controls are computed offline for the target permutation σ (odd-even
// routing) and enter as the public ce/co columns, so the verifier
// reconstructs them from σ just like the NTT schedule.

pub struct ReshapeNet {
    pub l: usize,
}
impl ReshapeNet {
    pub const fn secret_cols(&self) -> usize {
        self.l
    }
    pub const fn off_ce(&self) -> usize {
        self.l
    }
    pub const fn off_co(&self) -> usize {
        self.l + self.l / 2
    }
    pub const fn width(&self) -> usize {
        self.l + self.l / 2 + (self.l / 2 - 1)
    }
    /// even-swap identities + booleanity, then odd-swap identities +
    /// booleanity + the two passthrough lanes.
    pub const fn even_cons(&self) -> usize {
        self.l / 2 /*bool*/ + self.l /*2 per pair*/
    }
    pub const fn odd_cons(&self) -> usize {
        (self.l / 2 - 1) /*bool*/ + 2 * (self.l / 2 - 1) /*swaps*/ + 2 /*passthrough lanes 0,L-1*/
    }
    pub const fn num_constraints(&self) -> usize {
        self.even_cons() + self.odd_cons()
    }
}

pub fn eval_reshape_net_g<A: MlDsaAlg>(cur: &[A], nxt: &[A], net: &ReshapeNet) -> Vec<A> {
    let l = net.l;
    let one = A::embed(F::ONE);
    let mut out = Vec::with_capacity(net.num_constraints());
    // ── even block ──
    for i in 0..l / 2 {
        let c = cur[net.off_ce() + i];
        out.push(c * (c - one));
    }
    for i in 0..l / 2 {
        let a = cur[2 * i];
        let b = cur[2 * i + 1];
        let c = cur[net.off_ce() + i];
        let d = b - a;
        out.push(nxt[2 * i] - (a + c * d));
        out.push(nxt[2 * i + 1] - (b - c * d));
    }
    // ── odd block ──
    for i in 0..l / 2 - 1 {
        let c = cur[net.off_co() + i];
        out.push(c * (c - one));
    }
    for i in 0..l / 2 - 1 {
        let a = cur[2 * i + 1];
        let b = cur[2 * i + 2];
        let c = cur[net.off_co() + i];
        let d = b - a;
        out.push(nxt[2 * i + 1] - (a + c * d));
        out.push(nxt[2 * i + 2] - (b - c * d));
    }
    // lanes 0 and L-1 pass through on odd layers.
    out.push(nxt[0] - cur[0]);
    out.push(nxt[l - 1] - cur[l - 1]);
    out
}

/// Gate the even block to even rows and the odd block to odd rows, over
/// the `depth` routing transitions `0..depth`.
pub fn reshape_net_groups(net: &ReshapeNet, depth: usize) -> Vec<(usize, Vec<usize>)> {
    let even: Vec<usize> = (0..depth).filter(|r| r % 2 == 0).collect();
    let odd: Vec<usize> = (0..depth).filter(|r| r % 2 == 1).collect();
    vec![(net.even_cons(), even), (net.odd_cons(), odd)]
}

/// Apply one even/odd layer natively.
fn apply_layer(state: &[F], even: bool, ce: &[bool], co: &[bool], l: usize) -> Vec<F> {
    let mut nxt = state.to_vec();
    if even {
        for i in 0..l / 2 {
            if ce[i] {
                nxt.swap(2 * i, 2 * i + 1);
            }
        }
    } else {
        for i in 0..l / 2 - 1 {
            if co[i] {
                nxt.swap(2 * i + 1, 2 * i + 2);
            }
        }
    }
    nxt
}

/// Build a sound trace for a `depth`-layer odd-even network with the given
/// per-layer controls, plus the public control columns.  Returns the trace
/// and the realised output (final routing row).
pub fn build_net_trace(
    input: &[F],
    controls: &[Vec<bool>], // one entry per layer; L/2 (even) or L/2-1 (odd) bits
    height: usize,
) -> (Vec<Vec<F>>, Vec<F>) {
    let l = input.len();
    let net = ReshapeNet { l };
    let depth = controls.len();
    assert!(height >= depth + 1 && height.is_power_of_two());
    let mut trace: Vec<Vec<F>> = (0..net.secret_cols()).map(|_| vec![F::ZERO; height]).collect();
    // value rows
    let mut state = input.to_vec();
    for c in 0..l {
        trace[c][0] = state[c];
    }
    for (d, ctrl) in controls.iter().enumerate() {
        let even = d % 2 == 0;
        let (ce, co): (Vec<bool>, Vec<bool>) = if even {
            (ctrl.clone(), vec![false; l / 2 - 1])
        } else {
            (vec![false; l / 2], ctrl.clone())
        };
        state = apply_layer(&state, even, &ce, &co, l);
        for c in 0..l {
            trace[c][d + 1] = state[c];
        }
    }
    let output = state;
    // public control columns.
    let mut ce_cols: Vec<Vec<F>> = (0..l / 2).map(|_| vec![F::ZERO; height]).collect();
    let mut co_cols: Vec<Vec<F>> = (0..l / 2 - 1).map(|_| vec![F::ZERO; height]).collect();
    for (d, ctrl) in controls.iter().enumerate() {
        if d % 2 == 0 {
            for i in 0..l / 2 {
                if ctrl[i] {
                    ce_cols[i][d] = F::ONE;
                }
            }
        } else {
            for i in 0..l / 2 - 1 {
                if ctrl[i] {
                    co_cols[i][d] = F::ONE;
                }
            }
        }
    }
    for c in ce_cols {
        trace.push(c);
    }
    for c in co_cols {
        trace.push(c);
    }
    debug_assert_eq!(trace.len(), net.width());
    (trace, output)
}

/// Public control columns for verification.
pub fn net_public_columns(net: &ReshapeNet, controls: &[Vec<bool>], height: usize) -> Vec<Vec<F>> {
    let l = net.l;
    let mut ce_cols: Vec<Vec<F>> = (0..l / 2).map(|_| vec![F::ZERO; height]).collect();
    let mut co_cols: Vec<Vec<F>> = (0..l / 2 - 1).map(|_| vec![F::ZERO; height]).collect();
    for (d, ctrl) in controls.iter().enumerate() {
        if d % 2 == 0 {
            for i in 0..l / 2 {
                if ctrl[i] {
                    ce_cols[i][d] = F::ONE;
                }
            }
        } else {
            for i in 0..l / 2 - 1 {
                if ctrl[i] {
                    co_cols[i][d] = F::ONE;
                }
            }
        }
    }
    let mut cols = ce_cols;
    cols.extend(co_cols);
    cols
}

#[cfg(test)]
mod net_tests {
    use super::*;
    use crate::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};

    #[test]
    fn reshape_net_sound_and_realises_permutation() {
        let l = 8usize;
        let net = ReshapeNet { l };
        let depth = 8usize; // odd-even transposition: L layers reach any perm
        let height = (depth + 1).next_power_of_two(); // 16
        let input: Vec<F> = (0..l).map(|i| F::from((i * 5 + 3) as u64)).collect();

        // Deterministic pseudo-random controls per layer.
        let controls: Vec<Vec<bool>> = (0..depth)
            .map(|d| {
                let n = if d % 2 == 0 { l / 2 } else { l / 2 - 1 };
                (0..n).map(|i| ((d * 7 + i * 3 + 1) % 2) == 0).collect()
            })
            .collect();

        let (trace, output) = build_net_trace(&input, &controls, height);
        // Native recomputation of the realised permutation.
        let mut expect = input.clone();
        for (d, ctrl) in controls.iter().enumerate() {
            let even = d % 2 == 0;
            let (ce, co): (Vec<bool>, Vec<bool>) = if even {
                (ctrl.clone(), vec![false; l / 2 - 1])
            } else {
                (vec![false; l / 2], ctrl.clone())
            };
            expect = apply_layer(&expect, even, &ce, &co, l);
        }
        assert_eq!(output, expect, "network output must match applied layers");
        // output must be a permutation of the input (multiset equal).
        let mut a = input.clone();
        let mut b = output.clone();
        a.sort();
        b.sort();
        assert_eq!(a, b, "reshape must be a permutation");

        // Completeness.
        let k = KeccakPlaceholder;
        let _ = k;
        let groups = reshape_net_groups(&net, depth);
        let total: usize = groups.iter().map(|g| g.0).sum();
        for row in 0..depth {
            let cur: Vec<F> = trace.iter().map(|c| c[row]).collect();
            let nxt: Vec<F> = trace.iter().map(|c| c[row + 1]).collect();
            let cv = eval_reshape_net_g(&cur, &nxt, &net);
            assert_eq!(cv.len(), total);
            let mut j = 0;
            for (cnt, rows) in &groups {
                let fires = rows.contains(&row);
                for _ in 0..*cnt {
                    if fires {
                        assert!(cv[j] == F::ZERO, "net constraint {j} nonzero at row {row}");
                    }
                    j += 1;
                }
            }
        }

        // Sound prove/verify + tamper.
        let eval_f = move |c: &[F], n: &[F]| eval_reshape_net_g(c, n, &net);
        let eval_e = move |c: &[Ext], n: &[Ext]| eval_reshape_net_g(c, n, &ReshapeNet { l });
        let nxt_cols: Vec<usize> = (0..l).collect();
        let (queries, mask_deg) = (55usize, 128usize);
        let deg_bound = (2 * (height + mask_deg)).next_power_of_two();
        let mut blowup = 16usize;
        while 4 * deg_bound > height * blowup {
            blowup *= 2;
        }
        let air = BoundAir {
            n_trace: height, blowup, width: ReshapeNet { l }.width(), secret_cols: l,
            nxt_cols: &nxt_cols, groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        let pubcols = net_public_columns(&ReshapeNet { l }, &controls, height);
        let ph = [2u8; 32];
        let seed = [9u8; 32];
        let ds = b"ml-dsa-reshape-net";
        let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
        let ok = verify_bound(&air, &proof, ph, ds, &pubcols, &eval_e).is_ok();
        let bytes = serialize_bound(&proof);
        eprintln!("ML-DSA reshape NET sound: L={l} depth={depth} height={height}; HONEST verify={ok} proof={:.4} MiB", bytes.len() as f64 / 1048576.0);
        assert!(ok, "honest reshape network must verify");

        let mut bad = trace.clone();
        bad[3][4] = bad[3][4] + F::ONE; // corrupt an intermediate routing cell
        let bp = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
        let bad_ok = verify_bound(&air, &bp, ph, ds, &pubcols, &eval_e).is_ok();
        eprintln!("ML-DSA reshape NET: TAMPERED verify={bad_ok}");
        assert!(!bad_ok, "tampered reshape network must reject");
    }
    struct KeccakPlaceholder;
}

// ─────────────────────────────────────────────────────────────────────
//  BENEŠ OPTIMISATION (O(log L) depth — future)
// ─────────────────────────────────────────────────────────────────────
//
// A reshape realising an arbitrary FIXED public permutation σ over an
// L-element vector is a stack of `D = 2·log2(L) − 1` swap layers in a
// Beneš topology:
//
//   * Trace height = D + 1 rows; row 0 = source layout, row D = target
//     layout.  Width = L secret value columns + (L/2)·D public control
//     columns (one control block per layer, nonzero at that layer's row).
//   * Per row r (0 ≤ r < D): `eval_reshape_layer_g` with the pairing
//     stride of layer r.  Adjacent-pair swaps above cover stride 1; other
//     strides reuse the SAME identities on a fixed, public column pairing
//     `pair_r(i) = (p, q)` — no extra constraints, just different indices.
//   * The control bits are computed offline by the standard Beneš routing
//     algorithm for σ and placed in the public control columns, so the
//     verifier reconstructs them from σ (which is part of the public AIR
//     shape) exactly as it reconstructs the NTT schedule.
//
// Then the joint prover binds, at equal height:
//   source layout (row 0)  ↔  neighbour sub-AIR A's columns, and
//   target layout (row D)  ↔  neighbour sub-AIR B's columns,
// after padding the shorter neighbour to the reshape height.  This closes
// the heterogeneous ML-DSA bindings (w_approx: INTT↔decompose; z_ntt:
// V17-C↔V17-A; etc.) with the same mask-cancelling claim equality the
// matched-height COEFF chain already uses.
