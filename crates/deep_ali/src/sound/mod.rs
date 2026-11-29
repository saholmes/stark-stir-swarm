//! Trace-bound prove/verify wrapper for v2 sub-AIRs.
//!
//! Closes the malicious-prover soundness gap (audit doc gap #5) by
//! adding a parallel trace LDE Merkle commitment alongside the FRI's
//! `c_eval` commitment, opening trace cells at every FRI query
//! position, and having the verifier re-evaluate the constraint
//! formula at the queried trace cells.
//!
//! ## Soundness
//!
//! For each FRI query position `x ∈ H_0` (the LDE domain), the
//! verifier checks `c_eval(x) · Z_H(x) = Σ α_j · Φ_j(trace[x], x)`.
//! For an honest prover with valid AIR, this holds at all `x`.  For a
//! malicious prover with an invalid trace (some `j, i` such that
//! `Φ_j(trace[i], i) ≠ 0` for `i ∈ H ⊂ H_0`), the check fails at any
//! queried `x = i`.  With `r` queries at rate `ρ`, soundness ≥
//! `1 − ρ^r`.  At `r=54, ρ=1/32`: 270 bits.  At `r=79`: 395.  At
//! `r=105`: 525.  Comfortably above NIST PQ Level 1/3/5 targets.
//!
//! ## Binding
//!
//! The trace_root is bound into pi_hash via `augment_pi_hash` BEFORE
//! the FRI's FS challenges are derived, so the prover cannot adjust
//! the trace post-commitment.

#![allow(non_snake_case, dead_code)]

use crate::{CompositionInfo, enable_parallel, poly_div_zh};
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use ark_ff::{Field, One as _, Zero as _};
use ark_goldilocks::Goldilocks as F;
use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize, Compress, Validate};

use merkle::{
    MerkleChannelCfg, MerkleOpening, MerkleTreeChannel, compute_leaf_hash,
};
use hash::selected::{HASH_BYTES, SelectedHasher};
use sha3::{Digest as _, Sha3_256};

use crate::fri_sound::{deep_fri_prove, deep_fri_verify, DeepFriProof, FriDomain};
use crate::tower_field::TowerField;

// ─── F_ext selection (matches orchestration's `Ext`) ──────────────

#[cfg(any(feature = "sha3-256", feature = "sha3-384"))]
pub type Ext = crate::sextic_ext::SexticExt;

#[cfg(feature = "sha3-512")]
pub type Ext = crate::octic_ext::OcticExt;

#[cfg(not(any(feature = "sha3-256", feature = "sha3-384", feature = "sha3-512")))]
pub type Ext = crate::sextic_ext::SexticExt;

// ─── Augmented proof bundle ───────────────────────────────────────

/// One trace opening at a queried LDE position: cell values + Merkle
/// path proof against `trace_root`.
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct TraceOpening {
    /// W F-values: trace cells at the queried row, one per column.
    pub cells: Vec<F>,
    /// Merkle path from the cells' leaf hash to `trace_root`.
    pub merkle: MerkleOpening,
}

/// Augmented proof bundle: standard FRI proof + parallel trace
/// commitment + per-query trace openings (cur and nxt rows).
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct SubAirProofWithTrace {
    /// Serialized `DeepFriProof<Ext>`.
    pub fri_proof_bytes: Vec<u8>,
    /// Merkle root over trace LDE rows.
    pub trace_root: [u8; HASH_BYTES],
    /// Trace cells + paths at queried positions (one per FRI query).
    pub openings_cur: Vec<TraceOpening>,
    /// Trace cells + paths at `(queried_pos + blowup) mod n_lde`.
    /// Needed for `eval_per_row(cur, nxt, row)`.
    pub openings_nxt: Vec<TraceOpening>,
}

/// Trace-bound masked DEEP-ALI prover/verifier (drone-iff fork addition).
pub mod bound;

// ─── Helpers ──────────────────────────────────────────────────────

fn merkle_depth(leaves: usize, arity: usize) -> usize {
    assert!(arity >= 2);
    let mut depth = 1usize;
    let mut cur = leaves;
    while cur > arity {
        cur = (cur + arity - 1) / arity;
        depth += 1;
    }
    depth
}

fn pick_arity(n: usize) -> usize {
    if n % 16 == 0 { 16 }
    else if n % 8 == 0 { 8 }
    else if n % 4 == 0 { 4 }
    else if n % 2 == 0 { 2 }
    else { 1 }  // shouldn't happen for power-of-two LDE sizes
}

/// Tree config for the trace LDE Merkle tree.  Distinct
/// `tree_label` (0xAA) from FRI's f0 tree (0xFF) avoids any
/// cross-tree confusion.
fn trace_tree_cfg(n_lde: usize) -> MerkleChannelCfg {
    let arity = pick_arity(n_lde).max(2);
    let depth = merkle_depth(n_lde, arity);
    MerkleChannelCfg::new(vec![arity; depth], 0xAA_AA_AA_AA)
}

/// Domain-separated tag absorbed into the trace Merkle hashing.
/// Uses the level-matched `SelectedHasher` so `[u8; HASH_BYTES]`
/// has the correct width at every NIST PQ level.
fn trace_tree_tag(n_lde: usize, width: usize, domain_sep: &[u8]) -> [u8; HASH_BYTES] {
    let mut h = SelectedHasher::new();
    h.update(b"deep_ali/sub_air_with_trace/v1");
    h.update(domain_sep);
    h.update(&(n_lde as u64).to_le_bytes());
    h.update(&(width as u64).to_le_bytes());
    let out = h.finalize();
    let mut tag = [0u8; HASH_BYTES];
    tag.copy_from_slice(out.as_slice());
    tag
}

/// Bind `trace_root` into the FS challenge derivation.
pub fn augment_pi_hash(
    pi_hash: &[u8; 32],
    trace_root: &[u8; HASH_BYTES],
    domain_sep: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"deep_ali/sub_air_with_trace/aug_pi_hash/v1");
    h.update(domain_sep);
    h.update(pi_hash);
    h.update(trace_root.as_ref());
    h.finalize().into()
}

/// LDE-domain element at index `i`: ω_{n_lde}^i.
pub fn lde_omega_pow(i: usize, n_lde: usize) -> F {
    let dom = GeneralEvaluationDomain::<F>::new(n_lde).expect("LDE domain power-of-two");
    dom.element(i)
}

/// Z_H(x) = x^{n_trace} − 1.
pub fn z_h_at(x: F, n_trace: usize) -> F {
    x.pow(&[n_trace as u64]) - F::one()
}

/// Build the trace LDE Merkle tree (packed leaves: W F-values per row).
/// Returns the root and the populated tree (kept for `open` calls).
fn commit_trace_lde(
    lde: &[Vec<F>],
    domain_sep: &[u8],
) -> ([u8; HASH_BYTES], MerkleTreeChannel) {
    let n_lde = lde[0].len();
    let width = lde.len();
    let cfg = trace_tree_cfg(n_lde);
    let tag = trace_tree_tag(n_lde, width, domain_sep);
    let mut tree = MerkleTreeChannel::new(cfg, tag);
    for i in 0..n_lde {
        let leaf: Vec<F> = (0..width).map(|c| lde[c][i]).collect();
        tree.push_leaf(&leaf);
    }
    let root = tree.finalize();
    (root, tree)
}

pub fn serialize_proof(proof: &SubAirProofWithTrace) -> Vec<u8> {
    let mut buf = Vec::new();
    proof.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize");
    buf
}

pub fn deserialize_proof(bytes: &[u8]) -> Result<SubAirProofWithTrace, String> {
    SubAirProofWithTrace::deserialize_with_mode(bytes, Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize sub-air proof: {e:?}"))
}

fn serialize_fri(proof: &DeepFriProof<Ext>) -> Vec<u8> {
    let mut buf = Vec::new();
    proof.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize FRI");
    buf
}

fn deserialize_fri(bytes: &[u8]) -> Result<DeepFriProof<Ext>, String> {
    DeepFriProof::<Ext>::deserialize_with_mode(bytes, Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize FRI: {e:?}"))
}

/// Extract the LDE query positions from a FRI or STIR proof.
///
/// In FRI mode, query positions are stored as `queries[k].per_layer_refs[0].i`
/// (the f0-layer index = LDE position).  In STIR mode, the proof's
/// `queries` vector is empty; the proximity-test queries live in
/// `stir_proximity_queries[k].raw_query_index`.  This helper unifies
/// both modes so the trace-opening loop in `prove_one_sub_air_*` works
/// in either LDT mode.
///
/// Returns `Err` if neither source has any queries (catches the
/// silent-skip soundness gap that the empty-queries guard was added
/// for — but allows STIR proofs through cleanly).
pub fn extract_query_positions(fri_proof: &DeepFriProof<Ext>) -> Result<Vec<usize>, String> {
    if !fri_proof.queries.is_empty() {
        Ok(fri_proof.queries.iter().map(|q| q.per_layer_refs[0].i).collect())
    } else if let Some(prox) = &fri_proof.stir_proximity_queries {
        if prox.is_empty() {
            return Err("sub-air verify: both FRI queries and STIR proximity queries are empty \
                        — no per-query trace-cell soundness check possible".into());
        }
        Ok(prox.iter().map(|p| p.raw_query_index).collect())
    } else {
        Err("sub-air verify: FRI queries vector is empty AND no STIR proximity queries present \
             — proof structure is invalid or both LDT modes were skipped".into())
    }
}

/// Extract the (LDE position, c_eval value) for query `k` from a
/// FRI or STIR proof.  Used by `verify_one_sub_air_with_trace`'s
/// per-query constraint check: `c_eval(x) · Z_H(x) == Σ α_j Φ_j(trace[x], x)`.
///
/// In FRI mode: `c_eval(x) = queries[k].per_layer_payloads[0].f_val` (Ext).
///
/// In STIR mode: `c_eval(x) = Ext::from_fp(stir_proximity_queries[k]
/// .fiber_f_vals[j])` where `j = (raw_query_index - base_index) /
/// n_next`.  Both arrays are bound to `proof.root_f0` via the f0
/// packed-Merkle commitment in `f0_packed_opening`, which the
/// outer `deep_fri_verify` separately checks.  Schwartz-Zippel
/// soundness for the per-query constraint check is identical in
/// both modes.
pub fn extract_query_position_and_c_eval(
    fri_proof: &DeepFriProof<Ext>,
    k: usize,
    n0: usize,
    m0: usize,
) -> Result<(usize, Ext), String> {
    if !fri_proof.queries.is_empty() {
        let q = &fri_proof.queries[k];
        let pos = q.per_layer_refs[0].i;
        let c_eval = q.per_layer_payloads[0].f_val;
        Ok((pos, c_eval))
    } else if let Some(prox) = &fri_proof.stir_proximity_queries {
        let pq = &prox[k];
        let pos = pq.raw_query_index;
        let n_next = n0 / m0;
        let base_index = pos % n_next;
        let j_for_raw = (pos - base_index) / n_next;
        if j_for_raw >= pq.fiber_f_vals.len() {
            return Err(format!(
                "STIR query {k}: fiber index {j_for_raw} out of bounds (fiber len = {})",
                pq.fiber_f_vals.len()
            ));
        }
        let c_eval = Ext::from_fp(pq.fiber_f_vals[j_for_raw]);
        Ok((pos, c_eval))
    } else {
        Err(format!("query {k}: no FRI nor STIR query data available"))
    }
}

// ─── Prove ────────────────────────────────────────────────────────

/// FS-derive constraint composition coefficients α_j ∈ F from
/// `aug_pi_hash` with `domain_sep` (matches orchestration's
/// `comb_coeffs` shape but consumes the augmented pi_hash so the
/// trace_root binds before α is sampled).
pub fn comb_coeffs_aug(
    num: usize,
    aug_pi_hash: &[u8; 32],
    domain_sep: &[u8],
) -> Vec<F> {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let mut shake = sha3::Shake256::default();
    shake.update(b"deep_ali/sub_air_with_trace/comb_coeffs/v1");
    shake.update(domain_sep);
    shake.update(aug_pi_hash);
    let mut reader = shake.finalize_xof();
    (0..num)
        .map(|_| {
            let mut buf = [0u8; 8];
            reader.read(&mut buf);
            F::from(u64::from_le_bytes(buf))
        })
        .collect()
}

/// Prove a single sub-AIR with a trace Merkle commitment bound to
/// pi_hash.  Mirrors the existing `prove_one_sub_air` but additionally
/// commits the trace LDE and opens trace cells at every FRI query.
///
/// `domain_sep` distinguishes sub-AIRs (e.g. `b"v17"`, `b"intt:0"`,
/// `b"t_mem"`).
///
/// `c_eval_fn(lde, n_trace, blowup, comb_coeffs)` produces the
/// constraint composition `c_eval` on the LDE, using the supplied
/// `comb_coeffs` (FS-derived from the AUGMENTED pi_hash, so they're
/// unpredictable until after the prover commits trace_root).
pub fn prove_one_sub_air_with_trace(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> SubAirProofWithTrace {
    let n0 = n_trace * blowup;
    let lde = crate::trace_import::lde_trace_columns(trace, n_trace, blowup)
        .expect("LDE construction");

    // 1. Commit trace LDE.
    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);

    // 2. Augment pi_hash so FRI's FS challenges depend on trace_root.
    let aug_pi_hash = augment_pi_hash(&pi_hash, &trace_root, domain_sep);

    // 3. Derive comb_coeffs from aug_pi_hash (binds trace_root before α).
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);

    // 4. Compute c_eval and run FRI under aug_pi_hash.
    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash);
    let fri_proof = deep_fri_prove::<Ext>(c_eval, domain, &params);

    // 4. Open trace at each queried position (cur + nxt for eval_per_row).
    //    `extract_query_positions` returns positions from FRI mode's
    //    `queries[k].per_layer_refs[0].i` or STIR mode's
    //    `stir_proximity_queries[k].raw_query_index`.
    let positions = extract_query_positions(&fri_proof)
        .expect("FRI/STIR proof has at least one query position");
    let n_queries = positions.len();
    let mut openings_cur = Vec::with_capacity(n_queries);
    let mut openings_nxt = Vec::with_capacity(n_queries);
    let width = lde.len();
    for &pos in &positions {
        let nxt_pos = (pos + blowup) % n0;
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        let nxt_cells: Vec<F> = (0..width).map(|c| lde[c][nxt_pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
        openings_nxt.push(TraceOpening { cells: nxt_cells, merkle: tree.open(nxt_pos) });
    }

    SubAirProofWithTrace {
        fri_proof_bytes: serialize_fri(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt,
    }
}

/// Zero-knowledge (hidden-amount) variant of [`prove_one_sub_air_with_trace`].
///
/// Identical to the base prover except the trace LDE is built with
/// [`crate::trace_import::lde_trace_columns_masked`]: every column in
/// `mask_cols` gets a random `r*Z_H` mask (degree `< mask_deg`) added before
/// the LDE.  Because `Z_H` vanishes on the trace rows, the committed trace
/// root, the FRI quotient (`c_eval` over the masked LDE) and the opened cells
/// are all internally consistent, so **the existing
/// [`verify_one_sub_air_with_trace`] verifies these proofs with no change**.
///
/// Properties (for a LINEAR AIR such as conservation):
/// - **Soundness preserved.** The mask is zero on the trace rows, so the real
///   witness is unchanged; if the trace violates the constraint, `C` is not
///   divisible by `Z_H` and `C + r'*Z_H` still isn't -> FRI's low-degree test
///   rejects. Masking cannot rescue a false statement.
/// - **Hiding.** The opened cells for masked columns are the trace value plus a
///   fresh uniform term off the trace domain; with `mask_deg >= n_queries`
///   every opened masked cell is independently blinded. Distinct `seed`s give
///   independent proofs of the same statement (the two-witness basis).
///
/// `mask_cols = []` reproduces [`prove_one_sub_air_with_trace`] bit-for-bit.
#[allow(clippy::too_many_arguments)]
pub fn prove_one_sub_air_with_trace_zk(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    mask_cols: &[usize],
    mask_deg: usize,
    seed: u64,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> SubAirProofWithTrace {
    let n0 = n_trace * blowup;
    let lde = crate::trace_import::lde_trace_columns_masked(
        trace, n_trace, blowup, mask_cols, mask_deg, seed,
    )
    .expect("masked LDE construction");

    // 1. Commit trace LDE (masked).
    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);

    // 2. Augment pi_hash so FRI's FS challenges depend on trace_root.
    let aug_pi_hash = augment_pi_hash(&pi_hash, &trace_root, domain_sep);

    // 3. Derive comb_coeffs from aug_pi_hash (binds trace_root before α).
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);

    // 4. Compute c_eval over the MASKED LDE and run FRI under aug_pi_hash.
    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash);
    let fri_proof = deep_fri_prove::<Ext>(c_eval, domain, &params);

    // 5. Open trace at each queried position (masked cells off the trace rows).
    let positions = extract_query_positions(&fri_proof)
        .expect("FRI/STIR proof has at least one query position");
    let n_queries = positions.len();
    let mut openings_cur = Vec::with_capacity(n_queries);
    let mut openings_nxt = Vec::with_capacity(n_queries);
    let width = lde.len();
    for &pos in &positions {
        let nxt_pos = (pos + blowup) % n0;
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        let nxt_cells: Vec<F> = (0..width).map(|c| lde[c][nxt_pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
        openings_nxt.push(TraceOpening { cells: nxt_cells, merkle: tree.open(nxt_pos) });
    }

    SubAirProofWithTrace {
        fri_proof_bytes: serialize_fri(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt,
    }
}

/// Coset (full-hiding) prover. Builds the masked trace LDE on the COSET `coset_offset · H_{n0}` via
/// [`crate::trace_import::lde_trace_columns_masked_coset`], so no committed/opened point is ever a trace
/// row. The caller supplies a `c_eval_fn` running a GLOBAL (ungated) coset merge
/// ([`crate::sound::deep_ali_merge_global_coset`]) with the same `coset_offset`, and checks the proof with
/// [`verify_one_sub_air_with_trace_global_coset`]. FRI is unchanged (the coset codeword `[q(η·ω^i)]` is
/// the subgroup LDE of `q(η·X)`, same degree). Hiding is sound ONLY for a global-polynomial AIR (§4ter).
#[allow(clippy::too_many_arguments)]
pub fn prove_one_sub_air_with_trace_zk_coset(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    mask_cols: &[usize],
    mask_deg: usize,
    seed: u64,
    coset_offset: F,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> SubAirProofWithTrace {
    let n0 = n_trace * blowup;
    let lde = crate::trace_import::lde_trace_columns_masked_coset(
        trace, n_trace, blowup, mask_cols, mask_deg, seed, coset_offset,
    )
    .expect("masked coset LDE construction");

    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);
    let aug_pi_hash = augment_pi_hash(&pi_hash, &trace_root, domain_sep);
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);

    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash);
    let fri_proof = deep_fri_prove::<Ext>(c_eval, domain, &params);

    let positions = extract_query_positions(&fri_proof)
        .expect("FRI/STIR proof has at least one query position");
    let n_queries = positions.len();
    let mut openings_cur = Vec::with_capacity(n_queries);
    let mut openings_nxt = Vec::with_capacity(n_queries);
    let width = lde.len();
    for &pos in &positions {
        let nxt_pos = (pos + blowup) % n0;
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        let nxt_cells: Vec<F> = (0..width).map(|c| lde[c][nxt_pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
        openings_nxt.push(TraceOpening { cells: nxt_cells, merkle: tree.open(nxt_pos) });
    }

    SubAirProofWithTrace {
        fri_proof_bytes: serialize_fri(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt,
    }
}

/// GLOBAL (ungated) coset verifier — counterpart to [`prove_one_sub_air_with_trace_zk_coset`].
///
/// Checks the AIR identity `c_eval(x)·Z_H(x) = phi(x)` at the COSET point `x = coset_offset · ω^pos` for
/// EVERY query (no last-row skip — a global cyclic constraint is enforced on all rows). `eval_global`
/// takes only `(cur, nxt)` (no row index). Since the coset is disjoint from the trace subgroup, `Z_H ≠ 0`
/// at every opened point, so every opened cell is a masked (hidden) value.
#[allow(clippy::too_many_arguments)]
pub fn verify_one_sub_air_with_trace_global_coset(
    proof: &SubAirProofWithTrace,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    coset_offset: F,
    eval_global: impl Fn(&[F], &[F]) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash = augment_pi_hash(&pi_hash, &proof.trace_root, domain_sep);

    let fri_proof = deserialize_fri(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash);
    if !deep_fri_verify::<Ext>(&params, &fri_proof) {
        return Err("FRI verify rejected".into());
    }

    let positions = extract_query_positions(&fri_proof)?;
    let n_queries = positions.len();
    let m0 = params.schedule.first().copied().unwrap_or(2);

    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);
    if comb_coeffs.len() != num_constraints {
        return Err(format!(
            "comb_coeffs length {} ≠ num_constraints {num_constraints}",
            comb_coeffs.len()
        ));
    }

    if proof.openings_cur.len() != n_queries || proof.openings_nxt.len() != n_queries {
        return Err(format!(
            "trace openings count mismatch: cur={} nxt={} expected={n_queries}",
            proof.openings_cur.len(), proof.openings_nxt.len()
        ));
    }

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);

    for k in 0..n_queries {
        let (pos, c_eval_at_pos) = extract_query_position_and_c_eval(&fri_proof, k, n0, m0)?;
        debug_assert_eq!(pos, positions[k]);
        let nxt_pos = (pos + blowup) % n0;

        let cur_op = &proof.openings_cur[k];
        let nxt_op = &proof.openings_nxt[k];
        if cur_op.cells.len() != width || nxt_op.cells.len() != width {
            return Err(format!(
                "query {k}: cells len mismatch (cur={}, nxt={}, expected={width})",
                cur_op.cells.len(), nxt_op.cells.len()
            ));
        }
        if cur_op.merkle.index != pos {
            return Err(format!("query {k}: cur Merkle index {} ≠ FRI position {pos}", cur_op.merkle.index));
        }
        if nxt_op.merkle.index != nxt_pos {
            return Err(format!("query {k}: nxt Merkle index {} ≠ expected {nxt_pos}", nxt_op.merkle.index));
        }

        let cur_leaf = compute_leaf_hash(&cfg, pos, &cur_op.cells);
        if cur_leaf != cur_op.merkle.leaf {
            return Err(format!("query {k}: cur cells hash ≠ committed leaf"));
        }
        let nxt_leaf = compute_leaf_hash(&cfg, nxt_pos, &nxt_op.cells);
        if nxt_leaf != nxt_op.merkle.leaf {
            return Err(format!("query {k}: nxt cells hash ≠ committed leaf"));
        }

        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag) {
            return Err(format!("query {k}: cur trace Merkle path failed"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &nxt_op.merkle, &tag) {
            return Err(format!("query {k}: nxt trace Merkle path failed"));
        }

        // Global constraint: enforced at EVERY query (no last-row skip).
        let cvals = eval_global(&cur_op.cells, &nxt_op.cells);
        if cvals.len() != num_constraints {
            return Err(format!(
                "query {k}: eval_global returned {} ≠ {num_constraints} constraints",
                cvals.len()
            ));
        }
        let phi_at_pos: F = (0..num_constraints).map(|j| comb_coeffs[j] * cvals[j]).sum();

        // COSET geometric point x = coset_offset · ω^pos (Z_H(x) ≠ 0).
        let pos_f = coset_offset * lde_omega_pow(pos, n0);
        let z_h = z_h_at(pos_f, n_trace);
        let lhs = c_eval_at_pos * Ext::from_fp(z_h);
        let rhs = Ext::from_fp(phi_at_pos);
        if lhs != rhs {
            return Err(format!(
                "query {k} (pos={pos}): global constraint mismatch (coset).\n  c_eval·Z_H = {lhs:?}\n  phi = {rhs:?}"
            ));
        }
    }

    Ok(())
}

/// Per-constraint VANISHING-DOMAIN global coset verifier (path-A) — counterpart to
/// [`crate::sound::deep_ali_merge_vanishing_coset`]. Each constraint `C_j` is enforced only on its vanishing set
/// `vanishing_sets[j]` by multiplying it by the complement-vanishing `Z_H(x)/Z_{V_j}(x)` at the coset
/// point, so the identity checked is `Σ_j cc_j·C_j(x)·(Z_H/Z_{V_j})(x) = c_eval(x)·Z_H(x)`. `eval_global`
/// returns the raw `C_j` (row-independent). Hiding: the coset point `x = coset_offset·ω^pos` is never a
/// trace row, so opened cells are masked.
#[allow(clippy::too_many_arguments)]
pub fn verify_one_sub_air_with_trace_vanishing_coset(
    proof: &SubAirProofWithTrace,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    coset_offset: F,
    vanishing_sets: &[Vec<usize>],
    eval_global: impl Fn(&[F], &[F]) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash = augment_pi_hash(&pi_hash, &proof.trace_root, domain_sep);

    let fri_proof = deserialize_fri(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash);
    if !deep_fri_verify::<Ext>(&params, &fri_proof) {
        return Err("FRI verify rejected".into());
    }

    let positions = extract_query_positions(&fri_proof)?;
    let n_queries = positions.len();
    let m0 = params.schedule.first().copied().unwrap_or(2);

    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);
    if comb_coeffs.len() != num_constraints || vanishing_sets.len() != num_constraints {
        return Err("comb_coeffs / vanishing_sets length ≠ num_constraints".into());
    }
    if proof.openings_cur.len() != n_queries || proof.openings_nxt.len() != n_queries {
        return Err("trace openings count mismatch".into());
    }

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);

    for k in 0..n_queries {
        let (pos, c_eval_at_pos) = extract_query_position_and_c_eval(&fri_proof, k, n0, m0)?;
        debug_assert_eq!(pos, positions[k]);
        let nxt_pos = (pos + blowup) % n0;

        let cur_op = &proof.openings_cur[k];
        let nxt_op = &proof.openings_nxt[k];
        if cur_op.cells.len() != width || nxt_op.cells.len() != width {
            return Err(format!("query {k}: cells len mismatch"));
        }
        if cur_op.merkle.index != pos || nxt_op.merkle.index != nxt_pos {
            return Err(format!("query {k}: Merkle index mismatch"));
        }
        if compute_leaf_hash(&cfg, pos, &cur_op.cells) != cur_op.merkle.leaf
            || compute_leaf_hash(&cfg, nxt_pos, &nxt_op.cells) != nxt_op.merkle.leaf
        {
            return Err(format!("query {k}: cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag)
            || !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &nxt_op.merkle, &tag)
        {
            return Err(format!("query {k}: trace Merkle path failed"));
        }

        let cvals = eval_global(&cur_op.cells, &nxt_op.cells);
        if cvals.len() != num_constraints {
            return Err(format!("query {k}: eval_global returned {} ≠ {num_constraints}", cvals.len()));
        }
        // x = coset_offset · ω^pos; enforce each C_j only on V_j via the complement-vanishing multiplier.
        let pos_f = coset_offset * lde_omega_pow(pos, n0);
        let phi_at_pos: F = (0..num_constraints)
            .map(|j| {
                let mult = crate::sound::complement_vanishing_multiplier(pos_f, n_trace, &vanishing_sets[j]);
                comb_coeffs[j] * cvals[j] * mult
            })
            .sum();

        let z_h = z_h_at(pos_f, n_trace);
        let lhs = c_eval_at_pos * Ext::from_fp(z_h);
        let rhs = Ext::from_fp(phi_at_pos);
        if lhs != rhs {
            return Err(format!(
                "query {k} (pos={pos}): vanishing-coset constraint mismatch.\n  c_eval·Z_H = {lhs:?}\n  phi = {rhs:?}"
            ));
        }
    }

    Ok(())
}

/// Vanishing-coset verifier with PUBLIC-column binding — like
/// [`verify_one_sub_air_with_trace_vanishing_coset`], but for designated columns the verifier does NOT
/// trust the committed/opened cells (which a prover could forge); instead it OVERRIDES them with its own
/// `public_overrides[j] = (col_index, public_coset_lde)` (the coset-LDE of a PUBLIC polynomial, length n0,
/// computed by the verifier) before recomputing `phi`. If a prover used forged values for those columns in
/// its `c_eval`, the recomputed `phi` (with the true public values) mismatches `c_eval·Z_H` ⇒ reject.
///
/// Used to bind the Keccak `RC` columns to the real public round constants: a prover who forges `RC`
/// (committing to a different hash) is rejected, closing the §12bis soundness gap.
#[allow(clippy::too_many_arguments)]
pub fn verify_one_sub_air_with_trace_vanishing_coset_public(
    proof: &SubAirProofWithTrace,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    coset_offset: F,
    vanishing_sets: &[Vec<usize>],
    public_overrides: &[(usize, Vec<F>)],
    eval_global: impl Fn(&[F], &[F]) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash = augment_pi_hash(&pi_hash, &proof.trace_root, domain_sep);

    let fri_proof = deserialize_fri(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash);
    if !deep_fri_verify::<Ext>(&params, &fri_proof) {
        return Err("FRI verify rejected".into());
    }
    let positions = extract_query_positions(&fri_proof)?;
    let n_queries = positions.len();
    let m0 = params.schedule.first().copied().unwrap_or(2);
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);
    if comb_coeffs.len() != num_constraints || vanishing_sets.len() != num_constraints {
        return Err("comb_coeffs / vanishing_sets length ≠ num_constraints".into());
    }
    if proof.openings_cur.len() != n_queries || proof.openings_nxt.len() != n_queries {
        return Err("trace openings count mismatch".into());
    }
    for (c, lde) in public_overrides {
        if *c >= width {
            return Err(format!("public override col {c} ≥ width {width}"));
        }
        if lde.len() != n0 {
            return Err(format!("public override col {c}: lde len {} ≠ n0 {n0}", lde.len()));
        }
    }

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);

    for k in 0..n_queries {
        let (pos, c_eval_at_pos) = extract_query_position_and_c_eval(&fri_proof, k, n0, m0)?;
        debug_assert_eq!(pos, positions[k]);
        let nxt_pos = (pos + blowup) % n0;

        let cur_op = &proof.openings_cur[k];
        let nxt_op = &proof.openings_nxt[k];
        if cur_op.cells.len() != width || nxt_op.cells.len() != width {
            return Err(format!("query {k}: cells len mismatch"));
        }
        if cur_op.merkle.index != pos || nxt_op.merkle.index != nxt_pos {
            return Err(format!("query {k}: Merkle index mismatch"));
        }
        if compute_leaf_hash(&cfg, pos, &cur_op.cells) != cur_op.merkle.leaf
            || compute_leaf_hash(&cfg, nxt_pos, &nxt_op.cells) != nxt_op.merkle.leaf
        {
            return Err(format!("query {k}: cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag)
            || !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &nxt_op.merkle, &tag)
        {
            return Err(format!("query {k}: trace Merkle path failed"));
        }

        // OVERRIDE the designated public columns with the verifier's own public coset-LDE values — do NOT
        // trust the opened cells for these columns.
        let mut cur_cells = cur_op.cells.clone();
        let mut nxt_cells = nxt_op.cells.clone();
        for (c, lde) in public_overrides {
            cur_cells[*c] = lde[pos];
            nxt_cells[*c] = lde[nxt_pos];
        }

        let cvals = eval_global(&cur_cells, &nxt_cells);
        if cvals.len() != num_constraints {
            return Err(format!("query {k}: eval_global returned {} ≠ {num_constraints}", cvals.len()));
        }
        let pos_f = coset_offset * lde_omega_pow(pos, n0);
        let phi_at_pos: F = (0..num_constraints)
            .map(|j| {
                let mult = crate::sound::complement_vanishing_multiplier(pos_f, n_trace, &vanishing_sets[j]);
                comb_coeffs[j] * cvals[j] * mult
            })
            .sum();
        let z_h = z_h_at(pos_f, n_trace);
        if c_eval_at_pos * Ext::from_fp(z_h) != Ext::from_fp(phi_at_pos) {
            return Err(format!("query {k} (pos={pos}): vanishing-coset(public) constraint mismatch"));
        }
    }
    Ok(())
}

/// Variant of `prove_one_sub_air_with_trace` that returns the LDE and
/// the committed Merkle tree alongside the proof.  Use this when the
/// caller needs to open *additional* trace rows (e.g. cross-region
/// bindings for F2b) at known positions after the FRI proof is built.
///
/// The returned tree shares its commitment with `proof.trace_root`,
/// so subsequent `tree.open(pos)` calls produce openings the verifier
/// can authenticate via `verify_trace_row_at_raw_position`.
pub fn prove_one_sub_air_with_trace_capturing(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> (SubAirProofWithTrace, Vec<Vec<F>>, MerkleTreeChannel) {
    let n0 = n_trace * blowup;
    let lde = crate::trace_import::lde_trace_columns(trace, n_trace, blowup)
        .expect("LDE construction");

    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);
    let aug_pi_hash = augment_pi_hash(&pi_hash, &trace_root, domain_sep);
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);
    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash);
    let fri_proof = deep_fri_prove::<Ext>(c_eval, domain, &params);

    let positions = extract_query_positions(&fri_proof)
        .expect("FRI/STIR proof has at least one query position");
    let mut openings_cur = Vec::with_capacity(positions.len());
    let mut openings_nxt = Vec::with_capacity(positions.len());
    let width = lde.len();
    for &pos in &positions {
        let nxt_pos = (pos + blowup) % n0;
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        let nxt_cells: Vec<F> = (0..width).map(|c| lde[c][nxt_pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
        openings_nxt.push(TraceOpening { cells: nxt_cells, merkle: tree.open(nxt_pos) });
    }

    let proof = SubAirProofWithTrace {
        fri_proof_bytes: serialize_fri(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt,
    };
    (proof, lde, tree)
}

/// Open the trace at raw row `raw_row` (LDE position `raw_row * blowup`).
/// Returns a `TraceOpening` the verifier can authenticate against
/// `trace_root` via `verify_trace_row_at_raw_position`.
///
/// Used for F2b cross-region bindings — opens specific cells in
/// committed sub-traces so the verifier can check cross-region
/// equality without re-running the FRI.
pub fn open_trace_row_at_raw_position(
    lde: &[Vec<F>],
    tree: &MerkleTreeChannel,
    raw_row: usize,
    blowup: usize,
) -> TraceOpening {
    let pos = raw_row * blowup;
    let width = lde.len();
    let cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
    TraceOpening {
        cells,
        merkle: tree.open(pos),
    }
}

/// Verify a `TraceOpening` produced by `open_trace_row_at_raw_position`.
///
/// Checks: (a) opening's Merkle index equals `raw_row * blowup`,
/// (b) the cells hash to the committed leaf, and (c) the Merkle
/// path authenticates against `trace_root` (using the same cfg/tag
/// the prover used).  Returns the cells on success.
pub fn verify_trace_row_at_raw_position<'a>(
    opening: &'a TraceOpening,
    trace_root: &[u8; HASH_BYTES],
    raw_row: usize,
    blowup: usize,
    n_lde: usize,
    width: usize,
    domain_sep: &[u8],
) -> Result<&'a [F], String> {
    let pos = raw_row * blowup;
    if opening.merkle.index != pos {
        return Err(format!(
            "cross-binding opening: Merkle index {} ≠ expected raw_row·blowup = {pos}",
            opening.merkle.index
        ));
    }
    if opening.cells.len() != width {
        return Err(format!(
            "cross-binding opening: cells len {} ≠ expected width {width}",
            opening.cells.len()
        ));
    }
    let cfg = trace_tree_cfg(n_lde);
    let tag = trace_tree_tag(n_lde, width, domain_sep);
    let leaf = compute_leaf_hash(&cfg, pos, &opening.cells);
    if leaf != opening.merkle.leaf {
        return Err("cross-binding opening: cells hash ≠ committed leaf".into());
    }
    if !MerkleTreeChannel::verify_opening(&cfg, *trace_root, &opening.merkle, &tag) {
        return Err("cross-binding opening: Merkle path failed".into());
    }
    Ok(&opening.cells)
}

// ─── Verify ───────────────────────────────────────────────────────

/// Verify a sub-AIR proof produced by `prove_one_sub_air_with_trace`.
///
/// `eval_per_row_fn(cur_cells, nxt_cells, trace_row) -> Vec<F>` is the
/// AIR-specific constraint emitter; the verifier re-evaluates it at
/// the queried trace cells and compares against `c_eval(x) · Z_H(x)`.
pub fn verify_one_sub_air_with_trace(
    proof: &SubAirProofWithTrace,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    eval_per_row_fn: impl Fn(&[F], &[F], usize) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash = augment_pi_hash(&pi_hash, &proof.trace_root, domain_sep);

    // 1. Verify FRI under aug_pi_hash.
    let fri_proof = deserialize_fri(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash);
    if !deep_fri_verify::<Ext>(&params, &fri_proof) {
        return Err("FRI verify rejected".into());
    }

    // 1b. Extract query positions from FRI or STIR proof.  Returns
    // `Err` if both `queries` and `stir_proximity_queries` are empty
    // — defense-in-depth against a malformed proof that would
    // silently skip ALL per-query trace-cell soundness checks.
    //
    // Both FRI mode (`fri_proof.queries[k].per_layer_refs[0].i`) and
    // STIR mode (`fri_proof.stir_proximity_queries[k].raw_query_index`)
    // are now supported transparently.
    let positions = extract_query_positions(&fri_proof)?;
    let n_queries = positions.len();
    let m0 = params.schedule.first().copied().unwrap_or(2);

    // 2. Recompute combination coefficients (must match prover's α).
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);
    if comb_coeffs.len() != num_constraints {
        return Err(format!(
            "comb_coeffs length {} ≠ num_constraints {num_constraints}",
            comb_coeffs.len()
        ));
    }

    // 3. Per-query: verify trace openings + check c_eval · Z_H = phi.
    if proof.openings_cur.len() != n_queries || proof.openings_nxt.len() != n_queries {
        return Err(format!(
            "trace openings count mismatch: cur={} nxt={} expected={n_queries}",
            proof.openings_cur.len(), proof.openings_nxt.len()
        ));
    }

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);

    for k in 0..n_queries {
        let (pos, c_eval_at_pos) = extract_query_position_and_c_eval(
            &fri_proof, k, n0, m0,
        )?;
        debug_assert_eq!(pos, positions[k]);
        let nxt_pos = (pos + blowup) % n0;

        // 3a. Cell-count + index sanity.
        let cur_op = &proof.openings_cur[k];
        let nxt_op = &proof.openings_nxt[k];
        if cur_op.cells.len() != width || nxt_op.cells.len() != width {
            return Err(format!(
                "query {k}: cells len mismatch (cur={}, nxt={}, expected={width})",
                cur_op.cells.len(), nxt_op.cells.len()
            ));
        }
        if cur_op.merkle.index != pos {
            return Err(format!(
                "query {k}: cur Merkle index {} ≠ FRI position {pos}",
                cur_op.merkle.index
            ));
        }
        if nxt_op.merkle.index != nxt_pos {
            return Err(format!(
                "query {k}: nxt Merkle index {} ≠ expected {nxt_pos}",
                nxt_op.merkle.index
            ));
        }

        // 3b. Verify cell hash matches the committed leaf hash.
        let cur_leaf = compute_leaf_hash(&cfg, pos, &cur_op.cells);
        if cur_leaf != cur_op.merkle.leaf {
            return Err(format!(
                "query {k}: cur cells hash ≠ committed leaf"
            ));
        }
        let nxt_leaf = compute_leaf_hash(&cfg, nxt_pos, &nxt_op.cells);
        if nxt_leaf != nxt_op.merkle.leaf {
            return Err(format!(
                "query {k}: nxt cells hash ≠ committed leaf"
            ));
        }

        // 3c. Verify Merkle paths to trace_root.
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag) {
            return Err(format!("query {k}: cur trace Merkle path failed"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &nxt_op.merkle, &tag) {
            return Err(format!("query {k}: nxt trace Merkle path failed"));
        }

        // 3d. Skip constraint check at the last trace row.
        //
        // The merge functions (`deep_ali_merge_*`) gate constraints to
        // zero at `trace_row == n_trace - 1` because the
        // FRI/LDE wrap-around between row n-1 and row 0 isn't a real
        // AIR transition.
        let trace_row = pos / blowup;
        if trace_row >= n_trace - 1 {
            continue;
        }

        // 3e. Evaluate constraint formula at the queried trace cells
        //     and check `c_eval(x) · Z_H(x) = phi(x)`.
        //
        //     Soundness: at any queried position `x ∈ H_0` (the LDE
        //     domain), `c_eval(x) · Z_H(x) = Σ α_j · Φ_j(trace[x], x)`
        //     iff the constraint composition `phi` vanishes on H — i.e.
        //     all per-row AIR constraints are satisfied on the
        //     trace domain.  Each AIR's `fill_trace` is responsible
        //     for populating padding rows with constraint-satisfying
        //     values (gap #5b — fixed for use_hint 2026-05-09).
        let cvals = eval_per_row_fn(&cur_op.cells, &nxt_op.cells, trace_row);
        if cvals.len() != num_constraints {
            return Err(format!(
                "query {k}: eval_per_row returned {} ≠ {num_constraints} constraints",
                cvals.len()
            ));
        }
        let phi_at_pos: F = (0..num_constraints)
            .map(|j| comb_coeffs[j] * cvals[j])
            .sum();

        let pos_f = lde_omega_pow(pos, n0);
        let z_h = z_h_at(pos_f, n_trace);
        // c_eval_at_pos was extracted at loop top via
        // `extract_query_position_and_c_eval` (FRI or STIR aware).
        let lhs = c_eval_at_pos * Ext::from_fp(z_h);
        let rhs = Ext::from_fp(phi_at_pos);

        if lhs != rhs {
            return Err(format!(
                "query {k} (pos={pos}, row={trace_row}): constraint formula mismatch.\n  \
                 c_eval·Z_H = {lhs:?}\n  phi = {rhs:?}"
            ));
        }
    }

    Ok(())
}

/// Witness-binding prover for AIRs with **only local (per-row) constraints**
/// --- whose constraint evaluator is a function of `cur` and the row index
/// but does NOT read the next row `nxt`.  Identical to
/// [`prove_one_sub_air_with_trace`] except it omits the next-row trace
/// openings, halving the opening payload (and the binding memory) for very
/// wide local AIRs such as the single-row ECDSA-P256 verifier.
///
/// SOUNDNESS: the verifier's per-query check is
/// `c_eval(x)·Z_H(x) = Σ_j α_j Φ_j(cur(x))`; for a local AIR `Φ_j` does not
/// depend on `nxt`, so the next-row openings carry no soundness and dropping
/// them loses nothing.  The companion [`verify_one_sub_air_with_trace_local`]
/// takes a `(cur, row)` evaluator with **no `nxt` parameter**, so this
/// optimisation cannot be mis-applied to a transition AIR.
pub fn prove_one_sub_air_with_trace_local(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> SubAirProofWithTrace {
    let n0 = n_trace * blowup;
    let lde = crate::trace_import::lde_trace_columns(trace, n_trace, blowup)
        .expect("LDE construction");
    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);
    let aug_pi_hash = augment_pi_hash(&pi_hash, &trace_root, domain_sep);
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);
    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash);
    let fri_proof = deep_fri_prove::<Ext>(c_eval, domain, &params);

    let positions = extract_query_positions(&fri_proof)
        .expect("FRI/STIR proof has at least one query position");
    let width = lde.len();
    let mut openings_cur = Vec::with_capacity(positions.len());
    for &pos in &positions {
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
    }

    SubAirProofWithTrace {
        fri_proof_bytes: serialize_fri(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt: Vec::new(), // local AIR: no next-row openings needed
    }
}

/// Verifier for [`prove_one_sub_air_with_trace_local`].  The evaluator
/// signature `(cur, trace_row) -> Vec<F>` has no `nxt` parameter, so the
/// omission of next-row openings is sound by construction.
pub fn verify_one_sub_air_with_trace_local(
    proof: &SubAirProofWithTrace,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    eval_local_fn: impl Fn(&[F], usize) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash = augment_pi_hash(&pi_hash, &proof.trace_root, domain_sep);

    let fri_proof = deserialize_fri(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash);
    if !deep_fri_verify::<Ext>(&params, &fri_proof) {
        return Err("FRI verify rejected".into());
    }
    let positions = extract_query_positions(&fri_proof)?;
    let n_queries = positions.len();
    let m0 = params.schedule.first().copied().unwrap_or(2);

    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash, domain_sep);
    if comb_coeffs.len() != num_constraints {
        return Err(format!(
            "comb_coeffs length {} ≠ num_constraints {num_constraints}",
            comb_coeffs.len()
        ));
    }
    if proof.openings_cur.len() != n_queries {
        return Err(format!(
            "cur openings count {} ≠ {n_queries}", proof.openings_cur.len()
        ));
    }
    if !proof.openings_nxt.is_empty() {
        return Err("local verifier expects no next-row openings".into());
    }

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);

    for k in 0..n_queries {
        let (pos, c_eval_at_pos) = extract_query_position_and_c_eval(&fri_proof, k, n0, m0)?;
        let cur_op = &proof.openings_cur[k];
        if cur_op.cells.len() != width {
            return Err(format!("query {k}: cur cells len {} ≠ {width}", cur_op.cells.len()));
        }
        if cur_op.merkle.index != pos {
            return Err(format!("query {k}: cur Merkle index {} ≠ {pos}", cur_op.merkle.index));
        }
        let cur_leaf = compute_leaf_hash(&cfg, pos, &cur_op.cells);
        if cur_leaf != cur_op.merkle.leaf {
            return Err(format!("query {k}: cur cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag) {
            return Err(format!("query {k}: cur trace Merkle path failed"));
        }

        let trace_row = pos / blowup;
        if trace_row >= n_trace - 1 {
            continue;
        }
        let cvals = eval_local_fn(&cur_op.cells, trace_row);
        if cvals.len() != num_constraints {
            return Err(format!(
                "query {k}: eval_local returned {} ≠ {num_constraints}", cvals.len()
            ));
        }
        let phi_at_pos: F = (0..num_constraints).map(|j| comb_coeffs[j] * cvals[j]).sum();
        let pos_f = lde_omega_pow(pos, n0);
        let z_h = z_h_at(pos_f, n_trace);
        let lhs = c_eval_at_pos * Ext::from_fp(z_h);
        let rhs = Ext::from_fp(phi_at_pos);
        if lhs != rhs {
            return Err(format!(
                "query {k} (pos={pos}, row={trace_row}): constraint formula mismatch"
            ));
        }
    }

    Ok(())
}

// ─── Composition-mask (ZK) variant: `_g` prover/verifier ──────────────
//
// Implements the "composition mask" from the ZK-STARK confidentiality arc.
// On TOP of the coset-LDE trace mask (which already hides the trace-cell
// openings), a fresh uniform codeword `g` of the SAME degree bound as the
// composition quotient `c_eval` is committed, and the FRI low-degree test is
// run on the BLINDED composition
//
//     h = c_eval + β·g
//
// where `β` is an FS challenge derived AFTER both the trace_root and g_root are
// committed (so the prover cannot adapt either commitment to β). The verifier
// reconstructs `c_eval(x) = h(x) − β·g(x)` from the FRI's f0 opening `h(x)` and
// the authenticated `g(x)` opening, then runs the identical global-coset
// identity check `c_eval(x)·Z_H(x) = Σ cc_j·C_j(x)`.
//
// ENGINE DEVIATION (see module report): `deep_fri_prove`'s `f0` input is
// `Vec<F>` (base field; it lifts to `Ext` internally). An honest `h` must
// therefore be base-field, which forces `β ∈ F` and `g` a base-field codeword:
// an `Ext`-valued `β` or `g` would make `h = c_eval + β·g` extension-valued,
// which this FRI cannot commit, and would break the base-embedded per-query
// identity `c_eval·Z_H = Ext::from_fp(phi)`. We KEEP the full `E::DEGREE`-wide
// Ext leaf-commitment / `from_fp_components` reconstruction machinery for `g`
// exactly as specified (g is embedded via `Ext::from_fp`), so the commitment
// structure is faithful; only the field of `β`/`g` is base rather than ext.

/// Composition-mask proof bundle: everything in [`SubAirProofWithTrace`] PLUS
/// the committed mask root `g_root` and the per-query openings of `g`'s coset
/// codeword (one `E::DEGREE`-wide leaf per FRI query position).
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct SubAirProofWithTraceG {
    /// Serialized `DeepFriProof<Ext>` over the BLINDED composition `h = c_eval + β·g`.
    pub fri_proof_bytes: Vec<u8>,
    /// Merkle root over the (masked, coset) trace LDE rows.
    pub trace_root: [u8; HASH_BYTES],
    /// Trace cells + paths at queried positions (one per FRI query).
    pub openings_cur: Vec<TraceOpening>,
    /// Trace cells + paths at `(queried_pos + blowup) mod n0`.
    pub openings_nxt: Vec<TraceOpening>,
    /// Merkle root over the composition mask `g`'s coset codeword
    /// (leaf `i` = `E::DEGREE` fp-components of `g_coset[i]`).
    pub g_root: [u8; HASH_BYTES],
    /// `g`'s committed openings at the FRI query positions.
    pub g_openings: Vec<TraceOpening>,
}

/// Local splitmix64 (identical constants to `trace_import::splitmix64`), used to
/// draw the composition-mask coefficients. Kept local so this addition touches
/// no existing module.
#[inline]
fn splitmix64_g(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Bind BOTH `trace_root` and `g_root` into the FS challenge derivation (mirrors
/// [`augment_pi_hash`] but absorbs both commitments, so `β` and the combination
/// coefficients depend on the mask commitment too).
pub fn augment_pi_hash_g(
    pi_hash: &[u8; 32],
    trace_root: &[u8; HASH_BYTES],
    g_root: &[u8; HASH_BYTES],
    domain_sep: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"deep_ali/compose_masked/aug_pi_hash/v1");
    h.update(domain_sep);
    h.update(pi_hash);
    h.update(trace_root.as_ref());
    h.update(g_root.as_ref());
    h.finalize().into()
}

/// Derive the (base-field) mask-combination challenge `β` from `aug_pi_hash_g`.
/// Mirrors [`comb_coeffs_aug`]'s SHAKE→F pattern. `β` is guaranteed nonzero
/// (re-derived with a counter if a draw is zero). See the module ENGINE
/// DEVIATION note for why `β ∈ F` rather than `Ext`.
pub fn derive_beta_g(aug_pi_hash_g: &[u8; 32], domain_sep: &[u8]) -> F {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let mut ctr: u64 = 0;
    loop {
        let mut shake = sha3::Shake256::default();
        shake.update(b"deep_ali/compose_masked/beta/v1");
        shake.update(domain_sep);
        shake.update(aug_pi_hash_g);
        shake.update(&ctr.to_le_bytes());
        let mut reader = shake.finalize_xof();
        let mut buf = [0u8; 8];
        reader.read(&mut buf);
        let b = F::from(u64::from_le_bytes(buf));
        if !b.is_zero() {
            return b;
        }
        ctr += 1;
    }
}

/// Composition-mask coset prover. Signature mirrors
/// [`prove_one_sub_air_with_trace_zk_coset`] with an extra `g_seed: u64`.
///
/// Steps (see module note): build+commit the masked coset trace → `trace_root`;
/// build+commit the mask `g` → `g_root`; `aug_pi_hash_g` binds BOTH roots;
/// derive `β` and `comb_coeffs` from it; `c_eval = c_eval_fn(..)`;
/// `h = c_eval + β·g`; run FRI on `h`; open trace cur/nxt and `g` at every query.
#[allow(clippy::too_many_arguments)]
pub fn prove_one_sub_air_with_trace_zk_coset_g(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    mask_cols: &[usize],
    mask_deg: usize,
    seed: u64,
    coset_offset: F,
    g_seed: u64,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> SubAirProofWithTraceG {
    let n0 = n_trace * blowup;

    // (a) masked coset trace LDE + commit.
    let lde = crate::trace_import::lde_trace_columns_masked_coset(
        trace, n_trace, blowup, mask_cols, mask_deg, seed, coset_offset,
    )
    .expect("masked coset LDE construction");
    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);

    // ORDERING NOTE (engine deviation): `c_eval_fn` is `FnOnce` (one call only)
    // and `comb_coeffs`/`β` MUST bind `g_root` (step e), so `g` must be committed
    // BEFORE `c_eval` is computed. We therefore cannot learn `g`'s degree bound
    // `D` by coset-ifft of `c_eval` as the spec's step 2 describes; instead we
    // take `D` from the AIR's quotient degree bound, which is independent of
    // `comb_coeffs`. For the global-coset conservation AIR (max constraint
    // degree 2) `deep_ali_merge_global_coset` sets quotient_degree_bound =
    // 2·n_trace − n_trace = n_trace, so `g` (degree < n_trace) matches `c_eval`'s
    // degree bound and `h = c_eval + β·g` stays within the FRI low-degree bound.
    let deg_bound_hint = n_trace;

    // Build g coefficients (seed-only) with support = deg_bound_hint, commit it.
    let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n0)
        .expect("power-of-two LDE domain")
        .get_coset(coset_offset)
        .expect("LDE coset");
    let mut g_coeffs = vec![F::zero(); n0];
    let mut st = g_seed ^ 0xC0FF_EE15_600D_1234u64;
    for i in 0..deg_bound_hint.min(n0) {
        g_coeffs[i] = F::from(splitmix64_g(&mut st));
    }
    let g_coset = coset.fft(&g_coeffs);
    let deg = <Ext as TowerField>::DEGREE;
    let g_cfg = trace_tree_cfg(n0);
    let g_tag = trace_tree_tag(n0, deg, domain_sep);
    let mut g_tree = MerkleTreeChannel::new(g_cfg, g_tag);
    for i in 0..n0 {
        let leaf = Ext::from_fp(g_coset[i]).to_fp_components();
        g_tree.push_leaf(&leaf);
    }
    let g_root = g_tree.finalize();

    // (c) aug_pi_hash_g binds both roots; (d) β nonzero; comb_coeffs bind g_root.
    let aug_pi_hash_g = augment_pi_hash_g(&pi_hash, &trace_root, &g_root, domain_sep);
    let beta = derive_beta_g(&aug_pi_hash_g, domain_sep);
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash_g, domain_sep);

    // (e) c_eval over the masked coset LDE; (f) h = c_eval + β·g; (g) FRI on h.
    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    debug_assert_eq!(c_eval.len(), n0);
    let h: Vec<F> = c_eval
        .iter()
        .zip(g_coset.iter())
        .map(|(&c, &g)| c + beta * g)
        .collect();
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash_g);
    let fri_proof = deep_fri_prove::<Ext>(h, domain, &params);

    // (h) openings: trace cur/nxt + g at every query position.
    let positions = extract_query_positions(&fri_proof)
        .expect("FRI/STIR proof has at least one query position");
    let n_queries = positions.len();
    let mut openings_cur = Vec::with_capacity(n_queries);
    let mut openings_nxt = Vec::with_capacity(n_queries);
    let mut g_openings = Vec::with_capacity(n_queries);
    let width = lde.len();
    for &pos in &positions {
        let nxt_pos = (pos + blowup) % n0;
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        let nxt_cells: Vec<F> = (0..width).map(|c| lde[c][nxt_pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
        openings_nxt.push(TraceOpening { cells: nxt_cells, merkle: tree.open(nxt_pos) });
        g_openings.push(TraceOpening {
            cells: Ext::from_fp(g_coset[pos]).to_fp_components(),
            merkle: g_tree.open(pos),
        });
    }

    SubAirProofWithTraceG {
        fri_proof_bytes: serialize_fri(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt,
        g_root,
        g_openings,
    }
}

/// Composition-mask coset verifier — mirror of
/// [`verify_one_sub_air_with_trace_global_coset`] with mask reconstruction.
///
/// `aug_pi_hash_g` is recomputed from `proof.trace_root` and `proof.g_root`; `β`
/// and `comb_coeffs` are derived from it identically; FRI params too. The FRI
/// low-degree test runs on `h`. For each query the verifier authenticates the
/// trace cur/nxt openings AND the `g` opening (width `E::DEGREE`), reconstructs
/// `c_eval(x) = h(x) − β·g(x)`, and checks the global-coset identity
/// `c_eval(x)·Z_H(x) = Σ cc_j·C_j(x)` at `x = coset_offset·ω^pos`.
#[allow(clippy::too_many_arguments)]
pub fn verify_one_sub_air_with_trace_global_coset_g(
    proof: &SubAirProofWithTraceG,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    coset_offset: F,
    eval_global: impl Fn(&[F], &[F]) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash_g = augment_pi_hash_g(&pi_hash, &proof.trace_root, &proof.g_root, domain_sep);

    let fri_proof = deserialize_fri(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash_g);
    if !deep_fri_verify::<Ext>(&params, &fri_proof) {
        return Err("FRI verify rejected".into());
    }

    let positions = extract_query_positions(&fri_proof)?;
    let n_queries = positions.len();
    let m0 = params.schedule.first().copied().unwrap_or(2);

    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash_g, domain_sep);
    if comb_coeffs.len() != num_constraints {
        return Err(format!(
            "comb_coeffs length {} ≠ num_constraints {num_constraints}",
            comb_coeffs.len()
        ));
    }
    if proof.openings_cur.len() != n_queries
        || proof.openings_nxt.len() != n_queries
        || proof.g_openings.len() != n_queries
    {
        return Err(format!(
            "openings count mismatch: cur={} nxt={} g={} expected={n_queries}",
            proof.openings_cur.len(),
            proof.openings_nxt.len(),
            proof.g_openings.len()
        ));
    }

    let beta = derive_beta_g(&aug_pi_hash_g, domain_sep);
    let beta_ext = Ext::from_fp(beta);

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);
    let deg = <Ext as TowerField>::DEGREE;
    let g_cfg = trace_tree_cfg(n0);
    let g_tag = trace_tree_tag(n0, deg, domain_sep);

    for k in 0..n_queries {
        // h(x) = FRI f0 opening at the query position (extract_query_position_and_c_eval
        // returns the f0 value, which here is the BLINDED composition h).
        let (pos, h_at_pos) = extract_query_position_and_c_eval(&fri_proof, k, n0, m0)?;
        debug_assert_eq!(pos, positions[k]);
        let nxt_pos = (pos + blowup) % n0;

        let cur_op = &proof.openings_cur[k];
        let nxt_op = &proof.openings_nxt[k];
        if cur_op.cells.len() != width || nxt_op.cells.len() != width {
            return Err(format!(
                "query {k}: cells len mismatch (cur={}, nxt={}, expected={width})",
                cur_op.cells.len(),
                nxt_op.cells.len()
            ));
        }
        if cur_op.merkle.index != pos {
            return Err(format!("query {k}: cur Merkle index {} ≠ FRI position {pos}", cur_op.merkle.index));
        }
        if nxt_op.merkle.index != nxt_pos {
            return Err(format!("query {k}: nxt Merkle index {} ≠ expected {nxt_pos}", nxt_op.merkle.index));
        }
        if compute_leaf_hash(&cfg, pos, &cur_op.cells) != cur_op.merkle.leaf {
            return Err(format!("query {k}: cur cells hash ≠ committed leaf"));
        }
        if compute_leaf_hash(&cfg, nxt_pos, &nxt_op.cells) != nxt_op.merkle.leaf {
            return Err(format!("query {k}: nxt cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag) {
            return Err(format!("query {k}: cur trace Merkle path failed"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &nxt_op.merkle, &tag) {
            return Err(format!("query {k}: nxt trace Merkle path failed"));
        }

        // g opening at pos: authenticate against g_root (width = E::DEGREE).
        let g_op = &proof.g_openings[k];
        if g_op.merkle.index != pos {
            return Err(format!("query {k}: g Merkle index {} ≠ FRI position {pos}", g_op.merkle.index));
        }
        if g_op.cells.len() != deg {
            return Err(format!("query {k}: g cells len {} ≠ E::DEGREE {deg}", g_op.cells.len()));
        }
        if compute_leaf_hash(&g_cfg, pos, &g_op.cells) != g_op.merkle.leaf {
            return Err(format!("query {k}: g cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&g_cfg, proof.g_root, &g_op.merkle, &g_tag) {
            return Err(format!("query {k}: g Merkle path failed"));
        }
        let g_at_pos = Ext::from_fp_components(&g_op.cells)
            .ok_or_else(|| format!("query {k}: g from_fp_components failed"))?;

        // Reconstruct the unblinded composition: c_eval(x) = h(x) − β·g(x).
        let c_eval_at_pos = h_at_pos - beta_ext * g_at_pos;

        // Global constraint at every query (no last-row skip).
        let cvals = eval_global(&cur_op.cells, &nxt_op.cells);
        if cvals.len() != num_constraints {
            return Err(format!(
                "query {k}: eval_global returned {} ≠ {num_constraints} constraints",
                cvals.len()
            ));
        }
        let phi_at_pos: F = (0..num_constraints).map(|j| comb_coeffs[j] * cvals[j]).sum();

        let pos_f = coset_offset * lde_omega_pow(pos, n0);
        let z_h = z_h_at(pos_f, n_trace);
        let lhs = c_eval_at_pos * Ext::from_fp(z_h);
        let rhs = Ext::from_fp(phi_at_pos);
        if lhs != rhs {
            return Err(format!(
                "query {k} (pos={pos}): composition-mask global constraint mismatch (coset).\n  (h−β·g)·Z_H = {lhs:?}\n  phi = {rhs:?}"
            ));
        }
    }

    Ok(())
}

/// Serialize a [`SubAirProofWithTraceG`] (compressed).
pub fn serialize_proof_g(proof: &SubAirProofWithTraceG) -> Vec<u8> {
    let mut buf = Vec::new();
    proof.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize");
    buf
}

/// Deserialize a [`SubAirProofWithTraceG`].
pub fn deserialize_proof_g(bytes: &[u8]) -> Result<SubAirProofWithTraceG, String> {
    SubAirProofWithTraceG::deserialize_with_mode(bytes, Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize sub-air proof (g): {e:?}"))
}

/// Extract the FRI f0 opened values (the BLINDED composition `h` at each query
/// position) from a [`SubAirProofWithTraceG`]. Used by the hiding gate to check
/// the FRI-opened values are seed-dependent and reveal no raw amount.
pub fn g_proof_f0_openings(
    proof: &SubAirProofWithTraceG,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<Vec<Ext>, String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash_g = augment_pi_hash_g(&pi_hash, &proof.trace_root, &proof.g_root, domain_sep);
    let fri_proof = deserialize_fri(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash_g);
    let m0 = params.schedule.first().copied().unwrap_or(2);
    let positions = extract_query_positions(&fri_proof)?;
    let mut out = Vec::with_capacity(positions.len());
    for k in 0..positions.len() {
        let (_pos, v) = extract_query_position_and_c_eval(&fri_proof, k, n0, m0)?;
        out.push(v);
    }
    Ok(out)
}

// ─── EXTENSION-FIELD composition-mask (ZK) variant: `_g_ext` ──────────
//
// Closes the batching-soundness margin left open by the base `_g` path. There,
// `deep_fri_prove` took `f0: Vec<F>`, so `h = c_eval + β·g` had to be
// base-field, forcing `β ∈ F` and a base-field `g` — the batching challenge
// lived in |F| ≈ 2^64, giving only ~64-bit batching soundness. Here the Ext-f0
// FRI (`deep_fri_prove_ext`) commits and low-degree-tests `h` over the EXTENSION
// field directly, so:
//   * `g` is a GENUINELY Ext-valued codeword (degree < n_trace, assembled from
//     E::DEGREE independent base coset-FFTs — a true Ext polynomial's coset
//     evaluations), and
//   * `β ∈ Ext` (|Ext| = |F|^E::DEGREE ≈ 2^{64·DEGREE}; for the sextic `Ext`,
//     ≈ 2^384), bound via `aug_pi_hash_g` AFTER both `trace_root` and `g_root`.
// `h = Ext::from_fp(c_eval) + β·g` is the FRI f0 and is committed/opened entirely
// over Ext (E::DEGREE-wide leaves); the Ext f0 is NEVER reduced back to base.

use crate::fri_sound::{
    deep_fri_prove_ext, deep_fri_verify_ext, extract_query_f0_ext,
    extract_query_positions_ext, DeepFriProofExt,
};
use crate::fri_sound::{
    deep_fri_prove_stir_ext, deep_fri_verify_stir_ext, extract_query_f0_stir_ext,
    extract_query_positions_stir_ext, DeepFriProofStirExt,
};

/// Ext-f0 composition-mask proof bundle. Same shape as [`SubAirProofWithTraceG`]
/// but the FRI proof is a `DeepFriProofExt<Ext>` (Ext f0 = `h`), and `g_openings`
/// authenticate the genuinely-Ext mask codeword `g` (E::DEGREE-wide leaves).
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct SubAirProofWithTraceGExt {
    /// Serialized `DeepFriProofExt<Ext>` over the Ext-valued blinded composition.
    pub fri_proof_bytes: Vec<u8>,
    /// Merkle root over the (masked, coset) trace LDE rows.
    pub trace_root: [u8; HASH_BYTES],
    /// Trace cells + paths at queried positions (one per FRI query).
    pub openings_cur: Vec<TraceOpening>,
    /// Trace cells + paths at `(queried_pos + blowup) mod n0`.
    pub openings_nxt: Vec<TraceOpening>,
    /// Merkle root over the Ext mask `g`'s coset codeword.
    pub g_root: [u8; HASH_BYTES],
    /// `g`'s committed openings at the FRI query positions (E::DEGREE cells each).
    pub g_openings: Vec<TraceOpening>,
}

fn serialize_fri_ext(proof: &DeepFriProofExt<Ext>) -> Vec<u8> {
    let mut buf = Vec::new();
    proof.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize FRI-ext");
    buf
}

fn deserialize_fri_ext(bytes: &[u8]) -> Result<DeepFriProofExt<Ext>, String> {
    DeepFriProofExt::<Ext>::deserialize_with_mode(bytes, Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize FRI-ext: {e:?}"))
}

/// Serialize a [`SubAirProofWithTraceGExt`] (compressed).
pub fn serialize_proof_g_ext(proof: &SubAirProofWithTraceGExt) -> Vec<u8> {
    let mut buf = Vec::new();
    proof.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize");
    buf
}

/// Deserialize a [`SubAirProofWithTraceGExt`].
pub fn deserialize_proof_g_ext(bytes: &[u8]) -> Result<SubAirProofWithTraceGExt, String> {
    SubAirProofWithTraceGExt::deserialize_with_mode(bytes, Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize sub-air proof (g-ext): {e:?}"))
}

/// Derive a nonzero EXTENSION-field mask-combination challenge `β ∈ Ext` from
/// `aug_pi_hash_g`. Mirrors [`derive_beta_g`]'s SHAKE pattern but squeezes
/// `E::DEGREE` base components and assembles an Ext element (re-derived with a
/// counter if the draw is zero or non-assemblable).
pub fn derive_beta_g_ext(aug_pi_hash_g: &[u8; 32], domain_sep: &[u8]) -> Ext {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let deg = <Ext as TowerField>::DEGREE;
    let mut ctr: u64 = 0;
    loop {
        let mut shake = sha3::Shake256::default();
        shake.update(b"deep_ali/compose_masked_ext/beta/v1");
        shake.update(domain_sep);
        shake.update(aug_pi_hash_g);
        shake.update(&ctr.to_le_bytes());
        let mut reader = shake.finalize_xof();
        let mut comps = Vec::with_capacity(deg);
        for _ in 0..deg {
            let mut buf = [0u8; 8];
            reader.read(&mut buf);
            comps.push(F::from(u64::from_le_bytes(buf)));
        }
        if let Some(b) = Ext::from_fp_components(&comps) {
            if b != <Ext as ark_ff::Zero>::zero() {
                return b;
            }
        }
        ctr += 1;
    }
}

/// Extension-field composition-mask coset prover. Mirrors
/// [`prove_one_sub_air_with_trace_zk_coset_g`] with `β ∈ Ext`, an Ext-valued mask
/// `g`, and the Ext-f0 FRI.
#[allow(clippy::too_many_arguments)]
pub fn prove_one_sub_air_with_trace_zk_coset_g_ext(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    mask_cols: &[usize],
    mask_deg: usize,
    seed: u64,
    coset_offset: F,
    g_seed: u64,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> SubAirProofWithTraceGExt {
    let n0 = n_trace * blowup;

    // (a) masked coset trace LDE + commit (identical to the base `_g` path).
    let lde = crate::trace_import::lde_trace_columns_masked_coset(
        trace, n_trace, blowup, mask_cols, mask_deg, seed, coset_offset,
    )
    .expect("masked coset LDE construction");
    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);

    // Degree bound for `g` matches `c_eval`'s quotient-degree bound (see the base
    // `_g` ORDERING NOTE). Same hint, so `h = c_eval + β·g` stays within bound.
    let deg_bound_hint = n_trace;

    // (b) Build a GENUINELY EXT-VALUED mask codeword `g` of degree < n_trace on
    //     the coset: draw E::DEGREE independent base-field coefficient vectors,
    //     coset-FFT each, then assemble Ext coset evaluations component-wise.
    //     Because the coset FFT is F-linear and Ext ≅ F^DEGREE as an F-vector
    //     space, g_coset[i] = coset-eval at x_i of a TRUE Ext polynomial of
    //     degree < n_trace. (NOT a base-field g lifted into Ext.)
    let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n0)
        .expect("power-of-two LDE domain")
        .get_coset(coset_offset)
        .expect("LDE coset");
    let deg = <Ext as TowerField>::DEGREE;
    let mut st = g_seed ^ 0xC0FF_EE15_600D_1234u64;
    let mut comp_evals: Vec<Vec<F>> = Vec::with_capacity(deg);
    for _d in 0..deg {
        let mut g_coeffs = vec![F::zero(); n0];
        for i in 0..deg_bound_hint.min(n0) {
            g_coeffs[i] = F::from(splitmix64_g(&mut st));
        }
        comp_evals.push(coset.fft(&g_coeffs));
    }
    let mut g_coset: Vec<Ext> = Vec::with_capacity(n0);
    for i in 0..n0 {
        let comps: Vec<F> = (0..deg).map(|d| comp_evals[d][i]).collect();
        g_coset.push(
            Ext::from_fp_components(&comps).expect("g Ext component assembly"),
        );
    }

    // commit g (Ext leaves = E::DEGREE fp-components of each g_coset value).
    let g_cfg = trace_tree_cfg(n0);
    let g_tag = trace_tree_tag(n0, deg, domain_sep);
    let mut g_tree = MerkleTreeChannel::new(g_cfg, g_tag);
    for i in 0..n0 {
        g_tree.push_leaf(&g_coset[i].to_fp_components());
    }
    let g_root = g_tree.finalize();

    // (c) aug_pi_hash_g binds BOTH roots; (d) β ∈ Ext nonzero; comb_coeffs bind g_root.
    let aug_pi_hash_g = augment_pi_hash_g(&pi_hash, &trace_root, &g_root, domain_sep);
    let beta: Ext = derive_beta_g_ext(&aug_pi_hash_g, domain_sep);
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash_g, domain_sep);

    // (e) c_eval over masked coset LDE; (f) h = Ext(c_eval) + β·g (Ext-valued);
    //     (g) Ext-f0 FRI low-degree-tests `h` over the extension field.
    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    debug_assert_eq!(c_eval.len(), n0);
    let h_ext: Vec<Ext> = c_eval
        .iter()
        .zip(g_coset.iter())
        .map(|(&c, &g)| Ext::from_fp(c) + beta * g)
        .collect();
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash_g);
    let fri_proof = deep_fri_prove_ext::<Ext>(h_ext, domain, &params);

    // (h) openings: trace cur/nxt + g at every FRI query position.
    let positions = extract_query_positions_ext(&fri_proof)
        .expect("FRI-ext proof has at least one query position");
    let n_queries = positions.len();
    let mut openings_cur = Vec::with_capacity(n_queries);
    let mut openings_nxt = Vec::with_capacity(n_queries);
    let mut g_openings = Vec::with_capacity(n_queries);
    let width = lde.len();
    for &pos in &positions {
        let nxt_pos = (pos + blowup) % n0;
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        let nxt_cells: Vec<F> = (0..width).map(|c| lde[c][nxt_pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
        openings_nxt.push(TraceOpening { cells: nxt_cells, merkle: tree.open(nxt_pos) });
        g_openings.push(TraceOpening {
            cells: g_coset[pos].to_fp_components(),
            merkle: g_tree.open(pos),
        });
    }

    SubAirProofWithTraceGExt {
        fri_proof_bytes: serialize_fri_ext(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt,
        g_root,
        g_openings,
    }
}

/// Extension-field composition-mask coset verifier — mirror of
/// [`verify_one_sub_air_with_trace_global_coset_g`] with `β ∈ Ext` and Ext-f0 FRI.
/// Reconstructs `c_eval(x) = h(x) − β·g(x)` with `h(x): Ext` taken from the Ext-f0
/// opening and `g(x): Ext` from the authenticated E::DEGREE-wide `g` opening.
#[allow(clippy::too_many_arguments)]
pub fn verify_one_sub_air_with_trace_global_coset_g_ext(
    proof: &SubAirProofWithTraceGExt,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    coset_offset: F,
    eval_global: impl Fn(&[F], &[F]) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash_g = augment_pi_hash_g(&pi_hash, &proof.trace_root, &proof.g_root, domain_sep);

    let fri_proof = deserialize_fri_ext(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash_g);
    if !deep_fri_verify_ext::<Ext>(&params, &fri_proof) {
        return Err("FRI-ext verify rejected".into());
    }

    let positions = extract_query_positions_ext(&fri_proof)?;
    let n_queries = positions.len();

    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash_g, domain_sep);
    if comb_coeffs.len() != num_constraints {
        return Err(format!(
            "comb_coeffs length {} ≠ num_constraints {num_constraints}",
            comb_coeffs.len()
        ));
    }
    if proof.openings_cur.len() != n_queries
        || proof.openings_nxt.len() != n_queries
        || proof.g_openings.len() != n_queries
    {
        return Err(format!(
            "openings count mismatch: cur={} nxt={} g={} expected={n_queries}",
            proof.openings_cur.len(),
            proof.openings_nxt.len(),
            proof.g_openings.len()
        ));
    }

    let beta: Ext = derive_beta_g_ext(&aug_pi_hash_g, domain_sep);

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);
    let deg = <Ext as TowerField>::DEGREE;
    let g_cfg = trace_tree_cfg(n0);
    let g_tag = trace_tree_tag(n0, deg, domain_sep);

    for k in 0..n_queries {
        // h(x) = the genuinely-Ext FRI f0 opening at this query position.
        let (pos, h_at_pos) = extract_query_f0_ext(&fri_proof, k)?;
        debug_assert_eq!(pos, positions[k]);
        let nxt_pos = (pos + blowup) % n0;

        let cur_op = &proof.openings_cur[k];
        let nxt_op = &proof.openings_nxt[k];
        if cur_op.cells.len() != width || nxt_op.cells.len() != width {
            return Err(format!(
                "query {k}: cells len mismatch (cur={}, nxt={}, expected={width})",
                cur_op.cells.len(),
                nxt_op.cells.len()
            ));
        }
        if cur_op.merkle.index != pos {
            return Err(format!("query {k}: cur Merkle index {} ≠ FRI position {pos}", cur_op.merkle.index));
        }
        if nxt_op.merkle.index != nxt_pos {
            return Err(format!("query {k}: nxt Merkle index {} ≠ expected {nxt_pos}", nxt_op.merkle.index));
        }
        if compute_leaf_hash(&cfg, pos, &cur_op.cells) != cur_op.merkle.leaf {
            return Err(format!("query {k}: cur cells hash ≠ committed leaf"));
        }
        if compute_leaf_hash(&cfg, nxt_pos, &nxt_op.cells) != nxt_op.merkle.leaf {
            return Err(format!("query {k}: nxt cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag) {
            return Err(format!("query {k}: cur trace Merkle path failed"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &nxt_op.merkle, &tag) {
            return Err(format!("query {k}: nxt trace Merkle path failed"));
        }

        // g opening at pos: authenticate against g_root (width = E::DEGREE).
        let g_op = &proof.g_openings[k];
        if g_op.merkle.index != pos {
            return Err(format!("query {k}: g Merkle index {} ≠ FRI position {pos}", g_op.merkle.index));
        }
        if g_op.cells.len() != deg {
            return Err(format!("query {k}: g cells len {} ≠ E::DEGREE {deg}", g_op.cells.len()));
        }
        if compute_leaf_hash(&g_cfg, pos, &g_op.cells) != g_op.merkle.leaf {
            return Err(format!("query {k}: g cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&g_cfg, proof.g_root, &g_op.merkle, &g_tag) {
            return Err(format!("query {k}: g Merkle path failed"));
        }
        let g_at_pos = Ext::from_fp_components(&g_op.cells)
            .ok_or_else(|| format!("query {k}: g from_fp_components failed"))?;

        // Reconstruct the unblinded composition over Ext: c_eval(x) = h(x) − β·g(x).
        let c_eval_at_pos = h_at_pos - beta * g_at_pos;

        let cvals = eval_global(&cur_op.cells, &nxt_op.cells);
        if cvals.len() != num_constraints {
            return Err(format!(
                "query {k}: eval_global returned {} ≠ {num_constraints} constraints",
                cvals.len()
            ));
        }
        let phi_at_pos: F = (0..num_constraints).map(|j| comb_coeffs[j] * cvals[j]).sum();

        let pos_f = coset_offset * lde_omega_pow(pos, n0);
        let z_h = z_h_at(pos_f, n_trace);
        let lhs = c_eval_at_pos * Ext::from_fp(z_h);
        let rhs = Ext::from_fp(phi_at_pos);
        if lhs != rhs {
            return Err(format!(
                "query {k} (pos={pos}): Ext composition-mask global constraint mismatch (coset).\n  (h−β·g)·Z_H = {lhs:?}\n  phi = {rhs:?}"
            ));
        }
    }

    Ok(())
}

/// Extract the Ext-f0 opened values (`h` at each query position) from a
/// [`SubAirProofWithTraceGExt`]. Used by the hiding gate to confirm the FRI f0
/// values are seed-dependent and reveal no raw amount.
pub fn g_proof_f0_openings_ext(
    proof: &SubAirProofWithTraceGExt,
    _n_trace: usize,
    _blowup: usize,
    _pi_hash: [u8; 32],
    _domain_sep: &[u8],
) -> Result<Vec<Ext>, String> {
    let fri_proof = deserialize_fri_ext(&proof.fri_proof_bytes)?;
    let positions = extract_query_positions_ext(&fri_proof)?;
    let mut out = Vec::with_capacity(positions.len());
    for k in 0..positions.len() {
        let (_pos, v) = extract_query_f0_ext(&fri_proof, k)?;
        out.push(v);
    }
    Ok(out)
}

// ─── STIR EXTENSION-FIELD composition-mask (ZK) variant: `_g_stir_ext` ─────
//
// Identical to the `_g_ext` path EXCEPT the Ext-f0 low-degree test is STIR's
// SOUND fiber-opening proximity check rather than the classic chained
// single-point DEEP check. The classic (`deep_fri_verify_ext`) path opens ONE
// point per layer and never recomputes `Fold_α(f_ℓ)` over the full coset fiber,
// so the per-layer fold is not re-executed; STIR opens the whole m-element fiber
// and recomputes `interpolate_coset_ext` + the α-fold at every layer — the sound
// LDT. Here the batched codeword `h = Ext::from_fp(c_eval) + β·g` (β ∈ Ext, `g`
// a genuinely-Ext mask) is committed/opened/interpolated/folded entirely over
// Ext via the `*_stir_ext` FRI; the f0/fiber values are NEVER reduced to base.

/// STIR Ext-f0 composition-mask proof bundle. Same shape as
/// [`SubAirProofWithTraceGExt`] but the FRI proof is a `DeepFriProofStirExt<Ext>`.
#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct SubAirProofWithTraceGStirExt {
    /// Serialized `DeepFriProofStirExt<Ext>` over the Ext-valued blinded composition.
    pub fri_proof_bytes: Vec<u8>,
    /// Merkle root over the (masked, coset) trace LDE rows.
    pub trace_root: [u8; HASH_BYTES],
    /// Trace cells + paths at queried positions (one per STIR proximity query).
    pub openings_cur: Vec<TraceOpening>,
    /// Trace cells + paths at `(queried_pos + blowup) mod n0`.
    pub openings_nxt: Vec<TraceOpening>,
    /// Merkle root over the Ext mask `g`'s coset codeword.
    pub g_root: [u8; HASH_BYTES],
    /// `g`'s committed openings at the STIR query positions (E::DEGREE cells each).
    pub g_openings: Vec<TraceOpening>,
}

fn serialize_fri_stir_ext(proof: &DeepFriProofStirExt<Ext>) -> Vec<u8> {
    let mut buf = Vec::new();
    proof.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize FRI-stir-ext");
    buf
}

fn deserialize_fri_stir_ext(bytes: &[u8]) -> Result<DeepFriProofStirExt<Ext>, String> {
    DeepFriProofStirExt::<Ext>::deserialize_with_mode(bytes, Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize FRI-stir-ext: {e:?}"))
}

/// Serialize a [`SubAirProofWithTraceGStirExt`] (compressed).
pub fn serialize_proof_g_stir_ext(proof: &SubAirProofWithTraceGStirExt) -> Vec<u8> {
    let mut buf = Vec::new();
    proof.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize");
    buf
}

/// Deserialize a [`SubAirProofWithTraceGStirExt`].
pub fn deserialize_proof_g_stir_ext(bytes: &[u8]) -> Result<SubAirProofWithTraceGStirExt, String> {
    SubAirProofWithTraceGStirExt::deserialize_with_mode(bytes, Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize sub-air proof (g-stir-ext): {e:?}"))
}

/// STIR Ext-f0 composition-mask coset prover. Identical to
/// [`prove_one_sub_air_with_trace_zk_coset_g_ext`] except the Ext-f0 FRI is STIR
/// (`deep_fri_prove_stir_ext`); `fri_params_fn` must return `stir = true` params.
#[allow(clippy::too_many_arguments)]
pub fn prove_one_sub_air_with_trace_zk_coset_g_stir_ext(
    trace: &[Vec<F>],
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    num_constraints: usize,
    mask_cols: &[usize],
    mask_deg: usize,
    seed: u64,
    coset_offset: F,
    g_seed: u64,
    c_eval_fn: impl FnOnce(&[Vec<F>], usize, usize, &[F]) -> Vec<F>,
    fri_params_fn: impl FnOnce(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> SubAirProofWithTraceGStirExt {
    let n0 = n_trace * blowup;

    // (a) masked coset trace LDE + commit.
    let lde = crate::trace_import::lde_trace_columns_masked_coset(
        trace, n_trace, blowup, mask_cols, mask_deg, seed, coset_offset,
    )
    .expect("masked coset LDE construction");
    let (trace_root, tree) = commit_trace_lde(&lde, domain_sep);

    let deg_bound_hint = n_trace;

    // (b) GENUINELY EXT-VALUED mask codeword `g` (same construction as `_g_ext`).
    let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n0)
        .expect("power-of-two LDE domain")
        .get_coset(coset_offset)
        .expect("LDE coset");
    let deg = <Ext as TowerField>::DEGREE;
    let mut st = g_seed ^ 0xC0FF_EE15_600D_1234u64;
    let mut comp_evals: Vec<Vec<F>> = Vec::with_capacity(deg);
    for _d in 0..deg {
        let mut g_coeffs = vec![F::zero(); n0];
        for i in 0..deg_bound_hint.min(n0) {
            g_coeffs[i] = F::from(splitmix64_g(&mut st));
        }
        comp_evals.push(coset.fft(&g_coeffs));
    }
    let mut g_coset: Vec<Ext> = Vec::with_capacity(n0);
    for i in 0..n0 {
        let comps: Vec<F> = (0..deg).map(|d| comp_evals[d][i]).collect();
        g_coset.push(Ext::from_fp_components(&comps).expect("g Ext component assembly"));
    }

    // commit g (Ext leaves = E::DEGREE fp-components of each g_coset value).
    let g_cfg = trace_tree_cfg(n0);
    let g_tag = trace_tree_tag(n0, deg, domain_sep);
    let mut g_tree = MerkleTreeChannel::new(g_cfg, g_tag);
    for i in 0..n0 {
        g_tree.push_leaf(&g_coset[i].to_fp_components());
    }
    let g_root = g_tree.finalize();

    // (c) aug_pi_hash_g binds BOTH roots; (d) β ∈ Ext nonzero; comb_coeffs bind g_root.
    let aug_pi_hash_g = augment_pi_hash_g(&pi_hash, &trace_root, &g_root, domain_sep);
    let beta: Ext = derive_beta_g_ext(&aug_pi_hash_g, domain_sep);
    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash_g, domain_sep);

    // (e) c_eval; (f) h = Ext(c_eval) + β·g; (g) STIR Ext-f0 FRI low-degree-tests `h`.
    let c_eval = c_eval_fn(&lde, n_trace, blowup, &comb_coeffs);
    debug_assert_eq!(c_eval.len(), n0);
    let h_ext: Vec<Ext> = c_eval
        .iter()
        .zip(g_coset.iter())
        .map(|(&c, &g)| Ext::from_fp(c) + beta * g)
        .collect();
    let domain = FriDomain::new_radix2(n0);
    let params = fri_params_fn(n0, aug_pi_hash_g);
    assert!(params.stir, "prove_..._g_stir_ext: fri_params_fn must set stir = true");
    let fri_proof = deep_fri_prove_stir_ext::<Ext>(h_ext, domain, &params);

    // (h) openings: trace cur/nxt + g at every STIR query position.
    let positions = extract_query_positions_stir_ext(&fri_proof)
        .expect("STIR Ext-f0 proof has at least one query position");
    let n_queries = positions.len();
    let mut openings_cur = Vec::with_capacity(n_queries);
    let mut openings_nxt = Vec::with_capacity(n_queries);
    let mut g_openings = Vec::with_capacity(n_queries);
    let width = lde.len();
    for &pos in &positions {
        let nxt_pos = (pos + blowup) % n0;
        let cur_cells: Vec<F> = (0..width).map(|c| lde[c][pos]).collect();
        let nxt_cells: Vec<F> = (0..width).map(|c| lde[c][nxt_pos]).collect();
        openings_cur.push(TraceOpening { cells: cur_cells, merkle: tree.open(pos) });
        openings_nxt.push(TraceOpening { cells: nxt_cells, merkle: tree.open(nxt_pos) });
        g_openings.push(TraceOpening {
            cells: g_coset[pos].to_fp_components(),
            merkle: g_tree.open(pos),
        });
    }

    SubAirProofWithTraceGStirExt {
        fri_proof_bytes: serialize_fri_stir_ext(&fri_proof),
        trace_root,
        openings_cur,
        openings_nxt,
        g_root,
        g_openings,
    }
}

/// STIR Ext-f0 composition-mask coset verifier. Mirror of
/// [`verify_one_sub_air_with_trace_global_coset_g_ext`] with the STIR Ext-f0 FRI.
#[allow(clippy::too_many_arguments)]
pub fn verify_one_sub_air_with_trace_global_coset_g_stir_ext(
    proof: &SubAirProofWithTraceGStirExt,
    n_trace: usize,
    blowup: usize,
    pi_hash: [u8; 32],
    domain_sep: &[u8],
    width: usize,
    num_constraints: usize,
    coset_offset: F,
    eval_global: impl Fn(&[F], &[F]) -> Vec<F>,
    fri_params_fn: impl Fn(usize, [u8; 32]) -> crate::fri_sound::DeepFriParams,
) -> Result<(), String> {
    let n0 = n_trace * blowup;
    let aug_pi_hash_g = augment_pi_hash_g(&pi_hash, &proof.trace_root, &proof.g_root, domain_sep);

    let fri_proof = deserialize_fri_stir_ext(&proof.fri_proof_bytes)?;
    let params = fri_params_fn(n0, aug_pi_hash_g);
    if !params.stir {
        return Err("verify_..._g_stir_ext: fri_params_fn must set stir = true".into());
    }
    if !deep_fri_verify_stir_ext::<Ext>(&params, &fri_proof) {
        return Err("FRI-stir-ext verify rejected".into());
    }

    let positions = extract_query_positions_stir_ext(&fri_proof)?;
    let n_queries = positions.len();

    let comb_coeffs = comb_coeffs_aug(num_constraints, &aug_pi_hash_g, domain_sep);
    if comb_coeffs.len() != num_constraints {
        return Err(format!(
            "comb_coeffs length {} ≠ num_constraints {num_constraints}",
            comb_coeffs.len()
        ));
    }
    if proof.openings_cur.len() != n_queries
        || proof.openings_nxt.len() != n_queries
        || proof.g_openings.len() != n_queries
    {
        return Err(format!(
            "openings count mismatch: cur={} nxt={} g={} expected={n_queries}",
            proof.openings_cur.len(),
            proof.openings_nxt.len(),
            proof.g_openings.len()
        ));
    }

    let beta: Ext = derive_beta_g_ext(&aug_pi_hash_g, domain_sep);

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, width, domain_sep);
    let deg = <Ext as TowerField>::DEGREE;
    let g_cfg = trace_tree_cfg(n0);
    let g_tag = trace_tree_tag(n0, deg, domain_sep);

    for k in 0..n_queries {
        // h(x) = the genuinely-Ext STIR f0 fiber value at this query position.
        let (pos, h_at_pos) = extract_query_f0_stir_ext(&fri_proof, k)?;
        debug_assert_eq!(pos, positions[k]);
        let nxt_pos = (pos + blowup) % n0;

        let cur_op = &proof.openings_cur[k];
        let nxt_op = &proof.openings_nxt[k];
        if cur_op.cells.len() != width || nxt_op.cells.len() != width {
            return Err(format!(
                "query {k}: cells len mismatch (cur={}, nxt={}, expected={width})",
                cur_op.cells.len(),
                nxt_op.cells.len()
            ));
        }
        if cur_op.merkle.index != pos {
            return Err(format!("query {k}: cur Merkle index {} ≠ FRI position {pos}", cur_op.merkle.index));
        }
        if nxt_op.merkle.index != nxt_pos {
            return Err(format!("query {k}: nxt Merkle index {} ≠ expected {nxt_pos}", nxt_op.merkle.index));
        }
        if compute_leaf_hash(&cfg, pos, &cur_op.cells) != cur_op.merkle.leaf {
            return Err(format!("query {k}: cur cells hash ≠ committed leaf"));
        }
        if compute_leaf_hash(&cfg, nxt_pos, &nxt_op.cells) != nxt_op.merkle.leaf {
            return Err(format!("query {k}: nxt cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &cur_op.merkle, &tag) {
            return Err(format!("query {k}: cur trace Merkle path failed"));
        }
        if !MerkleTreeChannel::verify_opening(&cfg, proof.trace_root, &nxt_op.merkle, &tag) {
            return Err(format!("query {k}: nxt trace Merkle path failed"));
        }

        let g_op = &proof.g_openings[k];
        if g_op.merkle.index != pos {
            return Err(format!("query {k}: g Merkle index {} ≠ FRI position {pos}", g_op.merkle.index));
        }
        if g_op.cells.len() != deg {
            return Err(format!("query {k}: g cells len {} ≠ E::DEGREE {deg}", g_op.cells.len()));
        }
        if compute_leaf_hash(&g_cfg, pos, &g_op.cells) != g_op.merkle.leaf {
            return Err(format!("query {k}: g cells hash ≠ committed leaf"));
        }
        if !MerkleTreeChannel::verify_opening(&g_cfg, proof.g_root, &g_op.merkle, &g_tag) {
            return Err(format!("query {k}: g Merkle path failed"));
        }
        let g_at_pos = Ext::from_fp_components(&g_op.cells)
            .ok_or_else(|| format!("query {k}: g from_fp_components failed"))?;

        // Reconstruct over Ext: c_eval(x) = h(x) − β·g(x). (h is genuine Ext.)
        let c_eval_at_pos = h_at_pos - beta * g_at_pos;

        let cvals = eval_global(&cur_op.cells, &nxt_op.cells);
        if cvals.len() != num_constraints {
            return Err(format!(
                "query {k}: eval_global returned {} ≠ {num_constraints} constraints",
                cvals.len()
            ));
        }
        let phi_at_pos: F = (0..num_constraints).map(|j| comb_coeffs[j] * cvals[j]).sum();

        let pos_f = coset_offset * lde_omega_pow(pos, n0);
        let z_h = z_h_at(pos_f, n_trace);
        let lhs = c_eval_at_pos * Ext::from_fp(z_h);
        let rhs = Ext::from_fp(phi_at_pos);
        if lhs != rhs {
            return Err(format!(
                "query {k} (pos={pos}): STIR-Ext composition-mask global constraint mismatch (coset).\n  (h−β·g)·Z_H = {lhs:?}\n  phi = {rhs:?}"
            ));
        }
    }

    Ok(())
}

/// Extract the STIR Ext-f0 opened values (`h` at each query position) from a
/// [`SubAirProofWithTraceGStirExt`]. Used by the hiding gate.
pub fn g_proof_f0_openings_stir_ext(
    proof: &SubAirProofWithTraceGStirExt,
    _n_trace: usize,
    _blowup: usize,
    _pi_hash: [u8; 32],
    _domain_sep: &[u8],
) -> Result<Vec<Ext>, String> {
    let fri_proof = deserialize_fri_stir_ext(&proof.fri_proof_bytes)?;
    let positions = extract_query_positions_stir_ext(&fri_proof)?;
    let mut out = Vec::with_capacity(positions.len());
    for k in 0..positions.len() {
        let (_pos, v) = extract_query_f0_stir_ext(&fri_proof, k)?;
        out.push(v);
    }
    Ok(out)
}


// ───────── vendored from engine lib.rs (sound-prover support) ─────────
use ark_ff::Field as _VendField;
fn trace_row_points(n_trace: usize) -> Vec<F> {
    let g = ark_poly::Radix2EvaluationDomain::<F>::new(n_trace).expect("pow2").group_gen;
    let mut pows = Vec::with_capacity(n_trace);
    let mut acc = F::ONE;
    for _ in 0..n_trace {
        pows.push(acc);
        acc *= g;
    }
    pows
}
fn complement_vanishing_at(x: F, g_pows: &[F], in_vanishing: &[bool]) -> F {
    let mut acc = F::ONE;
    for (r, &gr) in g_pows.iter().enumerate() {
        if !in_vanishing[r] {
            acc *= x - gr;
        }
    }
    acc
}
pub fn complement_vanishing_multiplier(x: F, n_trace: usize, vanishing_rows: &[usize]) -> F {
    let g_pows = trace_row_points(n_trace);
    let mut in_v = vec![false; n_trace];
    for &r in vanishing_rows {
        in_v[r] = true;
    }
    complement_vanishing_at(x, &g_pows, &in_v)
}
pub fn deep_ali_merge_global_coset(
    trace_evals_on_lde: &[Vec<F>],
    combination_coeffs: &[F],
    coset_offset: F,
    n_trace: usize,
    blowup: usize,
    width: usize,
    num_constraints: usize,
    eval_global: impl Fn(&[F], &[F]) -> Vec<F> + Sync,
) -> (Vec<F>, CompositionInfo) {
    let n = n_trace * blowup;
    assert_eq!(trace_evals_on_lde.len(), width);
    assert_eq!(combination_coeffs.len(), num_constraints);
    for col in trace_evals_on_lde { assert_eq!(col.len(), n); }

    let eval_at = |i: usize| -> F {
        let cur: Vec<F> = (0..width).map(|c| trace_evals_on_lde[c][i]).collect();
        let nxt_idx = (i + blowup) % n;
        let nxt: Vec<F> = (0..width).map(|c| trace_evals_on_lde[c][nxt_idx]).collect();
        let cvals = eval_global(&cur, &nxt);
        let mut acc = F::zero();
        for j in 0..num_constraints { acc += combination_coeffs[j] * cvals[j]; }
        acc
    };
    let phi: Vec<F> = if enable_parallel(n) {
        #[cfg(feature = "parallel")]
        { (0..n).into_par_iter().map(eval_at).collect() }
        #[cfg(not(feature = "parallel"))]
        { (0..n).map(eval_at).collect() }
    } else {
        (0..n).map(eval_at).collect()
    };

    let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n)
        .expect("power-of-two")
        .get_coset(coset_offset)
        .expect("coset");
    let phi_coeffs = coset.ifft(&phi);
    let c_coeffs = poly_div_zh(&phi_coeffs, n_trace);
    let mut padded = c_coeffs.clone();
    padded.resize(n, F::zero());
    let c_eval = coset.fft(&padded);

    let max_deg = 2usize;
    let phi_degree_bound = max_deg * n_trace;
    let quotient_degree_bound = if phi_degree_bound > n_trace {
        phi_degree_bound - n_trace
    } else { 0 };
    let info = CompositionInfo {
        phi_degree_bound, quotient_degree_bound,
        rate: quotient_degree_bound as f64 / n as f64,
        num_constraints,
        max_constraint_degree: max_deg,
        trace_width: width,
    };
    (c_eval, info)
}
pub fn deep_ali_merge_vanishing_coset(
    trace_evals_on_lde: &[Vec<F>],
    combination_coeffs: &[F],
    coset_offset: F,
    n_trace: usize,
    blowup: usize,
    width: usize,
    num_constraints: usize,
    vanishing_sets: &[Vec<usize>],
    eval_global: impl Fn(&[F], &[F]) -> Vec<F> + Sync,
) -> (Vec<F>, CompositionInfo) {
    let n = n_trace * blowup;
    assert_eq!(trace_evals_on_lde.len(), width);
    assert_eq!(combination_coeffs.len(), num_constraints);
    assert_eq!(vanishing_sets.len(), num_constraints);
    for col in trace_evals_on_lde { assert_eq!(col.len(), n); }

    let g_pows = trace_row_points(n_trace);
    // Per-constraint boolean membership in V_j, for the complement product.
    let in_vanishing: Vec<Vec<bool>> = vanishing_sets
        .iter()
        .map(|vs| {
            let mut m = vec![false; n_trace];
            for &r in vs {
                assert!(r < n_trace, "vanishing row {r} out of range");
                m[r] = true;
            }
            m
        })
        .collect();

    let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n)
        .expect("power-of-two")
        .get_coset(coset_offset)
        .expect("coset");

    let eval_at = |i: usize| -> F {
        let x = coset.element(i);
        let cur: Vec<F> = (0..width).map(|c| trace_evals_on_lde[c][i]).collect();
        let nxt_idx = (i + blowup) % n;
        let nxt: Vec<F> = (0..width).map(|c| trace_evals_on_lde[c][nxt_idx]).collect();
        let cvals = eval_global(&cur, &nxt);
        let mut acc = F::zero();
        for j in 0..num_constraints {
            let mult = complement_vanishing_at(x, &g_pows, &in_vanishing[j]);
            acc += combination_coeffs[j] * cvals[j] * mult;
        }
        acc
    };
    let phi: Vec<F> = if enable_parallel(n) {
        #[cfg(feature = "parallel")]
        { (0..n).into_par_iter().map(eval_at).collect() }
        #[cfg(not(feature = "parallel"))]
        { (0..n).map(eval_at).collect() }
    } else {
        (0..n).map(eval_at).collect()
    };

    let phi_coeffs = coset.ifft(&phi);
    let c_coeffs = poly_div_zh(&phi_coeffs, n_trace);
    let mut padded = c_coeffs.clone();
    padded.resize(n, F::zero());
    let c_eval = coset.fft(&padded);

    let max_deg = 2usize;
    let phi_degree_bound = max_deg * n_trace;
    let quotient_degree_bound = if phi_degree_bound > n_trace { phi_degree_bound - n_trace } else { 0 };
    let info = CompositionInfo {
        phi_degree_bound, quotient_degree_bound,
        rate: quotient_degree_bound as f64 / n as f64,
        num_constraints,
        max_constraint_degree: max_deg,
        trace_width: width,
    };
    (c_eval, info)
}

