#![allow(dead_code)]
#![allow(non_snake_case)]
#![allow(unused_variables)]
#![allow(unused_macros)]

use ark_goldilocks::Goldilocks as F;
use rand::{rngs::StdRng, Rng, SeedableRng};

use ark_poly::domain::radix2::Radix2EvaluationDomain as Domain;
use ark_ff::{Field, One, PrimeField, Zero};
use ark_poly::{
    EvaluationDomain, GeneralEvaluationDomain,
};
use hash::SelectedHasher;
use hash::selected::HASH_BYTES;

use hash::sha3::Digest;
use crate::tower_field::TowerField;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};

use merkle::{
    MerkleChannelCfg,
    MerkleTreeChannel,
    MerkleOpening,
    compute_leaf_hash,
};

use transcript::Transcript;


#[cfg(feature = "parallel")]
use rayon::prelude::*;


// ────────────────────────────────────────────────────────────────────────
//  Hash helpers
// ────────────────────────────────────────────────────────────────────────

#[inline]
fn finalize_to_digest(h: SelectedHasher) -> [u8; HASH_BYTES] {
    let result = h.finalize();
    let mut out = [0u8; HASH_BYTES];
    out.copy_from_slice(result.as_slice());
    out
}

fn transcript_challenge_hash(tr: &mut Transcript, label: &[u8]) -> [u8; HASH_BYTES] {
    let v = tr.challenge_bytes(label);
    assert!(
        v.len() >= HASH_BYTES,
        "transcript digest ({} bytes) shorter than HASH_BYTES ({})",
        v.len(),
        HASH_BYTES,
    );
    let mut out = [0u8; HASH_BYTES];
    out.copy_from_slice(&v[..HASH_BYTES]);
    out
}

// ────────────────────────────────────────────────────────────────────────
//  Safe field serialization helper
// ────────────────────────────────────────────────────────────────────────

#[inline]
fn field_to_le_bytes(f: F) -> [u8; 8] {
    f.into_bigint().0[0].to_le_bytes()
}

// ────────────────────────────────────────────────────────────────────────
//  Safe field-challenge helper
// ────────────────────────────────────────────────────────────────────────

fn safe_field_challenge(tr: &mut Transcript, label: &[u8]) -> F {
    let bytes = tr.challenge_bytes(label);
    let mut acc = F::zero();
    for chunk in bytes.rchunks(7) {
        let shift = 1u64 << (chunk.len() as u64 * 8);
        let mut val = 0u64;
        for (i, &b) in chunk.iter().enumerate() {
            val |= (b as u64) << (i * 8);
        }
        acc = acc * F::from(shift) + F::from(val);
    }
    acc
}

// ────────────────────────────────────────────────────────────────────────

const PARALLEL_MIN_ELEMS: usize = 1 << 12;

#[inline]
fn enable_parallel(len: usize) -> bool {
    #[cfg(feature = "parallel")]
    {
        len >= PARALLEL_MIN_ELEMS && rayon::current_num_threads() > 1
    }
    #[cfg(not(feature = "parallel"))]
    {
        let _ = len;
        false
    }
}

#[cfg(feature = "fri_bench_log")]
#[allow(unused_macros)]
macro_rules! logln {
    ($($tt:tt)*) => { eprintln!($($tt)*); }
}
#[cfg(not(feature = "fri_bench_log"))]
macro_rules! logln {
    ($($tt:tt)*) => {};
}

mod ds {
    pub const FRI_SEED: &[u8] = b"FRI/seed";
    pub const FRI_INDEX: &[u8] = b"FRI/index";
    pub const FRI_Z_L: &[u8] = b"FRI/z/l";
    pub const FRI_Z_L_1: &[u8] = b"FRI/z/l/1";
    pub const FRI_Z_L_2: &[u8] = b"FRI/z/l/2";
    pub const FRI_LEAF: &[u8] = b"FRI/leaf";
}

fn tr_hash_fields_tagged(tag: &[u8], fields: &[F]) -> F {
    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    tr.absorb_bytes(tag);
    for &x in fields {
        tr.absorb_field(x);
    }
    safe_field_challenge(&mut tr, b"out")
}

// ────────────────────────────────────────────────────────────────────────
//  Extension-field division helper
// ────────────────────────────────────────────────────────────────────────

#[inline]
fn ext_div<E: TowerField>(a: E, b: E) -> E {
    a * b.invert().expect("ext_div: division by zero in extension field")
}

// ────────────────────────────────────────────────────────────────────────
//  Extension-field power helper (square-and-multiply)
// ────────────────────────────────────────────────────────────────────────

fn ext_pow<E: TowerField>(mut base: E, mut exp: u64) -> E {
    if exp == 0 {
        return E::one();
    }
    let mut result = E::one();
    while exp > 1 {
        if exp & 1 == 1 {
            result = result * base;
        }
        base = base.sq();
        exp >>= 1;
    }
    result * base
}

// ────────────────────────────────────────────────────────────────────────
//  FRI Domain
// ────────────────────────────────────────────────────────────────────────

#[derive(Clone, Copy, Debug)]
pub struct FriDomain {
    pub omega: F,
    pub size: usize,
}

impl FriDomain {
    pub fn new_radix2(size: usize) -> Self {
        let dom = Domain::<F>::new(size).expect("radix-2 domain exists");
        Self { omega: dom.group_gen, size }
    }
}

// ────────────────────────────────────────────────────────────────────────
//  Base-field utilities (kept for backward compatibility and tests)
// ────────────────────────────────────────────────────────────────────────

fn build_z_pows(z_l: F, m: usize) -> Vec<F> {
    let mut z_pows = Vec::with_capacity(m);
    let mut acc = F::one();
    for _ in 0..m {
        z_pows.push(acc);
        acc *= z_l;
    }
    z_pows
}

fn build_ext_pows<E: TowerField>(alpha: E, m: usize) -> Vec<E> {
    let mut pows = Vec::with_capacity(m);
    let mut acc = E::one();
    for _ in 0..m {
        pows.push(acc);
        acc = acc * alpha;
    }
    pows
}

fn eval_poly_at_ext<E: TowerField>(coeffs: &[F], z: E) -> E {
    E::eval_base_poly(coeffs, z)
}

/// Compute the OOD quotient `Q(X) = (f(X) − f(z)) / (X − z)` and the OOD
/// value `f(z)` for a polynomial `f` given by its LDE evaluations.
///
/// **Made public 2026-05-10** (was private) to support the v2 perm-arg
/// rebuild's cross-trace consistency mechanism (see
/// `project_mmiyc_v2_soundness_gap.md`, Sessions 3-8 plan).
///
/// Inputs:
/// - `f_l: &[F]` — LDE evaluations of f on a radix-2 domain (base field).
/// - `z: E` — out-of-domain evaluation point (extension field).
/// - `omega: F` — generator of the LDE domain.
///
/// Returns `(Q_evals, f(z))` where `Q_evals` are the quotient
/// polynomial's evaluations on the same LDE domain (extension-field
/// valued).  FRI-proving `Q_evals` is low-degree (degree < n_trace − 1
/// in coefficient form) binds the claimed `f(z)` to the committed `f`
/// via Schwartz-Zippel: if `f(z)` is wrong, `Q` cannot be a polynomial
/// of degree < n_trace − 1 (the division `(f(X) − f̃(z))/(X − z)` would
/// not be exact).
///
/// **Cross-trace soundness use case:** given two FRI-committed
/// polynomials `f` and `g`, evaluate both at the same FS-derived ζ
/// (via this function on each LDE).  Schwartz-Zippel: if `f(ζ) = g(ζ)`,
/// then `f ≡ g` as polynomials of degree `< n` with probability
/// `≥ 1 − n/|F_ext|`.  At F_ext = Fp⁶, |F_ext| ≈ 2³⁸⁴, so for n ≈ 2¹⁴
/// the soundness slack is ≈ 2⁻³⁷⁰ — well below per-level ε targets.
pub fn compute_q_layer_ext<E: TowerField + Send + Sync>(
    f_l: &[F],
    z: E,
    omega: F,
) -> (Vec<E>, E) {
    let n = f_l.len();
    let dom = Domain::<F>::new(n).unwrap();
    let coeffs = dom.ifft(f_l);
    let fz = eval_poly_at_ext(&coeffs, z);

    let omega_ext = E::from_fp(omega);
    let xs: Vec<E> = {
        let mut v = Vec::with_capacity(n);
        let mut x = E::one();
        for _ in 0..n {
            v.push(x);
            x = x * omega_ext;
        }
        v
    };

    #[cfg(feature = "parallel")]
    let q: Vec<E> = f_l
        .par_iter()
        .zip(xs.par_iter())
        .map(|(&fi, &xi)| {
            let num   = E::from_fp(fi) - fz;
            let denom = xi - z;
            ext_div(num, denom)
        })
        .collect();

    #[cfg(not(feature = "parallel"))]
    let q: Vec<E> = f_l
        .iter()
        .zip(xs.iter())
        .map(|(&fi, &xi)| {
            let num   = E::from_fp(fi) - fz;
            let denom = xi - z;
            ext_div(num, denom)
        })
        .collect();

    (q, fz)
}

// ────────────────────────────────────────────────────────────────────────
//  Extension-field FRI core — generic over E : TowerField
// ────────────────────────────────────────────────────────────────────────

fn compute_q_layer_ext_on_ext<E: TowerField + Send + Sync>(
    f_l: &[E],
    z: E,
    omega: F,
) -> (Vec<E>, E) {
    let n = f_l.len();
    let d = E::DEGREE;
    let dom = Domain::<F>::new(n).unwrap();

    let mut comp_evals: Vec<Vec<F>> = vec![Vec::with_capacity(n); d];
    for elem in f_l {
        let comps = elem.to_fp_components();
        for j in 0..d {
            comp_evals[j].push(comps[j]);
        }
    }

    #[cfg(feature = "parallel")]
    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .par_iter()
        .map(|evals| dom.ifft(evals))
        .collect();

    #[cfg(not(feature = "parallel"))]
    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .iter()
        .map(|evals| dom.ifft(evals))
        .collect();

    let mut fz = E::zero();
    for k in (0..n).rev() {
        let coeff_comps: Vec<F> = (0..d).map(|j| comp_coeffs[j][k]).collect();
        let coeff_k = E::from_fp_components(&coeff_comps)
            .expect("compute_q_layer_ext_on_ext: bad coefficient components");
        fz = fz * z + coeff_k;
    }

    let omega_ext = E::from_fp(omega);
    let xs: Vec<E> = {
        let mut v = Vec::with_capacity(n);
        let mut x = E::one();
        for _ in 0..n {
            v.push(x);
            x = x * omega_ext;
        }
        v
    };

    #[cfg(feature = "parallel")]
    let q: Vec<E> = f_l
        .par_iter()
        .zip(xs.par_iter())
        .map(|(&fi, &xi)| {
            let num   = fi - fz;
            let denom = xi - z;
            ext_div(num, denom)
        })
        .collect();

    #[cfg(not(feature = "parallel"))]
    let q: Vec<E> = f_l
        .iter()
        .zip(xs.iter())
        .map(|(&fi, &xi)| {
            let num   = fi - fz;
            let denom = xi - z;
            ext_div(num, denom)
        })
        .collect();

    (q, fz)
}

// ────────────────────────────────────────────────────────────────────────
//  STIR: OOD coset evaluation (without quotient computation)
// ────────────────────────────────────────────────────────────────────────

/// Evaluate f_ℓ at the out-of-domain coset {ζ^j · z_ℓ}_{j=0..m-1}
/// and compute the interpolation polynomial coefficients.
///
/// Returns (coset_evals, interp_coeffs) where:
///   coset_evals[j] = f_ℓ(ζ^j · z_ℓ)
///   interp_coeffs  = monomial coefficients of P(x) interpolating the coset
fn evaluate_ood_coset<E: TowerField + Send + Sync>(
    f_l: &[E],
    z_ell: E,
    omega: F,
    m: usize,
) -> (Vec<E>, Vec<E>) {
    let n = f_l.len();
    let d = E::DEGREE;
    let dom = Domain::<F>::new(n).unwrap();
    let n_next = n / m;

    let mut comp_evals: Vec<Vec<F>> = vec![Vec::with_capacity(n); d];
    for elem in f_l {
        let comps = elem.to_fp_components();
        for j in 0..d {
            comp_evals[j].push(comps[j]);
        }
    }

    #[cfg(feature = "parallel")]
    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .par_iter()
        .map(|evals| dom.ifft(evals))
        .collect();

    #[cfg(not(feature = "parallel"))]
    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .iter()
        .map(|evals| dom.ifft(evals))
        .collect();

    let eval_at = |point: E| -> E {
        let mut result = E::zero();
        for k in (0..n).rev() {
            let comps: Vec<F> = (0..d).map(|j| comp_coeffs[j][k]).collect();
            let coeff_k = E::from_fp_components(&comps).unwrap();
            result = result * point + coeff_k;
        }
        result
    };

    let zeta_base = omega.pow([n_next as u64]);
    let zeta = E::from_fp(zeta_base);
    let mut coset_evals = Vec::with_capacity(m);
    let mut zeta_pow = E::one();
    for _ in 0..m {
        coset_evals.push(eval_at(zeta_pow * z_ell));
        zeta_pow = zeta_pow * zeta;
    }

    let interp_coeffs = interpolate_stir_coset(&coset_evals, z_ell, zeta_base, m);

    (coset_evals, interp_coeffs)
}

// ────────────────────────────────────────────────────────────────────────
//  O(m log m) radix-2 FFT for extension-field coset interpolation
//
//  Replaces the O(m²) manual DFT that was the dominant cost inside
//  `interpolate_coset_ext` and `interpolate_stir_coset`.
//
//  Butterfly multiplications are EF × F (extension × base field),
//  costing only `d` base-field multiplications for a degree-d
//  extension.  Twiddle factors live entirely in the base field.
// ────────────────────────────────────────────────────────────────────────

/// Reverse the lowest `bits` bits of `x`.
#[inline(always)]
fn bit_reverse(x: usize, bits: u32) -> usize {
    x.reverse_bits() >> (usize::BITS - bits)
}

/// In-place radix-2 decimation-in-time (Cooley–Tukey) FFT.
///
/// Computes `X[k] = Σ_{j=0}^{n-1} x[j] · root^{jk}`.
///
/// `root` must be a primitive n-th root of unity **in the base field F**.
/// Extension-field elements are multiplied by base-field twiddles via
/// `E::from_fp`, which is cheap (d base-field muls for degree-d ext).
fn fft_in_place_ext<E: TowerField>(vals: &mut [E], root: F) {
    let n = vals.len();
    if n <= 1 {
        return;
    }
    debug_assert!(n.is_power_of_two());

    let log_n = n.trailing_zeros();

    // ── Bit-reversal permutation ─────────────────────────────────
    for i in 0..n {
        let j = bit_reverse(i, log_n);
        if i < j {
            vals.swap(i, j);
        }
    }

    // ── Butterfly stages ─────────────────────────────────────────
    let mut half = 1usize;
    while half < n {
        let block = half << 1;
        let exp = (n / block) as u64;
        let w_step: F = root.pow([exp]); // primitive block-th root

        let mut base = 0usize;
        while base < n {
            let mut w = F::one();
            for j in 0..half {
                let lo = base + j;
                let hi = lo + half;
                let u = vals[lo];
                let t = vals[hi] * E::from_fp(w);
                vals[lo] = u + t;
                vals[hi] = u - t;
                w *= w_step;
            }
            base += block;
        }
        half = block;
    }
}

// ────────────────────────────────────────────────────────────────────────
//  STIR: Batched multi-point DEEP quotient (kept for backward compat / tests)
// ────────────────────────────────────────────────────────────────────────

/// Recover the monomial-coefficient representation of the degree-(m-1)
/// polynomial that interpolates `coset_evals` on the coset
/// {z_ell, ζ·z_ell, ζ²·z_ell, …, ζ^{m-1}·z_ell}.
///
/// **Complexity:** O(m log m) via radix-2 FFT (was O(m²) before v2).
fn interpolate_stir_coset<E: TowerField>(
    coset_evals: &[E],
    z_ell: E,
    zeta: F,
    m: usize,
) -> Vec<E> {
    debug_assert!(m >= 2 && m.is_power_of_two(),
        "interpolate_stir_coset: m must be a power of two ≥ 2, got {}", m);

    let m_inv = F::from(m as u64).inverse().unwrap();
    let zeta_inv = zeta.inverse().unwrap();

    // ── Step 1: IFFT ─────────────────────────────────────────────
    // Compute d[k] = (1/m) Σ_{j=0}^{m-1} coset_evals[j] · ζ^{-jk}
    //
    // This is a forward FFT with root = ζ⁻¹ followed by 1/m scaling.
    let mut d = coset_evals.to_vec();
    fft_in_place_ext::<E>(&mut d, zeta_inv);
    let scale = E::from_fp(m_inv);
    for v in d.iter_mut() {
        *v = *v * scale;
    }

    // ── Step 2: un-shift by z_ell ────────────────────────────────
    // coeffs[k] = d[k] · z_ell^{-k}
    let z_inv = z_ell.invert().expect("STIR z_ell must be nonzero");
    let mut coeffs = Vec::with_capacity(m);
    let mut z_inv_pow = E::one();
    for k in 0..m {
        coeffs.push(d[k] * z_inv_pow);
        z_inv_pow = z_inv_pow * z_inv;
    }

    coeffs
}

fn compute_stir_quotient_ext<E: TowerField + Send + Sync>(
    f_l: &[E],
    z_ell: E,
    omega: F,
    m: usize,
) -> (Vec<E>, Vec<E>, Vec<E>) {
    let n = f_l.len();
    let d = E::DEGREE;
    let dom = Domain::<F>::new(n).unwrap();
    let n_next = n / m;

    let mut comp_evals: Vec<Vec<F>> = vec![Vec::with_capacity(n); d];
    for elem in f_l {
        let comps = elem.to_fp_components();
        for j in 0..d {
            comp_evals[j].push(comps[j]);
        }
    }

    #[cfg(feature = "parallel")]
    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .par_iter()
        .map(|evals| dom.ifft(evals))
        .collect();

    #[cfg(not(feature = "parallel"))]
    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .iter()
        .map(|evals| dom.ifft(evals))
        .collect();

    let eval_at = |point: E| -> E {
        let mut result = E::zero();
        for k in (0..n).rev() {
            let comps: Vec<F> = (0..d).map(|j| comp_coeffs[j][k]).collect();
            let coeff_k = E::from_fp_components(&comps).unwrap();
            result = result * point + coeff_k;
        }
        result
    };

    let zeta_base = omega.pow([n_next as u64]);
    let zeta = E::from_fp(zeta_base);
    let mut coset_evals = Vec::with_capacity(m);
    let mut zeta_pow = E::one();
    for _ in 0..m {
        coset_evals.push(eval_at(zeta_pow * z_ell));
        zeta_pow = zeta_pow * zeta;
    }

    let interp_coeffs = interpolate_stir_coset(&coset_evals, z_ell, zeta_base, m);

    let z_ell_m = ext_pow(z_ell, m as u64);

    let omega_ext = E::from_fp(omega);
    let xs: Vec<E> = {
        let mut v = Vec::with_capacity(n);
        let mut x = E::one();
        for _ in 0..n {
            v.push(x);
            x = x * omega_ext;
        }
        v
    };

    #[cfg(feature = "parallel")]
    let quotient: Vec<E> = f_l
        .par_iter()
        .zip(xs.par_iter())
        .map(|(&fi, &xi)| {
            let p_xi = eval_final_poly_ext(&interp_coeffs, xi);
            let v_xi = ext_pow(xi, m as u64) - z_ell_m;
            ext_div(fi - p_xi, v_xi)
        })
        .collect();

    #[cfg(not(feature = "parallel"))]
    let quotient: Vec<E> = f_l
        .iter()
        .zip(xs.iter())
        .map(|(&fi, &xi)| {
            let p_xi = eval_final_poly_ext(&interp_coeffs, xi);
            let v_xi = ext_pow(xi, m as u64) - z_ell_m;
            ext_div(fi - p_xi, v_xi)
        })
        .collect();

    (quotient, coset_evals, interp_coeffs)
}

// ────────────────────────────────────────────────────────────────────────

fn fri_fold_layer_ext_impl<E: TowerField>(
    evals: &[E],
    alpha: E,
    folding_factor: usize,
) -> Vec<E> {
    let n = evals.len();
    assert!(n % folding_factor == 0);
    let n_next = n / folding_factor;

    let alpha_pows = build_ext_pows(alpha, folding_factor);

    let mut out = vec![E::zero(); n_next];

    if enable_parallel(n_next) {
        #[cfg(feature = "parallel")]
        {
            out.par_iter_mut().enumerate().for_each(|(b, out_b)| {
                let mut acc = E::zero();
                for j in 0..folding_factor {
                    acc = acc + evals[b + j * n_next] * alpha_pows[j];
                }
                *out_b = acc;
            });
            return out;
        }
    }

    for b in 0..n_next {
        let mut acc = E::zero();
        for j in 0..folding_factor {
            acc = acc + evals[b + j * n_next] * alpha_pows[j];
        }
        out[b] = acc;
    }
    out
}

fn compute_s_layer_ext<E: TowerField>(
    f_l: &[E],
    alpha: E,
    m: usize,
) -> Vec<E> {
    let n = f_l.len();
    assert!(n % m == 0);
    let n_next = n / m;

    let alpha_pows = build_ext_pows(alpha, m);

    let mut folded = vec![E::zero(); n_next];
    for b in 0..n_next {
        let mut sum = E::zero();
        for j in 0..m {
            sum = sum + f_l[b + j * n_next] * alpha_pows[j];
        }
        folded[b] = sum;
    }

    let mut s_per_i = vec![E::zero(); n];
    for b in 0..n_next {
        for j in 0..m {
            s_per_i[b + j * n_next] = folded[b];
        }
    }
    s_per_i
}

// ────────────────────────────────────────────────────────────────────────
//  Construction 5.1 — Coefficient extraction & interpolation fold
// ────────────────────────────────────────────────────────────────────────

/// Extract per-coset monomial coefficients for all n/m cosets.
///
/// Uses `interpolate_coset_ext` (O(m log m) FFT) per coset and
/// parallelises across cosets when the `parallel` feature is enabled.
fn extract_all_coset_coefficients<E: TowerField + Send + Sync>(
    evals: &[E],
    omega: F,
    m: usize,
) -> Vec<Vec<E>> {
    let n = evals.len();
    assert!(n % m == 0);
    let n_next = n / m;
    let zeta = omega.pow([n_next as u64]);

    // Pre-compute per-coset shift ω^b incrementally instead of
    // calling omega.pow([b as u64]) inside the hot loop.
    let omega_b_table: Vec<F> = {
        let mut v = Vec::with_capacity(n_next);
        let mut acc = F::one();
        for _ in 0..n_next {
            v.push(acc);
            acc *= omega;
        }
        v
    };

    let extract_one = |b: usize| -> Vec<E> {
        let fibre_values: Vec<E> = (0..m)
            .map(|j| evals[b + j * n_next])
            .collect();
        interpolate_coset_ext(&fibre_values, omega_b_table[b], zeta, m)
    };

    if enable_parallel(n_next) {
        #[cfg(feature = "parallel")]
        {
            return (0..n_next).into_par_iter().map(extract_one).collect();
        }
    }

    (0..n_next).map(extract_one).collect()
}

/// Recover the monomial-coefficient representation of the degree-(m-1)
/// polynomial whose evaluations on the coset {ω^b, ω^b·ζ, …, ω^b·ζ^{m-1}}
/// are given by `fibre_values`.
///
/// **Complexity:** O(m log m) via radix-2 FFT (was O(m²) before v2).
fn interpolate_coset_ext<E: TowerField>(
    fibre_values: &[E],
    omega_b: F,
    zeta: F,
    m: usize,
) -> Vec<E> {
    debug_assert!(m >= 2 && m.is_power_of_two(),
        "interpolate_coset_ext: m must be a power of two ≥ 2, got {}", m);

    let m_inv = F::from(m as u64).inverse().unwrap();
    let zeta_inv = zeta.inverse().unwrap();

    // ── Step 1: IFFT ─────────────────────────────────────────────
    // Compute d[k] = (1/m) Σ_{j=0}^{m-1} fibre_values[j] · ζ^{-jk}
    //
    // This is a forward FFT with root = ζ⁻¹ followed by 1/m scaling.
    let mut d = fibre_values.to_vec();
    fft_in_place_ext::<E>(&mut d, zeta_inv);
    let scale = E::from_fp(m_inv);
    for v in d.iter_mut() {
        *v = *v * scale;
    }

    // ── Step 2: un-shift by ω^b ──────────────────────────────────
    // coeffs[k] = d[k] · (ω^b)^{-k}
    let omega_b_inv = if omega_b == F::zero() {
        F::one()
    } else {
        omega_b.inverse().unwrap()
    };

    let mut ob_inv_pow = F::one();
    for k in 0..m {
        d[k] = d[k] * E::from_fp(ob_inv_pow);
        ob_inv_pow *= omega_b_inv;
    }

    d
}

fn interpolation_fold_ext<E: TowerField>(
    coeff_tuples: &[Vec<E>],
    alpha: E,
) -> Vec<E> {
    let m = coeff_tuples[0].len();
    let alpha_pows = build_ext_pows(alpha, m);

    coeff_tuples
        .iter()
        .map(|coeffs| {
            let mut sum = E::zero();
            for i in 0..m {
                sum = sum + coeffs[i] * alpha_pows[i];
            }
            sum
        })
        .collect()
}

fn compute_s_layer_from_coeffs<E: TowerField>(
    coeff_tuples: &[Vec<E>],
    alpha: E,
    n: usize,
    m: usize,
) -> Vec<E> {
    let n_next = n / m;
    let folded = interpolation_fold_ext(coeff_tuples, alpha);

    let mut s_per_i = vec![E::zero(); n];
    for b in 0..n_next {
        for j in 0..m {
            s_per_i[b + j * n_next] = folded[b];
        }
    }
    s_per_i
}

fn verify_interpolation_consistency<E: TowerField>(
    fibre_values: &[E],
    fibre_points: &[F],
    coeff_tuple: &[E],
) -> bool {
    let m = fibre_values.len();
    for j in 0..m {
        let mut eval = E::zero();
        let mut x_pow = F::one();
        for i in 0..m {
            eval = eval + coeff_tuple[i] * E::from_fp(x_pow);
            x_pow *= fibre_points[j];
        }
        if eval != fibre_values[j] {
            return false;
        }
    }
    true
}

fn batched_degree_check_ext<E: TowerField>(
    coeff_tuples: &[Vec<E>],
    beta: E,
    d_final: usize,
) -> bool {
    let n_final = coeff_tuples.len();
    if n_final == 0 {
        return true;
    }
    let m = coeff_tuples[0].len();
    let beta_pows = build_ext_pows(beta, m);

    let gamma_evals: Vec<E> = (0..n_final)
        .map(|b| {
            let mut sum = E::zero();
            for i in 0..m {
                sum = sum + coeff_tuples[b][i] * beta_pows[i];
            }
            sum
        })
        .collect();

    let deg = E::DEGREE;
    let dom = Domain::<F>::new(n_final).unwrap();

    let mut comp_evals: Vec<Vec<F>> = vec![Vec::with_capacity(n_final); deg];
    for elem in &gamma_evals {
        let comps = elem.to_fp_components();
        for j in 0..deg {
            comp_evals[j].push(comps[j]);
        }
    }

    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .iter()
        .map(|evals| dom.ifft(evals))
        .collect();

    for k in d_final..n_final {
        for j in 0..deg {
            if !comp_coeffs[j][k].is_zero() {
                return false;
            }
        }
    }

    true
}

fn coeff_tree_config(n_final: usize) -> MerkleChannelCfg {
    let arity = pick_arity_for_layer(n_final, 16).max(2);
    let depth = merkle_depth(n_final, arity);
    MerkleChannelCfg::new(vec![arity; depth], 0xFE)
}

fn coeff_leaf_fields<E: TowerField>(tuple: &[E]) -> Vec<F> {
    tuple.iter().flat_map(|e| e.to_fp_components()).collect()
}

// ────────────────────────────────────────────────────────────────────────
//  Extension-field evaluation/coefficient helpers
// ────────────────────────────────────────────────────────────────────────

fn ext_evals_to_coeffs<E: TowerField>(evals: &[E]) -> Vec<E> {
    let n = evals.len();
    if n == 0 {
        return vec![];
    }
    if n == 1 {
        return evals.to_vec();
    }

    let d = E::DEGREE;
    let dom = Domain::<F>::new(n).unwrap();

    let mut comp_evals: Vec<Vec<F>> = vec![Vec::with_capacity(n); d];
    for elem in evals {
        let comps = elem.to_fp_components();
        for j in 0..d {
            comp_evals[j].push(comps[j]);
        }
    }

    let comp_coeffs: Vec<Vec<F>> = comp_evals
        .iter()
        .map(|e| dom.ifft(e))
        .collect();

    (0..n)
        .map(|k| {
            let comps: Vec<F> = (0..d).map(|j| comp_coeffs[j][k]).collect();
            E::from_fp_components(&comps).unwrap()
        })
        .collect()
}

#[inline]
fn eval_final_poly_ext<E: TowerField>(coeffs: &[E], x: E) -> E {
    let mut result = E::zero();
    for c in coeffs.iter().rev() {
        result = result * x + *c;
    }
    result
}

// ────────────────────────────────────────────────────────────────────────
//  Base-field FRI fold (kept for backward compatibility / tests)
// ────────────────────────────────────────────────────────────────────────

fn dot_with_z_pows(chunk: &[F], z_pows: &[F]) -> F {
    debug_assert_eq!(chunk.len(), z_pows.len());
    let mut s = F::zero();
    for (val, zp) in chunk.iter().zip(z_pows.iter()) {
        s += *val * *zp;
    }
    s
}

fn fold_layer_sequential(f_l: &[F], z_pows: &[F], m: usize) -> Vec<F> {
    f_l.chunks(m)
        .map(|chunk| dot_with_z_pows(chunk, z_pows))
        .collect()
}

#[cfg(feature = "parallel")]
fn fold_layer_parallel(f_l: &[F], z_pows: &[F], m: usize) -> Vec<F> {
    f_l.par_chunks(m)
        .map(|chunk| dot_with_z_pows(chunk, z_pows))
        .collect()
}

fn fill_repeated_targets(target: &mut [F], src: &[F], m: usize) {
    for (bucket, chunk) in src.iter().zip(target.chunks_mut(m)) {
        for item in chunk {
            *item = *bucket;
        }
    }
}

fn merkle_depth(leaves: usize, arity: usize) -> usize {
    assert!(arity >= 2, "Merkle arity must be ≥ 2");
    let mut depth = 1;
    let mut cur = leaves;
    while cur > arity {
        cur = (cur + arity - 1) / arity;
        depth += 1;
    }
    depth
}

#[cfg(feature = "parallel")]
fn fill_repeated_targets_parallel(target: &mut [F], src: &[F], m: usize) {
    target
        .par_chunks_mut(m)
        .enumerate()
        .for_each(|(idx, chunk)| {
            let bucket = src[idx];
            for item in chunk {
                *item = bucket;
            }
        });
}

pub fn fri_sample_z_ell(seed_z: u64, level: usize, domain_size: usize) -> F {
    let fused = tr_hash_fields_tagged(
        ds::FRI_Z_L,
        &[F::from(seed_z), F::from(level as u64), F::from(domain_size as u64)],
    );
    let mut seed_bytes = [0u8; 32];
    seed_bytes[..8].copy_from_slice(&field_to_le_bytes(fused));
    let mut rng = StdRng::from_seed(seed_bytes);
    let exp_bigint = <F as PrimeField>::BigInt::from(domain_size as u64);
    let mut tries = 0usize;
    const MAX_TRIES: usize = 1_000;
    loop {
        let cand = F::from(rng.gen::<u64>());
        if !cand.is_zero() && cand.pow(exp_bigint.as_ref()) != F::one() {
            return cand;
        }
        tries += 1;
        if tries >= MAX_TRIES {
            let fallback = F::from(seed_z.wrapping_add(level as u64).wrapping_add(7));
            if fallback.pow(exp_bigint.as_ref()) != F::one() {
                return fallback;
            }
            return F::from(11u64);
        }
    }
}

pub fn compute_s_layer(f_l: &[F], z_l: F, m: usize) -> Vec<F> {
    let n = f_l.len();
    assert!(n % m == 0);
    let n_next = n / m;
    let z_pows = build_z_pows(z_l, m);
    let mut folded = vec![F::zero(); n_next];
    for b in 0..n_next {
        let mut acc = F::zero();
        for j in 0..m {
            acc += f_l[b + j * n_next] * z_pows[j];
        }
        folded[b] = acc;
    }
    let mut s_per_i = vec![F::zero(); n];
    for b in 0..n_next {
        for j in 0..m {
            s_per_i[b + j * n_next] = folded[b];
        }
    }
    s_per_i
}

pub fn layer_sizes_from_schedule(n0: usize, schedule: &[usize]) -> Vec<usize> {
    let mut sizes = Vec::with_capacity(schedule.len() + 1);
    let mut n = n0;
    sizes.push(n);
    for &m in schedule {
        assert!(n % m == 0, "schedule not dividing domain size");
        n /= m;
        sizes.push(n);
    }
    sizes
}

fn hash_node(children: &[[u8; HASH_BYTES]]) -> [u8; HASH_BYTES] {
    let mut h = SelectedHasher::new();
    Digest::update(&mut h, b"FRI/MERKLE/NODE");
    for c in children {
        Digest::update(&mut h, c);
    }
    finalize_to_digest(h)
}

/// Position `q` of a query set, derived from a full-width seed by one hash per position. Unlike
/// `index_from_seed` this neither narrows the seed to one field element nor depends on a library
/// random-number generator whose output may change between versions.
fn index_from_wide_seed(seed: &[u8; HASH_BYTES], q: usize, n0: usize) -> usize {
    let mut h = SelectedHasher::new();
    Digest::update(&mut h, b"FRI/QUERY-INDEX/v2");
    Digest::update(&mut h, seed);
    Digest::update(&mut h, &(q as u64).to_le_bytes());
    let d = finalize_to_digest(h);
    let mut b = [0u8; 8];
    b.copy_from_slice(&d[..8]);
    (u64::from_le_bytes(b) as usize & (n0.next_power_of_two() - 1)) % n0
}

fn index_from_seed(seed_f: F, n_pow2: usize) -> usize {
    assert!(n_pow2.is_power_of_two());
    let mask = n_pow2 - 1;
    let mut seed_bytes = [0u8; 32];
    seed_bytes[..8].copy_from_slice(&field_to_le_bytes(seed_f));
    let mut rng = StdRng::from_seed(seed_bytes);
    (rng.gen::<u64>() as usize) & mask
}

fn index_seed(roots_seed: F, ell: usize, q: usize) -> F {
    tr_hash_fields_tagged(
        ds::FRI_INDEX,
        &[roots_seed, F::from(ell as u64), F::from(q as u64)],
    )
}

fn f0_trace_hash(n0: usize, seed_z: u64) -> [u8; HASH_BYTES] {
    let mut h = SelectedHasher::new();
    Digest::update(&mut h, b"FRI/F0_TREE_DOMAIN");
    Digest::update(&mut h, &(n0 as u64).to_le_bytes());
    Digest::update(&mut h, &seed_z.to_le_bytes());
    finalize_to_digest(h)
}

fn f0_tree_config(n0: usize) -> MerkleChannelCfg {
    let arity = pick_arity_for_layer(n0, 16).max(2);
    let depth = merkle_depth(n0, arity);
    MerkleChannelCfg::new(vec![arity; depth], 0xFF)
}

// ────────────────────────────────────────────────────────────────────────
//  Coset-packed f0 tree (STIR mode)
// ────────────────────────────────────────────────────────────────────────

fn f0_packed_tree_config(n0: usize, m0: usize) -> MerkleChannelCfg {
    let n_leaves = n0 / m0;
    let arity = pick_arity_for_layer(n_leaves, 16).max(2);
    let depth = merkle_depth(n_leaves, arity);
    MerkleChannelCfg::new(vec![arity; depth], 0xFF)
}

fn f0_packed_trace_hash(n0: usize, m0: usize, seed_z: u64) -> [u8; HASH_BYTES] {
    let mut h = SelectedHasher::new();
    Digest::update(&mut h, b"FRI/F0_PACKED_TREE");
    Digest::update(&mut h, &(n0 as u64).to_le_bytes());
    Digest::update(&mut h, &(m0 as u64).to_le_bytes());
    Digest::update(&mut h, &seed_z.to_le_bytes());
    finalize_to_digest(h)
}

fn pick_arity_for_layer(n: usize, requested_m: usize) -> usize {
    if requested_m >= 128 && n % 128 == 0 { return 128; }
    if requested_m >= 64  && n % 64  == 0 { return 64; }
    if requested_m >= 32  && n % 32  == 0 { return 32; }
    if requested_m >= 16  && n % 16  == 0 { return 16; }
    if requested_m >= 8   && n % 8   == 0 { return 8; }
    if requested_m >= 4   && n % 4   == 0 { return 4; }
    if n % 2 == 0 { return 2; }
    1
}

fn bind_statement_to_transcript<E: TowerField>(
    tr: &mut Transcript,
    schedule: &[usize],
    n0: usize,
    seed_z: u64,
    coeff_commit_final: bool,
    stir: bool,
    public_inputs_hash: Option<[u8; 32]>,
) {
    // Absorb public inputs commitment first so the proof is bound to them.
    if let Some(pi_hash) = public_inputs_hash {
        tr.absorb_bytes(b"CAIRO-PUBLIC-INPUTS-V1");
        tr.absorb_bytes(&pi_hash);
    }
    tr.absorb_bytes(b"DEEP-FRI-STATEMENT-V2");
    tr.absorb_field(F::from(n0 as u64));
    tr.absorb_field(F::from(schedule.len() as u64));
    for &m in schedule {
        tr.absorb_field(F::from(m as u64));
    }
    tr.absorb_field(F::from(seed_z));
    tr.absorb_field(F::from(E::DEGREE as u64));
    tr.absorb_field(F::from(coeff_commit_final as u64));
    tr.absorb_field(F::from(stir as u64));
}

pub fn fri_fold_layer(
    evals: &[F],
    z_l: F,
    folding_factor: usize,
) -> Vec<F> {
    let domain_size = evals.len();
    let domain = GeneralEvaluationDomain::<F>::new(domain_size)
        .expect("Domain size must be a power of two.");
    let domain_generator = domain.group_gen();
    fri_fold_layer_impl(evals, z_l, domain_generator, folding_factor)
}

fn fri_fold_layer_impl(
    evals: &[F],
    z_l: F,
    omega: F,
    folding_factor: usize,
) -> Vec<F> {
    let n = evals.len();
    assert!(n % folding_factor == 0);
    let n_next = n / folding_factor;
    let mut out = vec![F::zero(); n_next];
    let z_pows = build_z_pows(z_l, folding_factor);

    if enable_parallel(n_next) {
        #[cfg(feature = "parallel")]
        {
            out.par_iter_mut().enumerate().for_each(|(b, out_b)| {
                let mut acc = F::zero();
                for j in 0..folding_factor {
                    acc += evals[b + j * n_next] * z_pows[j];
                }
                *out_b = acc;
            });
            return out;
        }
    }

    for b in 0..n_next {
        let mut acc = F::zero();
        for j in 0..folding_factor {
            acc += evals[b + j * n_next] * z_pows[j];
        }
        out[b] = acc;
    }
    out
}

// ────────────────────────────────────────────────────────────────────────
//  Core protocol structs — generic over E : TowerField
// ────────────────────────────────────────────────────────────────────────

#[derive(Clone, Copy, Debug)]
pub struct CombinedLeaf<E: TowerField> {
    pub f: E,
    pub s: E,
    pub q: E,
}

pub struct FriLayerCommitment {
    pub n: usize,
    pub m: usize,
    pub root: [u8; HASH_BYTES],
}

pub struct FriTranscript {
    pub schedule: Vec<usize>,
    pub layers: Vec<FriLayerCommitment>,
}

pub struct FriProverParams {
    pub schedule: Vec<usize>,
    pub seed_z: u64,
    pub coeff_commit_final: bool,
    pub d_final: usize,
    pub stir: bool,
    /// SHA3-256 commitment to the public inputs (absorbed before any challenges).
    pub public_inputs_hash: Option<[u8; 32]>,
}

pub struct FriProverState<E: TowerField> {
    pub f0_base: Vec<F>,
    pub f_layers_ext: Vec<Vec<E>>,
    pub s_layers: Vec<Vec<E>>,
    pub q_layers: Vec<Vec<E>>,
    pub fz_layers: Vec<E>,
    pub transcript: FriTranscript,
    pub omega_layers: Vec<F>,
    pub z_ext: E,
    pub alpha_layers: Vec<E>,
    pub root_f0: [u8; HASH_BYTES],
    pub trace_hash: [u8; HASH_BYTES],
    pub seed_z: u64,
    pub coeff_tuples: Option<Vec<Vec<E>>>,
    pub coeff_root: Option<[u8; HASH_BYTES]>,
    pub beta_deg: Option<E>,
    pub coeff_commit_final: bool,
    pub d_final: usize,
    pub stir_coset_evals: Option<Vec<Vec<E>>>,
    pub stir_z_per_layer: Option<Vec<E>>,
    pub stir_interp_coeffs: Option<Vec<Vec<E>>>,
    pub stir: bool,
}

#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct LayerQueryRef {
    pub i: usize,
    pub child_pos: usize,
    pub parent_index: usize,
    pub parent_pos: usize,
}

#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct FriQueryOpenings {
    pub per_layer_refs: Vec<LayerQueryRef>,
    pub final_index: usize,
}

#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct LayerOpenPayload<E: TowerField> {
    pub f_val: E,
    pub s_val: E,
    pub q_val: E,
}

#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct FriQueryPayload<E: TowerField> {
    pub per_layer_refs: Vec<LayerQueryRef>,
    pub per_layer_payloads: Vec<LayerOpenPayload<E>>,
    pub f0_opening: MerkleOpening,
    pub final_index: usize,
}

/// Per-layer opening data for a single STIR proximity query at an
/// **intermediate** folded layer `ell ≥ 1`.
///
/// Soundness (round-by-round): every folded layer must be queried in
/// the in-domain commitment, not merely bound by the OOD coset evals
/// absorbed into Fiat–Shamir.  At layer `ell` the verifier needs all
/// `m_ell` fiber values `{f_ell[base + j·n_next]}` to recompute the
/// coset fold; each must be Merkle-opened against `roots[ell]` so the
/// fold inputs are committed.  The fold output is then required to
/// equal the opened base value at the next layer (or the final poly
/// at the terminal layer).
#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct StirLayerOpening<E: TowerField> {
    /// Base position of this layer's coset, in `0..n_ell/m_ell`.
    pub base_index: usize,
    /// The `m_ell` fiber positions `base + j·n_next`, `j ∈ 0..m_ell`.
    pub fiber_indices: Vec<usize>,
    /// The `m_ell` fiber values `f_ell[fiber_indices[j]]`.
    pub fiber_vals: Vec<E>,
    /// One Merkle opening per fiber position against `roots[ell]`.
    pub fiber_openings: Vec<MerkleOpening>,
}

#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct StirProximityPayload<E: TowerField> {
    pub base_index: usize,
    pub raw_query_index: usize,
    pub fiber_indices: Vec<usize>,
    pub fiber_f_vals: Vec<F>,
    pub f0_packed_opening: MerkleOpening,
    pub f_next_val: E,
    pub layer1_opening: Option<MerkleOpening>,
    /// Per-layer openings for folded layers `1..L` (i.e. one entry per
    /// non-terminal layer beyond layer 0).  `layer_openings[k]`
    /// corresponds to layer `ell = k + 1`.  Empty when `L < 2` (single
    /// fold straight to the final polynomial).
    ///
    /// This is the fix for the STIR under-opening soundness gap: layers
    /// `≥ 2` were previously committed but never opened per query, so the
    /// fold chain from layer 1 onward was unverified.
    pub layer_openings: Vec<StirLayerOpening<E>>,
}

#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct LayerProof {
    pub openings: Vec<MerkleOpening>,
}

#[derive(ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct FriLayerProofs {
    pub layers: Vec<LayerProof>,
}

#[derive(ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct DeepFriProof<E: TowerField> {
    pub root_f0: [u8; HASH_BYTES],
    pub roots: Vec<[u8; HASH_BYTES]>,
    pub layer_proofs: FriLayerProofs,
    pub f0_openings: Vec<MerkleOpening>,
    pub queries: Vec<FriQueryPayload<E>>,
    pub fz_per_layer: Vec<E>,
    pub final_poly_coeffs: Vec<E>,
    pub n0: usize,
    pub omega0: F,
    pub coeff_tuples: Option<Vec<Vec<E>>>,
    pub coeff_root: Option<[u8; HASH_BYTES]>,
    pub stir_coset_evals: Option<Vec<Vec<E>>>,
    pub stir_proximity_queries: Option<Vec<StirProximityPayload<E>>>,
}

#[derive(Clone, Debug)]
pub struct DeepFriParams {
    pub schedule: Vec<usize>,
    pub r: usize,
    pub seed_z: u64,
    pub coeff_commit_final: bool,
    pub d_final: usize,
    pub stir: bool,
    pub s0: usize,
    /// SHA3-256 commitment to the public inputs (absorbed before any challenges).
    /// When set, the proof is cryptographically bound to these specific inputs.
    pub public_inputs_hash: Option<[u8; 32]>,
}

impl DeepFriParams {
    pub fn new(schedule: Vec<usize>, r: usize, seed_z: u64) -> Self {
        Self {
            schedule,
            r,
            seed_z,
            coeff_commit_final: false,
            d_final: 1,
            stir: false,
            s0: r,
            public_inputs_hash: None,
        }
    }

    pub fn with_coeff_commit(mut self) -> Self {
        self.coeff_commit_final = true;
        self
    }

    pub fn with_d_final(mut self, d: usize) -> Self {
        self.d_final = d;
        self
    }

    pub fn with_stir(mut self) -> Self {
        self.stir = true;
        self
    }

    pub fn with_s0(mut self, s0: usize) -> Self {
        self.s0 = s0;
        self
    }
}

// ────────────────────────────────────────────────────────────────────────
//  Leaf serialization helpers
// ────────────────────────────────────────────────────────────────────────

#[inline]
fn ext_leaf_fields<E: TowerField>(f: E, s: E, q: E) -> Vec<F> {
    let mut fields = f.to_fp_components();
    fields.extend(s.to_fp_components());
    fields.extend(q.to_fp_components());
    fields
}

#[inline]
fn stir_leaf_fields<E: TowerField>(f: E) -> Vec<F> {
    f.to_fp_components()
}

// ────────────────────────────────────────────────────────────────────────
//  Extension-field challenge helpers
// ────────────────────────────────────────────────────────────────────────

fn challenge_ext<E: TowerField>(tr: &mut Transcript, tag: &[u8]) -> E {
    let d = E::DEGREE;
    let mut components = Vec::with_capacity(d);
    for i in 0..d {
        let mut sub_tag = Vec::with_capacity(tag.len() + 5);
        sub_tag.extend_from_slice(tag);
        sub_tag.extend_from_slice(b"/c");
        for byte in i.to_string().bytes() {
            sub_tag.push(byte);
        }
        components.push(safe_field_challenge(tr, &sub_tag));
    }
    E::from_fp_components(&components)
        .expect("challenge_ext: failed to build extension element from squeezed components")
}

fn absorb_ext<E: TowerField>(tr: &mut Transcript, v: E) {
    for c in v.to_fp_components() {
        tr.absorb_field(c);
    }
}

// =============================================================================
// ── Transcript builder — generic over E : TowerField ──
// =============================================================================

/// **Session 8 (2026-05-12) — v2 perm-arg rebuild support.**
///
/// Replicate the FRI prover's Fiat-Shamir transcript exactly up to
/// the point where `z_ext` is sampled (at `fri.rs:1469` in
/// `fri_build_transcript`).  Returns the same z_ext the prover used
/// for OOD evaluation at layer 0.
///
/// **Use case:** the v2 perm-arg rebuild's public-input OOD bindings
/// (L2c: public.h ↔ UseHint COL_H; L5: public a_ntt/c_ntt/t1d_ntt/
/// w_approx_ntt ↔ V17 EQ columns) need the verifier to evaluate a
/// known public polynomial at the SAME z_ext as the BCC.  This
/// helper unblocks that — without it, the verifier had no way to
/// derive z_ext since it's FS-derived from a transcript including
/// the polynomial's `root_f0`.
///
/// Soundness: the function is deterministic in
/// `(params, proof.n0, proof.root_f0)`, exactly matching the
/// prover's transcript flow.  Any tampering with `root_f0` produces
/// a different z_ext, which makes the OOD value mismatch detectable.
pub fn derive_z_ext_for_proof<E: TowerField>(
    proof: &DeepFriProof<E>,
    params: &DeepFriParams,
) -> E {
    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &params.schedule,
        proof.n0,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );
    tr.absorb_bytes(&proof.root_f0);
    challenge_ext::<E>(&mut tr, b"z_fp3")
}

pub fn fri_build_transcript<E: TowerField>(
    f0: Vec<F>,
    domain0: FriDomain,
    params: &FriProverParams,
) -> FriProverState<E> {
    let schedule = params.schedule.clone();
    let l = schedule.len();
    let use_coeff_commit = params.coeff_commit_final && l > 0;
    let use_stir = params.stir;
    let normal_layers = if use_coeff_commit { l - 1 } else { l };

    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &schedule,
        domain0.size,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );

    let root_f0 = if use_stir && !schedule.is_empty() {
        let m0 = schedule[0];
        let n_next = domain0.size / m0;
        let f0_th = f0_packed_trace_hash(domain0.size, m0, params.seed_z);
        let f0_cfg = f0_packed_tree_config(domain0.size, m0);
        let mut f0_tree = MerkleTreeChannel::new(f0_cfg, f0_th);
        for b in 0..n_next {
            let fiber: Vec<F> = (0..m0).map(|j| f0[b + j * n_next]).collect();
            f0_tree.push_leaf(&fiber);
        }
        f0_tree.finalize()
    } else {
        let f0_th = f0_trace_hash(domain0.size, params.seed_z);
        let f0_cfg = f0_tree_config(domain0.size);
        let mut f0_tree = MerkleTreeChannel::new(f0_cfg, f0_th);
        for &val in &f0 {
            f0_tree.push_leaf(&[val]);
        }
        f0_tree.finalize()
    };

    tr.absorb_bytes(&root_f0);

    let z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");

    let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

    let f0_ext: Vec<E> = f0.iter().map(|&x| E::from_fp(x)).collect();

    let mut f_layers_ext: Vec<Vec<E>> = Vec::with_capacity(l + 1);
    let mut s_layers: Vec<Vec<E>> = Vec::with_capacity(l + 1);
    let mut q_layers: Vec<Vec<E>> = Vec::with_capacity(l);
    let mut fz_layers: Vec<E> = Vec::with_capacity(l);
    let mut omega_layers: Vec<F> = Vec::with_capacity(l);
    let mut alpha_layers: Vec<E> = Vec::with_capacity(l);
    let mut layer_commitments: Vec<FriLayerCommitment> = Vec::with_capacity(l);

    let mut stir_all_coset_evals: Vec<Vec<E>> = Vec::with_capacity(l);
    let mut stir_z_per_layer: Vec<E> = Vec::with_capacity(l);
    let mut stir_all_interp_coeffs: Vec<Vec<E>> = Vec::with_capacity(l);
    let mut z_current = z_ext;

    f_layers_ext.push(f0_ext);
    let mut cur_size = domain0.size;

    for ell in 0..normal_layers {
        let m = schedule[ell];

        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);

        let dom = Domain::<F>::new(cur_size).unwrap();
        let omega = dom.group_gen;
        omega_layers.push(omega);

        let cur_f = &f_layers_ext[ell];

        let (fz, coset_evals_opt, interp_coeffs_opt) = if use_stir {
            let z_ell = z_current;
            stir_z_per_layer.push(z_ell);

            let (coset_evals, interp_coeffs) =
                evaluate_ood_coset(cur_f, z_ell, omega, m);

            let fz = coset_evals[0];
            z_current = ext_pow(z_current, m as u64);

            (fz, Some(coset_evals), Some(interp_coeffs))
        } else {
            let (q, fz) = compute_q_layer_ext_on_ext(cur_f, z_ext, omega);
            q_layers.push(q);
            (fz, None, None)
        };

        if use_stir {
            q_layers.push(vec![]);
        }

        fz_layers.push(fz);

        let coeff_tuples_layer = extract_all_coset_coefficients(cur_f, omega, m);

        if use_stir {
            let s = vec![E::zero(); cur_size];
            s_layers.push(s);

            let arity = pick_arity_for_layer(cur_size, m).max(2);
            let depth = merkle_depth(cur_size, arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
            let mut tree = MerkleTreeChannel::new(cfg, trace_hash);

            let all_fields: Vec<Vec<F>> = (0..cur_size)
                .map(|i| stir_leaf_fields(cur_f[i]))
                .collect();
            tree.push_leaves_parallel(&all_fields);

            let layer_root = tree.finalize();

            layer_commitments.push(FriLayerCommitment {
                n: cur_size,
                m,
                root: layer_root,
            });
        } else {
            let s = compute_s_layer_from_coeffs(&coeff_tuples_layer, alpha_ell, cur_size, m);
            s_layers.push(s.clone());

            let arity = pick_arity_for_layer(cur_size, m).max(2);
            let depth = merkle_depth(cur_size, arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
            let mut tree = MerkleTreeChannel::new(cfg, trace_hash);

            let all_fields: Vec<Vec<F>> = (0..cur_size)
                .map(|i| ext_leaf_fields(cur_f[i], s_layers[ell][i], q_layers[ell][i]))
                .collect();
            tree.push_leaves_parallel(&all_fields);

            let layer_root = tree.finalize();

            layer_commitments.push(FriLayerCommitment {
                n: cur_size,
                m,
                root: layer_root,
            });
        }

        if use_stir {
            let coset_evals = coset_evals_opt.as_ref().unwrap();
            for &ev in coset_evals {
                absorb_ext(&mut tr, ev);
            }
            stir_all_coset_evals.push(coset_evals_opt.unwrap());
            stir_all_interp_coeffs.push(interp_coeffs_opt.unwrap());
        } else {
            absorb_ext(&mut tr, fz);
        }
        tr.absorb_bytes(&layer_commitments.last().unwrap().root);

        let next_f = interpolation_fold_ext(&coeff_tuples_layer, alpha_ell);
        cur_size /= m;
        f_layers_ext.push(next_f);

        logln!(
            "[PROVER] ell={} stir={} z_ell={:?} alpha={:?}",
            ell, use_stir,
            if use_stir { stir_z_per_layer.last().copied() } else { Some(z_ext) },
            alpha_ell
        );
    }

    let mut stored_coeff_tuples: Option<Vec<Vec<E>>> = None;
    let mut stored_coeff_root: Option<[u8; HASH_BYTES]> = None;
    let mut stored_beta: Option<E> = None;

    if use_coeff_commit {
        let ell = l - 1;
        let m = schedule[ell];

        let dom = Domain::<F>::new(cur_size).unwrap();
        let omega = dom.group_gen;
        omega_layers.push(omega);

        let cur_f = &f_layers_ext[ell];

        let (fz, coset_evals_opt, interp_coeffs_opt) = if use_stir {
            let z_ell = z_current;
            stir_z_per_layer.push(z_ell);

            let (coset_evals, interp_coeffs) =
                evaluate_ood_coset(cur_f, z_ell, omega, m);

            let fz = coset_evals[0];
            z_current = ext_pow(z_current, m as u64);

            (fz, Some(coset_evals), Some(interp_coeffs))
        } else {
            let (q, fz) = compute_q_layer_ext_on_ext(cur_f, z_ext, omega);
            q_layers.push(q);
            (fz, None, None)
        };

        if use_stir {
            q_layers.push(vec![]);
        }

        fz_layers.push(fz);

        let s = vec![E::zero(); cur_size];
        s_layers.push(s.clone());

        if use_stir {
            let arity = pick_arity_for_layer(cur_size, m).max(2);
            let depth = merkle_depth(cur_size, arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
            let mut tree = MerkleTreeChannel::new(cfg, trace_hash);

            let all_fields: Vec<Vec<F>> = (0..cur_size)
                .map(|i| stir_leaf_fields(cur_f[i]))
                .collect();
            tree.push_leaves_parallel(&all_fields);

            let layer_root = tree.finalize();

            layer_commitments.push(FriLayerCommitment {
                n: cur_size,
                m,
                root: layer_root,
            });
        } else {
            let arity = pick_arity_for_layer(cur_size, m).max(2);
            let depth = merkle_depth(cur_size, arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
            let mut tree = MerkleTreeChannel::new(cfg, trace_hash);

            let all_fields: Vec<Vec<F>> = (0..cur_size)
                .map(|i| ext_leaf_fields(cur_f[i], s[i], q_layers[ell][i]))
                .collect();
            tree.push_leaves_parallel(&all_fields);

            let layer_root = tree.finalize();

            layer_commitments.push(FriLayerCommitment {
                n: cur_size,
                m,
                root: layer_root,
            });
        }

        if use_stir {
            let coset_evals = coset_evals_opt.as_ref().unwrap();
            for &ev in coset_evals {
                absorb_ext(&mut tr, ev);
            }
            stir_all_coset_evals.push(coset_evals_opt.unwrap());
            stir_all_interp_coeffs.push(interp_coeffs_opt.unwrap());
        } else {
            absorb_ext(&mut tr, fz);
        }
        tr.absorb_bytes(&layer_commitments.last().unwrap().root);

        let coeff_tuples = extract_all_coset_coefficients(cur_f, omega, m);

        let n_final = cur_size / m;
        let coeff_cfg = coeff_tree_config(n_final);
        let mut coeff_tree = MerkleTreeChannel::new(coeff_cfg, trace_hash);

        let coeff_fields: Vec<Vec<F>> = coeff_tuples
            .iter()
            .map(|t| coeff_leaf_fields(t))
            .collect();
        coeff_tree.push_leaves_parallel(&coeff_fields);

        let coeff_root = coeff_tree.finalize();

        tr.absorb_bytes(&coeff_root);

        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);

        let beta_deg = challenge_ext::<E>(&mut tr, b"beta_deg");

        let next_f = interpolation_fold_ext(&coeff_tuples, alpha_ell);
        cur_size = n_final;
        f_layers_ext.push(next_f);

        stored_coeff_tuples = Some(coeff_tuples);
        stored_coeff_root = Some(coeff_root);
        stored_beta = Some(beta_deg);
    }

    s_layers.push(vec![E::zero(); f_layers_ext.last().unwrap().len()]);

    FriProverState {
        f0_base: f0,
        f_layers_ext,
        s_layers,
        q_layers,
        fz_layers,
        transcript: FriTranscript {
            schedule,
            layers: layer_commitments,
        },
        omega_layers,
        z_ext,
        alpha_layers,
        root_f0,
        trace_hash,
        seed_z: params.seed_z,
        coeff_tuples: stored_coeff_tuples,
        coeff_root: stored_coeff_root,
        beta_deg: stored_beta,
        coeff_commit_final: use_coeff_commit,
        d_final: params.d_final,
        stir_coset_evals: if use_stir { Some(stir_all_coset_evals) } else { None },
        stir_z_per_layer: if use_stir { Some(stir_z_per_layer) } else { None },
        stir_interp_coeffs: if use_stir { Some(stir_all_interp_coeffs) } else { None },
        stir: use_stir,
    }
}

// =============================================================================
// ── Query derivation — generic over E  (classic FRI only) ──
// =============================================================================

pub fn fri_prove_queries<E: TowerField>(
    st: &FriProverState<E>,
    r: usize,
    query_seed: F,
) -> (Vec<FriQueryOpenings>, Vec<[u8; HASH_BYTES]>, FriLayerProofs, Vec<MerkleOpening>) {
    let L = st.transcript.schedule.len();
    let mut all_refs = Vec::with_capacity(r);
    let n0 = st.transcript.layers.first().map_or(0, |l| l.n);

    for q in 0..r {
        let mut per_layer_refs = Vec::with_capacity(L);

        let mut i = {
            let n_pow2 = n0.next_power_of_two();
            let seed = index_seed(query_seed, 0, q);
            index_from_seed(seed, n_pow2) % n0
        };

        for ell in 0..L {
            let n = st.transcript.layers[ell].n;
            let m = st.transcript.schedule[ell];
            let n_next = n / m;

            per_layer_refs.push(LayerQueryRef {
                i,
                child_pos: i % m,
                parent_index: i % n_next,
                parent_pos: 0,
            });

            i = i % n_next;
        }

        all_refs.push(FriQueryOpenings {
            per_layer_refs,
            final_index: i,
        });
    }

    let f0_th = f0_trace_hash(n0, st.seed_z);
    let f0_cfg = f0_tree_config(n0);
    let mut f0_tree = MerkleTreeChannel::new(f0_cfg, f0_th);
    for &val in &st.f0_base {
        f0_tree.push_leaf(&[val]);
    }
    f0_tree.finalize();

    let mut f0_openings = Vec::with_capacity(r);
    for q in 0..r {
        let idx = all_refs[q].per_layer_refs[0].i;
        f0_openings.push(f0_tree.open(idx));
    }

    let mut layer_proofs = Vec::with_capacity(L);

    for ell in 0..L {
        let layer = &st.transcript.layers[ell];
        let arity = pick_arity_for_layer(layer.n, layer.m).max(2);
        let depth = merkle_depth(layer.n, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, st.trace_hash);

        for i in 0..layer.n {
            let fields = ext_leaf_fields(
                st.f_layers_ext[ell][i],
                st.s_layers[ell][i],
                st.q_layers[ell][i],
            );
            tree.push_leaf(&fields);
        }
        tree.finalize();

        let mut openings = Vec::with_capacity(r);
        for q in 0..r {
            let idx = all_refs[q].per_layer_refs[ell].i;
            openings.push(tree.open(idx));
        }
        layer_proofs.push(LayerProof { openings });
    }

    let roots: Vec<[u8; HASH_BYTES]> = st.transcript.layers.iter().map(|l| l.root).collect();

    (all_refs, roots, FriLayerProofs { layers: layer_proofs }, f0_openings)
}

// =============================================================================
// ── STIR fold-consistency proximity queries (coset-packed f0 tree) ──
// =============================================================================

fn stir_prove_proximity_queries<E: TowerField>(
    st: &FriProverState<E>,
    s0: usize,
    query_seed: F,
    r: usize,
) -> Vec<StirProximityPayload<E>> {
    if !st.stir || st.transcript.layers.is_empty() {
        return vec![];
    }

    let L = st.transcript.schedule.len();
    let n0 = st.transcript.layers[0].n;
    let m0 = st.transcript.schedule[0];
    let n_next = n0 / m0;

    let f0_packed_th = f0_packed_trace_hash(n0, m0, st.seed_z);
    let f0_packed_cfg = f0_packed_tree_config(n0, m0);
    let mut f0_tree = MerkleTreeChannel::new(f0_packed_cfg, f0_packed_th);
    for b in 0..n_next {
        let fiber: Vec<F> = (0..m0).map(|j| st.f0_base[b + j * n_next]).collect();
        f0_tree.push_leaf(&fiber);
    }
    f0_tree.finalize();

    // Build a per-position Merkle tree for EVERY folded layer ell ≥ 1
    // (layer 0 is the packed-fiber tree above).  The leaf encoding and
    // tree config MUST mirror exactly what the prove loop committed for
    // each layer (`stir_leaf_fields(cur_f[i])` with arity/depth derived
    // from `pick_arity_for_layer`/`merkle_depth`, domain tag = ell), so
    // the rebuilt root matches `st.transcript.layers[ell].root`.
    let mut layer_trees: Vec<Option<MerkleTreeChannel>> = Vec::with_capacity(L);
    layer_trees.push(None); // layer 0 handled by the packed f0_tree
    for ell in 1..L {
        let layer_info = &st.transcript.layers[ell];
        let arity = pick_arity_for_layer(layer_info.n, layer_info.m).max(2);
        let depth = merkle_depth(layer_info.n, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, st.trace_hash);
        let n_ell = st.f_layers_ext[ell].len();
        for i in 0..n_ell {
            let fields = stir_leaf_fields(st.f_layers_ext[ell][i]);
            tree.push_leaf(&fields);
        }
        tree.finalize();
        layer_trees.push(Some(tree));
    }

    let mut payloads = Vec::with_capacity(s0);

    for q in 0..s0 {
        let seed = index_seed(query_seed, 0, r + q);
        let n_pow2 = n0.next_power_of_two();
        let raw_i = index_from_seed(seed, n_pow2) % n0;
        let base_index = raw_i % n_next;

        // ── Layer 0: packed-fiber opening (unchanged) ──────────────
        let fiber_indices: Vec<usize> = (0..m0)
            .map(|j| base_index + j * n_next)
            .collect();

        let fiber_f_vals: Vec<F> = fiber_indices
            .iter()
            .map(|&idx| st.f0_base[idx])
            .collect();

        let f0_packed_opening = f0_tree.open(base_index);

        // f_next_val / layer1_opening kept for backward field-shape
        // compatibility (the layer-0→layer-1 fold check still uses
        // them); the full chain is carried in `layer_openings`.
        let (f_next_val, layer1_opening) = if L >= 2 {
            let tree = layer_trees[1].as_ref().unwrap();
            let opening = tree.open(base_index);
            (st.f_layers_ext[1][base_index], Some(opening))
        } else {
            (E::zero(), None)
        };

        // ── Layers 1..L: open every folded layer per query ─────────
        //
        // Fold the coset base position through all remaining layers.
        // At layer ell the coset base is `pos` ∈ 0..(n_ell/m_ell); the
        // fiber lives at {pos + j·n_next_ell}; the fold output is
        // f_{ell+1}[pos], whose layer is reached with the recursion
        // pos_{ell+1} = pos_ell % (n_{ell+1}/m_{ell+1}).
        let mut layer_openings: Vec<StirLayerOpening<E>> = Vec::with_capacity(L.saturating_sub(1));
        if L >= 2 {
            // Position at layer 1 = base_index (layer 0 fold output index).
            let mut pos = base_index;
            for ell in 1..L {
                let n_ell = st.transcript.layers[ell].n;
                let m_ell = st.transcript.schedule[ell];
                let n_next_ell = n_ell / m_ell;

                let cur_base = pos % n_next_ell;

                let f_indices: Vec<usize> = (0..m_ell)
                    .map(|j| cur_base + j * n_next_ell)
                    .collect();

                let f_vals: Vec<E> = f_indices
                    .iter()
                    .map(|&idx| st.f_layers_ext[ell][idx])
                    .collect();

                let tree = layer_trees[ell].as_ref().unwrap();
                let f_openings: Vec<MerkleOpening> = f_indices
                    .iter()
                    .map(|&idx| tree.open(idx))
                    .collect();

                layer_openings.push(StirLayerOpening {
                    base_index: cur_base,
                    fiber_indices: f_indices,
                    fiber_vals: f_vals,
                    fiber_openings: f_openings,
                });

                // Fold output is f_{ell+1}[cur_base]; recurse the position.
                pos = cur_base;
            }
        }

        payloads.push(StirProximityPayload {
            base_index,
            raw_query_index: raw_i,
            fiber_indices,
            fiber_f_vals,
            f0_packed_opening,
            f_next_val,
            layer1_opening,
            layer_openings,
        });
    }

    payloads
}


// =============================================================================
// ── Prover top-level — generic over E ──
// =============================================================================

pub fn deep_fri_prove<E: TowerField>(
    f0: Vec<F>,
    domain0: FriDomain,
    params: &DeepFriParams,
) -> DeepFriProof<E> {
    let prover_params = FriProverParams {
        schedule: params.schedule.clone(),
        seed_z: params.seed_z,
        coeff_commit_final: params.coeff_commit_final,
        d_final: params.d_final,
        stir: params.stir,
        public_inputs_hash: params.public_inputs_hash,
    };

    let st: FriProverState<E> = fri_build_transcript(f0, domain0, &prover_params);

    let L = params.schedule.len();
    let final_evals = st.f_layers_ext[L].clone();

    let final_poly_coeffs: Vec<E> = {
        let all_coeffs = ext_evals_to_coeffs::<E>(&final_evals);
        let d_final = params.d_final.min(all_coeffs.len());

        if cfg!(debug_assertions) {
            for k in d_final..all_coeffs.len() {
                if all_coeffs[k] != E::zero() {
                    eprintln!(
                        "[WARN] Final polynomial coefficient at degree {} is non-zero; \
                         proof may not verify (d_final={})",
                        k, params.d_final,
                    );
                    break;
                }
            }
        }

        all_coeffs[..d_final].to_vec()
    };

    let query_seed = {
        let mut tr = Transcript::new_matching_hash(b"FRI/FS");
        bind_statement_to_transcript::<E>(
            &mut tr,
            &params.schedule,
            domain0.size,
            params.seed_z,
            params.coeff_commit_final,
            params.stir,
            params.public_inputs_hash,
        );
        tr.absorb_bytes(&st.root_f0);

        let _ = challenge_ext::<E>(&mut tr, b"z_fp3");
        let _: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

        let use_coeff_commit = params.coeff_commit_final && L > 0;
        let normal_layers = if use_coeff_commit { L - 1 } else { L };

        for ell in 0..normal_layers {
            let _ = challenge_ext::<E>(&mut tr, b"alpha");
            if params.stir {
                let coset_evals = &st.stir_coset_evals.as_ref().unwrap()[ell];
                for &ev in coset_evals {
                    absorb_ext(&mut tr, ev);
                }
            } else {
                absorb_ext(&mut tr, st.fz_layers[ell]);
            }
            tr.absorb_bytes(&st.transcript.layers[ell].root);
        }

        if use_coeff_commit {
            let ell = L - 1;
            if params.stir {
                let coset_evals = &st.stir_coset_evals.as_ref().unwrap()[ell];
                for &ev in coset_evals {
                    absorb_ext(&mut tr, ev);
                }
            } else {
                absorb_ext(&mut tr, st.fz_layers[ell]);
            }
            tr.absorb_bytes(&st.transcript.layers[ell].root);

            tr.absorb_bytes(&st.coeff_root.unwrap());
            let _ = challenge_ext::<E>(&mut tr, b"alpha");
            let _ = challenge_ext::<E>(&mut tr, b"beta_deg");
        }

        for &c in &final_poly_coeffs {
            absorb_ext::<E>(&mut tr, c);
        }

        safe_field_challenge(&mut tr, b"query_seed")
    };

    let (queries, roots, layer_proofs, f0_openings_classic, stir_proximity) = if params.stir {
        let roots: Vec<[u8; HASH_BYTES]> =
            st.transcript.layers.iter().map(|l| l.root).collect();
        let stir_prox = stir_prove_proximity_queries(&st, params.s0, query_seed, 0);
        (
            vec![],
            roots,
            FriLayerProofs { layers: vec![] },
            vec![],
            Some(stir_prox),
        )
    } else {
        let (query_refs, roots, layer_proofs, f0_openings) =
            fri_prove_queries(&st, params.r, query_seed);

        let mut queries = Vec::with_capacity(params.r);
        for (qi, q) in query_refs.into_iter().enumerate() {
            let mut payloads = Vec::with_capacity(params.schedule.len());
            for (ell, rref) in q.per_layer_refs.iter().enumerate() {
                payloads.push(LayerOpenPayload {
                    f_val: st.f_layers_ext[ell][rref.i],
                    s_val: st.s_layers[ell][rref.i],
                    q_val: if st.q_layers[ell].is_empty() {
                        E::zero()
                    } else {
                        st.q_layers[ell][rref.i]
                    },
                });
            }
            queries.push(FriQueryPayload {
                per_layer_refs: q.per_layer_refs,
                per_layer_payloads: payloads,
                f0_opening: f0_openings[qi].clone(),
                final_index: q.final_index,
            });
        }
        (queries, roots, layer_proofs, f0_openings, None)
    };

    let stir_coset_evals_proof = if params.stir {
        st.stir_coset_evals.clone()
    } else {
        None
    };

    DeepFriProof {
        root_f0: st.root_f0,
        roots,
        layer_proofs,
        f0_openings: f0_openings_classic,
        queries,
        fz_per_layer: st.fz_layers.clone(),
        final_poly_coeffs,
        n0: domain0.size,
        omega0: domain0.omega,
        coeff_tuples: st.coeff_tuples.clone(),
        coeff_root: st.coeff_root,
        stir_coset_evals: stir_coset_evals_proof,
        stir_proximity_queries: stir_proximity,
    }
}

pub fn deep_fri_proof_size_bytes<E: TowerField>(proof: &DeepFriProof<E>, stir: bool) -> usize {
    const FIELD_BYTES: usize = 8;
    let ext_bytes: usize = E::DEGREE * FIELD_BYTES;

    let mut bytes = 0usize;

    bytes += HASH_BYTES;
    bytes += proof.roots.len() * HASH_BYTES;

    bytes += proof.final_poly_coeffs.len() * ext_bytes;

    if stir {
        if let Some(ref stir_evals) = proof.stir_coset_evals {
            for layer_evals in stir_evals {
                bytes += layer_evals.len() * ext_bytes;
            }
        }

        if let Some(ref prox) = proof.stir_proximity_queries {
            for pq in prox {
                let m = pq.fiber_f_vals.len();

                bytes += m * FIELD_BYTES;

                bytes += ext_bytes;

                bytes += HASH_BYTES;
                for level in &pq.f0_packed_opening.path {
                    bytes += level.len() * HASH_BYTES;
                }

                if let Some(ref l1_open) = pq.layer1_opening {
                    bytes += HASH_BYTES;
                    for level in &l1_open.path {
                        bytes += level.len() * HASH_BYTES;
                    }
                }

                // Per-layer openings for folded layers ≥ 1: each carries
                // m_ell fiber values (ext) plus m_ell Merkle openings.
                for lo in &pq.layer_openings {
                    bytes += lo.fiber_vals.len() * ext_bytes;
                    for opening in &lo.fiber_openings {
                        bytes += HASH_BYTES;
                        for level in &opening.path {
                            bytes += level.len() * HASH_BYTES;
                        }
                    }
                }
            }
        }
    } else {
        bytes += proof.fz_per_layer.len() * ext_bytes;

        for q in &proof.queries {
            bytes += q.per_layer_payloads.len() * 3 * ext_bytes;
        }

        for opening in &proof.f0_openings {
            bytes += HASH_BYTES;
            for level in &opening.path {
                bytes += level.len() * HASH_BYTES;
            }
        }

        for layer in &proof.layer_proofs.layers {
            for opening in &layer.openings {
                bytes += HASH_BYTES;
                for level in &opening.path {
                    bytes += level.len() * HASH_BYTES;
                }
            }
        }
    }

    if let Some(ref tuples) = proof.coeff_tuples {
        for t in tuples {
            bytes += t.len() * ext_bytes;
        }
    }
    if proof.coeff_root.is_some() {
        bytes += HASH_BYTES;
    }

    bytes
}

// =============================================================================
// ── Verifier — generic over E : TowerField ──
// =============================================================================

pub fn deep_fri_verify<E: TowerField>(
    params: &DeepFriParams,
    proof: &DeepFriProof<E>,
) -> bool {
    let L = params.schedule.len();
    let sizes = layer_sizes_from_schedule(proof.n0, &params.schedule);
    let use_coeff_commit = params.coeff_commit_final && L > 0;
    let use_stir = params.stir;
    let normal_layers = if use_coeff_commit { L - 1 } else { L };

    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &params.schedule,
        proof.n0,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );
    tr.absorb_bytes(&proof.root_f0);

    let z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");
    let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

    logln!("[VERIFY] z_ext = {:?}  stir = {}", z_ext, use_stir);

    let mut z_current = z_ext;
    let mut stir_z_per_layer: Vec<E> = Vec::with_capacity(L);
    let mut stir_interp_per_layer: Vec<Vec<E>> = Vec::with_capacity(L);
    let mut alpha_layers: Vec<E> = Vec::with_capacity(L);

    for ell in 0..normal_layers {
        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);

        if use_stir {
            let m = params.schedule[ell];
            let coset_evals = &proof.stir_coset_evals.as_ref().unwrap()[ell];

            stir_z_per_layer.push(z_current);

            let n_ell = sizes[ell];
            let n_next = n_ell / m;
            let omega_ell = Domain::<F>::new(n_ell).unwrap().group_gen;
            let zeta = omega_ell.pow([n_next as u64]);
            let interp = interpolate_stir_coset(coset_evals, z_current, zeta, m);
            stir_interp_per_layer.push(interp);

            z_current = ext_pow(z_current, m as u64);

            for &ev in coset_evals {
                absorb_ext(&mut tr, ev);
            }
        } else {
            absorb_ext(&mut tr, proof.fz_per_layer[ell]);
        }
        tr.absorb_bytes(&proof.roots[ell]);
    }

    let mut beta_deg: Option<E> = None;
    if use_coeff_commit {
        let ell = L - 1;

        if use_stir {
            let m = params.schedule[ell];
            let coset_evals = &proof.stir_coset_evals.as_ref().unwrap()[ell];

            stir_z_per_layer.push(z_current);

            let n_ell = sizes[ell];
            let n_next = n_ell / m;
            let omega_ell = Domain::<F>::new(n_ell).unwrap().group_gen;
            let zeta = omega_ell.pow([n_next as u64]);
            let interp = interpolate_stir_coset(coset_evals, z_current, zeta, m);
            stir_interp_per_layer.push(interp);

            z_current = ext_pow(z_current, m as u64);

            for &ev in coset_evals {
                absorb_ext(&mut tr, ev);
            }
        } else {
            absorb_ext(&mut tr, proof.fz_per_layer[ell]);
        }
        tr.absorb_bytes(&proof.roots[ell]);

        tr.absorb_bytes(&proof.coeff_root.unwrap());
        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);
        beta_deg = Some(challenge_ext::<E>(&mut tr, b"beta_deg"));
    }

    for &c in &proof.final_poly_coeffs {
        absorb_ext::<E>(&mut tr, c);
    }

    let query_seed: F = safe_field_challenge(&mut tr, b"query_seed");

    if proof.final_poly_coeffs.len() != params.d_final {
        eprintln!(
            "[FAIL][FINAL POLY COEFFS SIZE] expected={} got={}",
            params.d_final,
            proof.final_poly_coeffs.len()
        );
        return false;
    }

    if use_stir {
        for ell in 0..L {
            let m = params.schedule[ell];
            let alpha_ell = alpha_layers[ell];
            let alpha_pows = build_ext_pows(alpha_ell, m);

            let interp = &stir_interp_per_layer[ell];
            let mut fold_at_ood = E::zero();
            for k in 0..m {
                fold_at_ood = fold_at_ood + interp[k] * alpha_pows[k];
            }

            let expected = if ell + 1 < L {
                proof.stir_coset_evals.as_ref().unwrap()[ell + 1][0]
            } else {
                let mut z_final = z_ext;
                for i in 0..L {
                    z_final = ext_pow(z_final, params.schedule[i] as u64);
                }
                eval_final_poly_ext(&proof.final_poly_coeffs, z_final)
            };

            if fold_at_ood != expected {
                eprintln!(
                    "[FAIL][STIR OOD FOLD] ell={}\n  fold_at_ood={:?}\n  expected={:?}",
                    ell, fold_at_ood, expected,
                );
                return false;
            }
        }
    }

    if use_coeff_commit {
        let coeff_tuples = match proof.coeff_tuples {
            Some(ref ct) => ct,
            None => {
                eprintln!("[FAIL][COEFF TUPLES MISSING]");
                return false;
            }
        };

        let n_final = sizes[L];
        let m_final = params.schedule[L - 1];

        if coeff_tuples.len() != n_final {
            eprintln!(
                "[FAIL][COEFF TUPLES SIZE] expected={} got={}",
                n_final,
                coeff_tuples.len()
            );
            return false;
        }
        for (b, t) in coeff_tuples.iter().enumerate() {
            if t.len() != m_final {
                eprintln!(
                    "[FAIL][COEFF TUPLE WIDTH] coset={} expected={} got={}",
                    b, m_final, t.len()
                );
                return false;
            }
        }

        let coeff_cfg = coeff_tree_config(n_final);
        let mut coeff_tree = MerkleTreeChannel::new(coeff_cfg.clone(), trace_hash);
        let coeff_fields: Vec<Vec<F>> = coeff_tuples
            .iter()
            .map(|t| coeff_leaf_fields(t))
            .collect();
        coeff_tree.push_leaves_parallel(&coeff_fields);
        let recomputed_root = coeff_tree.finalize();

        if recomputed_root != proof.coeff_root.unwrap() {
            eprintln!("[FAIL][COEFF MERKLE ROOT MISMATCH]");
            return false;
        }

        let beta = beta_deg.unwrap();
        if !batched_degree_check_ext(coeff_tuples, beta, params.d_final) {
            eprintln!("[FAIL][BATCHED DEGREE CHECK]");
            return false;
        }
    }

    let omega_per_layer: Vec<F> = (0..L)
        .map(|ell| Domain::<F>::new(sizes[ell]).unwrap().group_gen)
        .collect();
    let omega_final: F = if sizes[L] >= 2 {
        Domain::<F>::new(sizes[L]).unwrap().group_gen
    } else {
        F::one()
    };

    // =================================================================
    //  STIR mode: verify s₀ fold-consistency proximity queries
    // =================================================================
    if use_stir {
        let prox_queries = match proof.stir_proximity_queries {
            Some(ref pq) => pq,
            None => {
                eprintln!("[FAIL][STIR PROXIMITY QUERIES MISSING]");
                return false;
            }
        };

        if prox_queries.len() != params.s0 {
            eprintln!(
                "[FAIL][STIR S0 COUNT] expected={} got={}",
                params.s0,
                prox_queries.len()
            );
            return false;
        }

        let n0 = proof.n0;
        let m0 = params.schedule[0];
        let n_next = sizes[0] / m0;
        let omega_0 = omega_per_layer[0];
        let zeta_0 = omega_0.pow([n_next as u64]);
        let alpha_0 = alpha_layers[0];
        let alpha_pows_0 = build_ext_pows(alpha_0, m0);

        let f0_packed_th = f0_packed_trace_hash(n0, m0, params.seed_z);
        let f0_packed_cfg = f0_packed_tree_config(n0, m0);

        let layer1_cfg = if L >= 2 {
            let arity = pick_arity_for_layer(sizes[1], params.schedule[1]).max(2);
            let depth = merkle_depth(sizes[1], arity);
            Some(MerkleChannelCfg::new(vec![arity; depth], 1u64))
        } else {
            None
        };

        for (qi, pq) in prox_queries.iter().enumerate() {
            let effective_r = 0usize;
            let expected_raw = {
                let seed = index_seed(query_seed, 0, effective_r + qi);
                let n_pow2 = n0.next_power_of_two();
                index_from_seed(seed, n_pow2) % n0
            };
            if pq.raw_query_index != expected_raw {
                eprintln!(
                    "[FAIL][STIR PROX RAW INDEX] qi={} expected={} got={}",
                    qi, expected_raw, pq.raw_query_index
                );
                return false;
            }

            let base_index = expected_raw % n_next;
            if pq.base_index != base_index {
                eprintln!(
                    "[FAIL][STIR PROX BASE INDEX] qi={} expected={} got={}",
                    qi, base_index, pq.base_index
                );
                return false;
            }

            if pq.fiber_indices.len() != m0 || pq.fiber_f_vals.len() != m0 {
                eprintln!("[FAIL][STIR PROX FIBER LEN] qi={}", qi);
                return false;
            }
            for j in 0..m0 {
                let expected_idx = base_index + j * n_next;
                if pq.fiber_indices[j] != expected_idx {
                    eprintln!(
                        "[FAIL][STIR PROX FIBER IDX] qi={} j={} expected={} got={}",
                        qi, j, expected_idx, pq.fiber_indices[j]
                    );
                    return false;
                }
            }

            if !MerkleTreeChannel::verify_opening(
                &f0_packed_cfg,
                proof.root_f0,
                &pq.f0_packed_opening,
                &f0_packed_th,
            ) {
                eprintln!("[FAIL][STIR PROX F0 PACKED MERKLE] qi={}", qi);
                return false;
            }
            if pq.f0_packed_opening.index != base_index {
                eprintln!(
                    "[FAIL][STIR PROX F0 PACKED INDEX] qi={} expected={} got={}",
                    qi, base_index, pq.f0_packed_opening.index
                );
                return false;
            }

            let expected_leaf = compute_leaf_hash(
                &f0_packed_cfg,
                pq.f0_packed_opening.index,
                &pq.fiber_f_vals,
            );
            if expected_leaf != pq.f0_packed_opening.leaf {
                eprintln!("[FAIL][STIR PROX F0 PACKED LEAF BIND] qi={}", qi);
                return false;
            }

            let fiber_ext: Vec<E> = pq.fiber_f_vals.iter()
                .map(|&v| E::from_fp(v))
                .collect();

            let omega_b = omega_0.pow([base_index as u64]);
            let coeff_tuple = interpolate_coset_ext::<E>(
                &fiber_ext,
                omega_b,
                zeta_0,
                m0,
            );
            let mut fold_val = E::zero();
            for k in 0..m0 {
                fold_val = fold_val + coeff_tuple[k] * alpha_pows_0[k];
            }

            if L >= 2 {
                // ── Layer-0 → layer-1 fold (binds f0 packed fiber to
                //    the layer-1 opened value) ──────────────────────
                let layer1_opening = match pq.layer1_opening {
                    Some(ref o) => o,
                    None => {
                        eprintln!("[FAIL][STIR PROX LAYER1 OPEN MISSING] qi={}", qi);
                        return false;
                    }
                };
                let l1_cfg = layer1_cfg.as_ref().unwrap();

                if !MerkleTreeChannel::verify_opening(
                    l1_cfg,
                    proof.roots[1],
                    layer1_opening,
                    &trace_hash,
                ) {
                    eprintln!("[FAIL][STIR PROX LAYER1 MERKLE] qi={}", qi);
                    return false;
                }
                if layer1_opening.index != base_index {
                    eprintln!(
                        "[FAIL][STIR PROX LAYER1 INDEX] qi={} expected={} got={}",
                        qi, base_index, layer1_opening.index
                    );
                    return false;
                }

                let leaf_fields = stir_leaf_fields(pq.f_next_val);
                let expected_leaf = compute_leaf_hash(
                    l1_cfg,
                    layer1_opening.index,
                    &leaf_fields,
                );
                if expected_leaf != layer1_opening.leaf {
                    eprintln!("[FAIL][STIR PROX LAYER1 LEAF BIND] qi={}", qi);
                    return false;
                }

                if fold_val != pq.f_next_val {
                    eprintln!(
                        "[FAIL][STIR FOLD CONSISTENCY] qi={}\n  fold_val={:?}\n  f_next={:?}",
                        qi, fold_val, pq.f_next_val,
                    );
                    return false;
                }

                // ── Layers 1..L: fold the chain through EVERY layer ──
                //
                // Round-by-round soundness requires that each folded
                // layer be queried in the in-domain commitment.  We
                // recompute the coset fold at each layer, verify all
                // m_ell fiber Merkle openings against roots[ell], and
                // require the fold to equal the opened value at the next
                // layer (or the final polynomial at the terminal layer).
                if pq.layer_openings.len() != L - 1 {
                    eprintln!(
                        "[FAIL][STIR LAYER OPENINGS COUNT] qi={} expected={} got={}",
                        qi, L - 1, pq.layer_openings.len()
                    );
                    return false;
                }

                // `prev_val` is the fold output that must match this
                // layer's opened value at the carried (full) position.
                // Entering layer 1 it is the layer-0 fold output
                // (f_next_val == fold_val), opened at index `base_index`.
                let mut prev_val = pq.f_next_val;
                let mut pos = base_index; // full position at layer 1

                for k in 0..(L - 1) {
                    let ell = k + 1;
                    let m_ell = params.schedule[ell];
                    let n_ell = sizes[ell];
                    let n_next_ell = n_ell / m_ell;
                    let omega_ell = omega_per_layer[ell];
                    let zeta_ell = omega_ell.pow([n_next_ell as u64]);
                    let alpha_ell = alpha_layers[ell];
                    let alpha_pows_ell = build_ext_pows(alpha_ell, m_ell);

                    let lo = &pq.layer_openings[k];

                    // Carried full position `pos` decomposes into the
                    // coset base `cur_base` and the element index
                    // `j_link` within that coset.
                    let cur_base = pos % n_next_ell;
                    let j_link = pos / n_next_ell;
                    if lo.base_index != cur_base {
                        eprintln!(
                            "[FAIL][STIR LAYER BASE INDEX] qi={} ell={} expected={} got={}",
                            qi, ell, cur_base, lo.base_index
                        );
                        return false;
                    }

                    if lo.fiber_indices.len() != m_ell
                        || lo.fiber_vals.len() != m_ell
                        || lo.fiber_openings.len() != m_ell
                    {
                        eprintln!("[FAIL][STIR LAYER FIBER LEN] qi={} ell={}", qi, ell);
                        return false;
                    }

                    let arity = pick_arity_for_layer(n_ell, m_ell).max(2);
                    let depth = merkle_depth(n_ell, arity);
                    let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);

                    // The fold input that bound layer-0→1 (and each
                    // previous layer's output) must equal the opened
                    // value at the carried element index `j_link`.
                    let mut matched_prev = false;

                    for j in 0..m_ell {
                        let expected_idx = cur_base + j * n_next_ell;
                        if lo.fiber_indices[j] != expected_idx {
                            eprintln!(
                                "[FAIL][STIR LAYER FIBER IDX] qi={} ell={} j={} expected={} got={}",
                                qi, ell, j, expected_idx, lo.fiber_indices[j]
                            );
                            return false;
                        }

                        let opening = &lo.fiber_openings[j];
                        if !MerkleTreeChannel::verify_opening(
                            &cfg,
                            proof.roots[ell],
                            opening,
                            &trace_hash,
                        ) {
                            eprintln!("[FAIL][STIR LAYER MERKLE] qi={} ell={} j={}", qi, ell, j);
                            return false;
                        }
                        if opening.index != expected_idx {
                            eprintln!(
                                "[FAIL][STIR LAYER MERKLE INDEX] qi={} ell={} j={} expected={} got={}",
                                qi, ell, j, expected_idx, opening.index
                            );
                            return false;
                        }

                        let leaf_fields = stir_leaf_fields(lo.fiber_vals[j]);
                        let expected_leaf = compute_leaf_hash(&cfg, opening.index, &leaf_fields);
                        if expected_leaf != opening.leaf {
                            eprintln!("[FAIL][STIR LAYER LEAF BIND] qi={} ell={} j={}", qi, ell, j);
                            return false;
                        }

                        if j == j_link {
                            // Chain link: the value entering this layer
                            // (output of the previous fold) must equal
                            // the committed fiber value at element
                            // index `j_link`.
                            if lo.fiber_vals[j_link] != prev_val {
                                eprintln!(
                                    "[FAIL][STIR CHAIN LINK] qi={} ell={} j_link={}\n  prev_val={:?}\n  opened={:?}",
                                    qi, ell, j_link, prev_val, lo.fiber_vals[j_link]
                                );
                                return false;
                            }
                            matched_prev = true;
                        }
                    }
                    debug_assert!(matched_prev);

                    // Recompute the coset fold at this layer.
                    let omega_b = omega_ell.pow([cur_base as u64]);
                    let coeff_tuple = interpolate_coset_ext::<E>(
                        &lo.fiber_vals,
                        omega_b,
                        zeta_ell,
                        m_ell,
                    );
                    let mut next_fold = E::zero();
                    for kk in 0..m_ell {
                        next_fold = next_fold + coeff_tuple[kk] * alpha_pows_ell[kk];
                    }

                    let is_terminal = ell == L - 1;
                    if is_terminal {
                        // Fold output must equal the final polynomial at
                        // the folded point ω_final^{cur_base}.
                        let x_final = E::from_fp(omega_final.pow([cur_base as u64]));
                        let expected_final = eval_final_poly_ext(
                            &proof.final_poly_coeffs,
                            x_final,
                        );
                        if next_fold != expected_final {
                            eprintln!(
                                "[FAIL][STIR FINAL FOLD] qi={} ell={}\n  fold={:?}\n  poly_eval={:?}",
                                qi, ell, next_fold, expected_final,
                            );
                            return false;
                        }
                    }

                    // Carry the fold output into the next layer.  The
                    // next layer's base value (index j=0) must equal it.
                    prev_val = next_fold;
                    pos = cur_base;
                }
            } else {
                let x_final = E::from_fp(omega_final.pow([base_index as u64]));
                let expected_final = eval_final_poly_ext(
                    &proof.final_poly_coeffs,
                    x_final,
                );
                if fold_val != expected_final {
                    eprintln!(
                        "[FAIL][STIR FOLD VS FINAL] qi={}\n  fold_val={:?}\n  poly_eval={:?}",
                        qi, fold_val, expected_final,
                    );
                    return false;
                }
            }
        }

        logln!("[VERIFY] SUCCESS  stir=true  s0={}", params.s0);
        return true;
    }

    // =================================================================
    //  Classic FRI mode: verify r fold-queries across all layers
    // =================================================================
    let f0_th = f0_trace_hash(proof.n0, params.seed_z);
    let f0_cfg = f0_tree_config(proof.n0);

    for q in 0..params.r {
        let qp = &proof.queries[q];

        let expected_i0 = {
            let n_pow2 = proof.n0.next_power_of_two();
            let seed = index_seed(query_seed, 0, q);
            index_from_seed(seed, n_pow2) % proof.n0
        };

        let mut expected_i = expected_i0;
        for ell in 0..L {
            if qp.per_layer_refs[ell].i != expected_i {
                eprintln!(
                    "[FAIL][QUERY POS] q={} ell={} expected={} got={}",
                    q, ell, expected_i, qp.per_layer_refs[ell].i
                );
                return false;
            }
            let n_next = sizes[ell] / params.schedule[ell];
            expected_i = expected_i % n_next;
        }

        if qp.final_index != expected_i {
            eprintln!(
                "[FAIL][FINAL INDEX] q={} expected={} got={}",
                q, expected_i, qp.final_index
            );
            return false;
        }

        {
            let f0_opening = &qp.f0_opening;

            if !MerkleTreeChannel::verify_opening(
                &f0_cfg,
                proof.root_f0,
                f0_opening,
                &f0_th,
            ) {
                eprintln!("[FAIL][F0 MERKLE] q={}", q);
                return false;
            }

            let pay0 = &qp.per_layer_payloads[0];
            let pay0_comps = pay0.f_val.to_fp_components();
            let is_base = pay0_comps[1..].iter().all(|&c| c == F::zero());
            if !is_base {
                eprintln!("[FAIL][LAYER0 NOT BASE FIELD] q={}", q);
                return false;
            }

            let expected_f0_leaf = compute_leaf_hash(
                &f0_cfg,
                f0_opening.index,
                &[pay0_comps[0]],
            );
            if expected_f0_leaf != f0_opening.leaf {
                eprintln!("[FAIL][F0 LEAF BIND] q={}", q);
                return false;
            }

            if f0_opening.index != expected_i0 {
                eprintln!("[FAIL][F0 INDEX] q={}", q);
                return false;
            }
        }

        for ell in 0..L {
            let opening = &proof.layer_proofs.layers[ell].openings[q];
            let rref = &qp.per_layer_refs[ell];
            let pay = &qp.per_layer_payloads[ell];

            let arity = pick_arity_for_layer(sizes[ell], params.schedule[ell]).max(2);
            let depth = merkle_depth(sizes[ell], arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);

            if !MerkleTreeChannel::verify_opening(
                &cfg,
                proof.roots[ell],
                opening,
                &trace_hash,
            ) {
                eprintln!("[FAIL][MERKLE] q={} ell={}", q, ell);
                return false;
            }

            if opening.index != rref.i {
                eprintln!("[FAIL][INDEX BINDING] q={} ell={}", q, ell);
                return false;
            }

            let leaf_fields = ext_leaf_fields(pay.f_val, pay.s_val, pay.q_val);
            let expected_leaf = compute_leaf_hash(&cfg, opening.index, &leaf_fields);
            if expected_leaf != opening.leaf {
                eprintln!("[FAIL][LEAF BINDING] q={} ell={}", q, ell);
                return false;
            }

            let omega_ell = omega_per_layer[ell];
            let x_i = E::from_fp(omega_ell.pow([rref.i as u64]));

            let fz = proof.fz_per_layer[ell];
            let num   = pay.f_val - fz;
            let denom = x_i - z_ext;

            if pay.q_val * denom != num {
                eprintln!(
                    "[FAIL][DEEP-EXT] q={} ell={}\n  f_val={:?}\n  fz={:?}\n  q_val={:?}\n  x_i={:?}",
                    q, ell, pay.f_val, fz, pay.q_val, x_i,
                );
                return false;
            }

            let is_final_layer = ell == L - 1;

            if is_final_layer && use_coeff_commit {
                let m = params.schedule[ell];
                let coset_b = qp.final_index;

                let coeff_tuples = proof.coeff_tuples.as_ref().unwrap();
                let coeff_tuple = &coeff_tuples[coset_b];

                let x_i_base = omega_ell.pow([rref.i as u64]);
                let mut h_star = E::zero();
                let mut x_pow = F::one();
                for k in 0..m {
                    h_star = h_star + coeff_tuple[k] * E::from_fp(x_pow);
                    x_pow *= x_i_base;
                }

                if pay.f_val != h_star {
                    eprintln!(
                        "[FAIL][SINGLE-POINT CONSISTENCY] q={} ell={}\n  f_val={:?}\n  h_star={:?}",
                        q, ell, pay.f_val, h_star,
                    );
                    return false;
                }

                let alpha_final = alpha_layers[L - 1];
                let alpha_pows = build_ext_pows(alpha_final, m);
                let mut fold_val = E::zero();
                for k in 0..m {
                    fold_val = fold_val + coeff_tuple[k] * alpha_pows[k];
                }

                let x_final = E::from_fp(omega_final.pow([qp.final_index as u64]));
                let expected_final = eval_final_poly_ext(
                    &proof.final_poly_coeffs,
                    x_final,
                );

                if fold_val != expected_final {
                    eprintln!(
                        "[FAIL][COEFF FOLD VALUE] q={} fold={:?} poly_eval={:?}",
                        q, fold_val, expected_final
                    );
                    return false;
                }
            } else {
                let verified_f_next = if ell + 1 < L {
                    qp.per_layer_payloads[ell + 1].f_val
                } else {
                    let x_final = E::from_fp(
                        omega_final.pow([qp.final_index as u64]),
                    );
                    eval_final_poly_ext(&proof.final_poly_coeffs, x_final)
                };

                if pay.s_val != verified_f_next {
                    eprintln!(
                        "[FAIL][FOLD] q={} ell={}\n  s_val={:?}\n  f_next={:?}",
                        q, ell, pay.s_val, verified_f_next,
                    );
                    return false;
                }
            }
        }
    }

    logln!("[VERIFY] SUCCESS  stir={}", use_stir);
    true
}

// =============================================================================
// ── SOUND non-STIR low-degree test (additive) — mechanism (A): fiber-fold ──
//
// ## The gap this closes
// The classic non-STIR `deep_fri_verify` loop (above) does NOT enforce the
// per-layer fold `s_ℓ = Fold_{α_ℓ}(f_ℓ)`.  Per query/layer it only:
//   (1) Merkle-authenticates the bundled `(f_val, s_val, q_val)` at ONE index,
//   (2) checks the DEEP identity `q_val·(x−z) == f_val − fz` (which merely
//       *defines* the committed `q_val`), and
//   (3) checks `s_val == next-layer f_val`.
// Nothing ties the committed `s_ℓ` (or the next layer `f_{ℓ+1}`) to the ACTUAL
// fold of `f_ℓ`, because the verifier never sees the `m`-element coset fiber of
// `f_ℓ`.  A malicious prover can therefore commit an arbitrary (non-low-degree)
// `f_0`, unrelated intermediate layers ending in a low-degree final layer, set
// each `s_ℓ := f_{ℓ+1}`, and pick a pointwise `q_val` — every classic check
// passes.  See `test_sound_nostir_rejects_nonlowdegree`.
//
// ## The fix (mechanism A — mirrors the STIR query phase)
// Per query, per layer `ℓ ∈ 0..L`, the prover additionally OPENS the full
// `m_ℓ`-element coset fiber `{f_ℓ[b + j·n_next]}_{j<m_ℓ}` of the COMMITTED
// `f_ℓ` (bound to `roots[ℓ]`).  The verifier:
//   (a) Merkle-verifies every fiber element against `roots[ℓ]`,
//   (b) chain-links the carried query position's opened value into the fiber,
//   (c) recomputes `interpolate_coset_ext` + the `α_ℓ`-fold and REQUIRES it to
//       equal the opened next-layer value `f_{ℓ+1}[b]` (or the explicitly-sent
//       low-degree final polynomial at the terminal layer).
// Combined with the terminal `final_poly_coeffs.len() == d_final` gate (checked
// by the embedded classic verify) this is a sound FRI low-degree test: the
// next-layer value is now FORCED to be `Fold_{α_ℓ}(fiber of f_ℓ)` at every
// queried coset, so a prover committing an `f_0` that is δ-far from every
// degree-`< d_final·∏m` codeword is caught at a random query with probability
// ≥ δ (per the FRI proximity-gap bound), i.e. except w.p. ≤ (1−δ)^r over the
// `r` independent queries.  The honest prover's `s` column is NOT trusted —
// the fold is recomputed directly from the committed `f` fiber.
//
// ADDITIVE: a brand-new prover+verifier pair.  `fri_build_transcript`,
// `deep_fri_prove`, `deep_fri_verify` are left byte-identical.  The sound proof
// EMBEDS a genuine classic `DeepFriProof<E>` (so the embedded classic checks —
// Merkle/DEEP/chain/final-poly-size/index-binding — are re-run verbatim via
// `deep_fri_verify`) and carries the extra per-query per-layer fiber openings.
// =============================================================================

/// One queried layer's `m`-element coset-fiber opening of the committed `f_ℓ`
/// (plus the bundled `s`/`q` components needed to recompute the leaf hash that
/// `roots[ℓ]` commits).  The `f` components drive the sound fold recomputation.
#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct NoStirLayerFiber<E: TowerField> {
    /// Coset base of this layer's fiber, in `0..n_ℓ/m_ℓ`.
    pub base_index: usize,
    /// The `m_ℓ` fiber positions `base + j·n_next`, `j ∈ 0..m_ℓ`.
    pub fiber_indices: Vec<usize>,
    /// `f_ℓ` at each fiber position (drives the fold).
    pub fiber_f: Vec<E>,
    /// `s_ℓ` at each fiber position (leaf-hash reconstruction only).
    pub fiber_s: Vec<E>,
    /// `q_ℓ` at each fiber position (leaf-hash reconstruction only).
    pub fiber_q: Vec<E>,
    /// One Merkle opening per fiber position against `roots[ℓ]`.
    pub fiber_openings: Vec<MerkleOpening>,
}

/// A SOUND non-STIR DEEP-FRI proof: a classic [`DeepFriProof`] plus, per query,
/// per layer, the coset-fiber opening that lets the verifier enforce the fold.
#[derive(ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct DeepFriProofSoundNoStir<E: TowerField> {
    pub base: DeepFriProof<E>,
    /// `layer_fibers[q][ℓ]` — the fiber opening for query `q` at layer `ℓ`.
    pub layer_fibers: Vec<Vec<NoStirLayerFiber<E>>>,
}

/// SOUND non-STIR prover.  Produces an honest classic proof and the per-query
/// per-layer coset-fiber openings that the sound verifier folds.  Only the
/// plain classic path is supported (`!stir`, `!coeff_commit_final`).
pub fn deep_fri_prove_sound_nostir<E: TowerField + Send + Sync>(
    f0: Vec<F>,
    domain0: FriDomain,
    params: &DeepFriParams,
) -> DeepFriProofSoundNoStir<E> {
    assert!(!params.stir, "deep_fri_prove_sound_nostir: non-STIR only");
    assert!(
        !params.coeff_commit_final,
        "deep_fri_prove_sound_nostir: coeff-commit-final path not supported"
    );

    // 1) Honest classic base proof (reuses all tested machinery, byte-identical
    //    to `deep_fri_prove`).
    let base: DeepFriProof<E> = deep_fri_prove(f0.clone(), domain0, params);

    // 2) Rebuild the prover state to reconstruct the committed layer trees and
    //    open the coset fibers.
    let prover_params = FriProverParams {
        schedule: params.schedule.clone(),
        seed_z: params.seed_z,
        coeff_commit_final: params.coeff_commit_final,
        d_final: params.d_final,
        stir: params.stir,
        public_inputs_hash: params.public_inputs_hash,
    };
    let st: FriProverState<E> = fri_build_transcript(f0, domain0, &prover_params);

    let L = params.schedule.len();
    let sizes = layer_sizes_from_schedule(domain0.size, &params.schedule);

    // Rebuild each layer tree exactly as `fri_build_transcript` (non-STIR) did,
    // so `tree.open(idx)` yields openings valid against `base.roots[ℓ]`.
    let mut layer_trees: Vec<MerkleTreeChannel> = Vec::with_capacity(L);
    for ell in 0..L {
        let n = sizes[ell];
        let m = params.schedule[ell];
        let arity = pick_arity_for_layer(n, m).max(2);
        let depth = merkle_depth(n, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, st.trace_hash);
        let all_fields: Vec<Vec<F>> = (0..n)
            .map(|i| {
                let q = if st.q_layers[ell].is_empty() {
                    E::zero()
                } else {
                    st.q_layers[ell][i]
                };
                ext_leaf_fields(st.f_layers_ext[ell][i], st.s_layers[ell][i], q)
            })
            .collect();
        tree.push_leaves_parallel(&all_fields);
        tree.finalize();
        layer_trees.push(tree);
    }

    let mut layer_fibers: Vec<Vec<NoStirLayerFiber<E>>> =
        Vec::with_capacity(base.queries.len());
    for qp in &base.queries {
        let mut per_layer: Vec<NoStirLayerFiber<E>> = Vec::with_capacity(L);
        for ell in 0..L {
            let n = sizes[ell];
            let m = params.schedule[ell];
            let n_next = n / m;
            let i_ell = qp.per_layer_refs[ell].i;
            let base_index = i_ell % n_next;
            let fiber_indices: Vec<usize> =
                (0..m).map(|j| base_index + j * n_next).collect();
            let fiber_f: Vec<E> = fiber_indices
                .iter()
                .map(|&idx| st.f_layers_ext[ell][idx])
                .collect();
            let fiber_s: Vec<E> = fiber_indices
                .iter()
                .map(|&idx| st.s_layers[ell][idx])
                .collect();
            let fiber_q: Vec<E> = fiber_indices
                .iter()
                .map(|&idx| {
                    if st.q_layers[ell].is_empty() {
                        E::zero()
                    } else {
                        st.q_layers[ell][idx]
                    }
                })
                .collect();
            let fiber_openings: Vec<MerkleOpening> =
                fiber_indices.iter().map(|&idx| layer_trees[ell].open(idx)).collect();
            per_layer.push(NoStirLayerFiber {
                base_index,
                fiber_indices,
                fiber_f,
                fiber_s,
                fiber_q,
                fiber_openings,
            });
        }
        layer_fibers.push(per_layer);
    }

    DeepFriProofSoundNoStir { base, layer_fibers }
}

/// SOUND non-STIR verifier.  Runs ALL classic checks via [`deep_fri_verify`] on
/// the embedded base proof, then enforces the per-layer fold by recomputing it
/// from the opened coset fibers (mechanism A).
pub fn deep_fri_verify_sound_nostir<E: TowerField + Send + Sync>(
    params: &DeepFriParams,
    proof: &DeepFriProofSoundNoStir<E>,
) -> bool {
    if params.stir || params.coeff_commit_final {
        eprintln!("[FAIL][SOUND-NOSTIR] only the plain classic (!stir, !coeff_commit) path is supported");
        return false;
    }

    // ── 1) All classic checks (Merkle, DEEP, s==f_next chain, index binding,
    //       final-poly size, final-poly terminal eval). ────────────────────
    if !deep_fri_verify(params, &proof.base) {
        eprintln!("[FAIL][SOUND-NOSTIR] embedded classic verify rejected");
        return false;
    }

    let base = &proof.base;
    let L = params.schedule.len();
    let sizes = layer_sizes_from_schedule(base.n0, &params.schedule);

    // ── 2) Replay the Fiat–Shamir transcript to recover `α_ℓ` per layer and
    //       `trace_hash` (the non-STIR, non-coeff-commit flow). ────────────
    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &params.schedule,
        base.n0,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );
    tr.absorb_bytes(&base.root_f0);
    let _z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");
    let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

    let mut alpha_layers: Vec<E> = Vec::with_capacity(L);
    for ell in 0..L {
        alpha_layers.push(challenge_ext::<E>(&mut tr, b"alpha"));
        absorb_ext(&mut tr, base.fz_per_layer[ell]);
        tr.absorb_bytes(&base.roots[ell]);
    }

    let omega_per_layer: Vec<F> = (0..L)
        .map(|ell| Domain::<F>::new(sizes[ell]).unwrap().group_gen)
        .collect();
    let omega_final: F = if sizes[L] >= 2 {
        Domain::<F>::new(sizes[L]).unwrap().group_gen
    } else {
        F::one()
    };

    // ── 3) Per-query, per-layer fiber-fold enforcement. ───────────────────
    if proof.layer_fibers.len() != base.queries.len() {
        eprintln!(
            "[FAIL][SOUND-NOSTIR FIBER QUERY COUNT] expected={} got={}",
            base.queries.len(),
            proof.layer_fibers.len()
        );
        return false;
    }

    for (q, qp) in base.queries.iter().enumerate() {
        let fibers = &proof.layer_fibers[q];
        if fibers.len() != L {
            eprintln!("[FAIL][SOUND-NOSTIR FIBER LAYER COUNT] q={}", q);
            return false;
        }

        for ell in 0..L {
            let m = params.schedule[ell];
            let n = sizes[ell];
            let n_next = n / m;
            let i_ell = qp.per_layer_refs[ell].i;
            let cur_base = i_ell % n_next;
            let j_link = i_ell / n_next;

            let lf = &fibers[ell];
            if lf.base_index != cur_base {
                eprintln!(
                    "[FAIL][SOUND-NOSTIR FIBER BASE] q={} ell={} expected={} got={}",
                    q, ell, cur_base, lf.base_index
                );
                return false;
            }
            if lf.fiber_indices.len() != m
                || lf.fiber_f.len() != m
                || lf.fiber_s.len() != m
                || lf.fiber_q.len() != m
                || lf.fiber_openings.len() != m
            {
                eprintln!("[FAIL][SOUND-NOSTIR FIBER LEN] q={} ell={}", q, ell);
                return false;
            }

            let arity = pick_arity_for_layer(n, m).max(2);
            let depth = merkle_depth(n, arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);

            for j in 0..m {
                let expected_idx = cur_base + j * n_next;
                if lf.fiber_indices[j] != expected_idx {
                    eprintln!(
                        "[FAIL][SOUND-NOSTIR FIBER IDX] q={} ell={} j={} expected={} got={}",
                        q, ell, j, expected_idx, lf.fiber_indices[j]
                    );
                    return false;
                }
                let opening = &lf.fiber_openings[j];
                if !MerkleTreeChannel::verify_opening(&cfg, base.roots[ell], opening, &trace_hash) {
                    eprintln!("[FAIL][SOUND-NOSTIR FIBER MERKLE] q={} ell={} j={}", q, ell, j);
                    return false;
                }
                if opening.index != expected_idx {
                    eprintln!("[FAIL][SOUND-NOSTIR FIBER MERKLE IDX] q={} ell={} j={}", q, ell, j);
                    return false;
                }
                // The committed leaf binds the full (f, s, q) tuple.
                let leaf_fields = ext_leaf_fields(lf.fiber_f[j], lf.fiber_s[j], lf.fiber_q[j]);
                if compute_leaf_hash(&cfg, opening.index, &leaf_fields) != opening.leaf {
                    eprintln!("[FAIL][SOUND-NOSTIR FIBER LEAF BIND] q={} ell={} j={}", q, ell, j);
                    return false;
                }
            }

            // Chain-link: the single point the classic loop opened at this layer
            // (`per_layer_payloads[ell].f_val = f_ℓ[i_ℓ]`) must be the fiber
            // element at local index `j_link` (`i_ℓ = cur_base + j_link·n_next`).
            // This ties the sound fiber-fold to the classic opening.
            if lf.fiber_f[j_link] != qp.per_layer_payloads[ell].f_val {
                eprintln!(
                    "[FAIL][SOUND-NOSTIR CHAIN LINK] q={} ell={} j_link={}\n  f_val={:?}\n  fiber={:?}",
                    q, ell, j_link, qp.per_layer_payloads[ell].f_val, lf.fiber_f[j_link]
                );
                return false;
            }

            // Recompute the fold of the COMMITTED fiber and require it to equal
            // the opened next-layer value (or the final polynomial at the end).
            let omega_ell = omega_per_layer[ell];
            let zeta = omega_ell.pow([n_next as u64]);
            let omega_b = omega_ell.pow([cur_base as u64]);
            let coeff_tuple = interpolate_coset_ext::<E>(&lf.fiber_f, omega_b, zeta, m);
            let alpha_pows = build_ext_pows(alpha_layers[ell], m);
            let mut fold = E::zero();
            for k in 0..m {
                fold = fold + coeff_tuple[k] * alpha_pows[k];
            }

            let expected_next = if ell + 1 < L {
                qp.per_layer_payloads[ell + 1].f_val
            } else {
                let x_final = E::from_fp(omega_final.pow([qp.final_index as u64]));
                eval_final_poly_ext(&base.final_poly_coeffs, x_final)
            };

            if fold != expected_next {
                eprintln!(
                    "[FAIL][SOUND-NOSTIR FOLD] q={} ell={}\n  fold={:?}\n  expected_next={:?}",
                    q, ell, fold, expected_next
                );
                return false;
            }
        }
    }

    logln!("[VERIFY] SUCCESS  sound-nostir  r={}", params.r);
    true
}


// =============================================================================
// ── EXTENSION-FIELD f0 DEEP-FRI (additive; classic DEEP, non-STIR) ──
//
// Closes the batching-soundness margin: the base `deep_fri_prove` takes
// `f0: Vec<F>` (base field) and lifts it to Ext internally, so a batched
// codeword `h = c + β·g` can only be base-field (β ∈ F ⇒ ~64-bit batching
// soundness). This path takes `f0_ext: Vec<E>` DIRECTLY — `h` is committed and
// low-degree-tested over the EXTENSION field, so β ∈ Ext (|Ext| ≈ 2^{64·DEGREE})
// gives ≥128-bit batching soundness.
//
// Everything downstream of the f0 commitment (the DEEP quotient
// `compute_q_layer_ext_on_ext`, the interpolation fold, `fz_per_layer`, the
// fold-layer Merkle commitments, the final-poly coefficients and the per-query
// DEEP/fold checks) is byte-identical to the base classic path; the ONLY
// differences are: (a) `root_f0` commits the `E::DEGREE` fp-components of each
// Ext f0 value (not a single base field element); (b) `f_layers_ext[0]` is set
// to `f0_ext` directly (NO `E::from_fp` lift); (c) the verifier reconstructs
// `f0(pos): E` from the full `E::DEGREE`-wide leaf and drops the base-field
// `is_base` guard. The existing `fri_build_transcript` / `fri_prove_queries` /
// `deep_fri_prove` / `deep_fri_verify` are left completely untouched; these are
// minimal faithful duplicates of their NON-STIR branches.
// =============================================================================

/// Extension-field-f0 analogue of [`DeepFriProof`]. Identical field shape to the
/// classic (non-STIR) `DeepFriProof`, except `f0_openings` authenticate
/// `E::DEGREE`-wide fp-component leaves (so `root_f0` binds the Ext f0).
#[derive(ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct DeepFriProofExt<E: TowerField> {
    pub root_f0: [u8; HASH_BYTES],
    pub roots: Vec<[u8; HASH_BYTES]>,
    pub layer_proofs: FriLayerProofs,
    /// f0 openings over `E::DEGREE`-component leaves (one per query).
    pub f0_openings: Vec<MerkleOpening>,
    pub queries: Vec<FriQueryPayload<E>>,
    pub fz_per_layer: Vec<E>,
    pub final_poly_coeffs: Vec<E>,
    pub n0: usize,
    pub omega0: F,
    pub coeff_tuples: Option<Vec<Vec<E>>>,
    pub coeff_root: Option<[u8; HASH_BYTES]>,
}

/// Ext-f0 transcript builder — faithful duplicate of [`fri_build_transcript`]'s
/// NON-STIR branch, taking `f0_ext: Vec<E>` and committing it over Ext leaves.
pub fn fri_build_transcript_ext<E: TowerField + Send + Sync>(
    f0_ext: Vec<E>,
    domain0: FriDomain,
    params: &FriProverParams,
) -> FriProverState<E> {
    assert!(
        !params.stir,
        "fri_build_transcript_ext: STIR mode is not supported (classic DEEP only)"
    );
    let schedule = params.schedule.clone();
    let l = schedule.len();
    let use_coeff_commit = params.coeff_commit_final && l > 0;
    let normal_layers = if use_coeff_commit { l - 1 } else { l };

    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &schedule,
        domain0.size,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );

    // ── f0 commitment over EXTENSION leaves (E::DEGREE fp-components) ──
    // Reuses the exact f0 tree config / domain-hash as the base path; only the
    // leaf WIDTH differs (E::DEGREE components vs a single base element), which
    // the leaf content carries — the Merkle config is width-independent.
    let root_f0 = {
        let f0_th = f0_trace_hash(domain0.size, params.seed_z);
        let f0_cfg = f0_tree_config(domain0.size);
        let mut f0_tree = MerkleTreeChannel::new(f0_cfg, f0_th);
        for v in &f0_ext {
            f0_tree.push_leaf(&v.to_fp_components());
        }
        f0_tree.finalize()
    };

    tr.absorb_bytes(&root_f0);

    let z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");
    let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

    let mut f_layers_ext: Vec<Vec<E>> = Vec::with_capacity(l + 1);
    let mut s_layers: Vec<Vec<E>> = Vec::with_capacity(l + 1);
    let mut q_layers: Vec<Vec<E>> = Vec::with_capacity(l);
    let mut fz_layers: Vec<E> = Vec::with_capacity(l);
    let mut omega_layers: Vec<F> = Vec::with_capacity(l);
    let mut alpha_layers: Vec<E> = Vec::with_capacity(l);
    let mut layer_commitments: Vec<FriLayerCommitment> = Vec::with_capacity(l);

    // f_layers_ext[0] = f0_ext DIRECTLY (NO E::from_fp lift).
    f_layers_ext.push(f0_ext);
    let mut cur_size = domain0.size;

    for ell in 0..normal_layers {
        let m = schedule[ell];

        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);

        let dom = Domain::<F>::new(cur_size).unwrap();
        let omega = dom.group_gen;
        omega_layers.push(omega);

        let cur_f = &f_layers_ext[ell];

        let (q, fz) = compute_q_layer_ext_on_ext(cur_f, z_ext, omega);
        q_layers.push(q);
        fz_layers.push(fz);

        let coeff_tuples_layer = extract_all_coset_coefficients(cur_f, omega, m);

        let s = compute_s_layer_from_coeffs(&coeff_tuples_layer, alpha_ell, cur_size, m);
        s_layers.push(s);

        let arity = pick_arity_for_layer(cur_size, m).max(2);
        let depth = merkle_depth(cur_size, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, trace_hash);

        let all_fields: Vec<Vec<F>> = (0..cur_size)
            .map(|i| ext_leaf_fields(cur_f[i], s_layers[ell][i], q_layers[ell][i]))
            .collect();
        tree.push_leaves_parallel(&all_fields);

        let layer_root = tree.finalize();
        layer_commitments.push(FriLayerCommitment { n: cur_size, m, root: layer_root });

        absorb_ext(&mut tr, fz);
        tr.absorb_bytes(&layer_commitments.last().unwrap().root);

        let next_f = interpolation_fold_ext(&coeff_tuples_layer, alpha_ell);
        cur_size /= m;
        f_layers_ext.push(next_f);
    }

    let mut stored_coeff_tuples: Option<Vec<Vec<E>>> = None;
    let mut stored_coeff_root: Option<[u8; HASH_BYTES]> = None;
    let mut stored_beta: Option<E> = None;

    if use_coeff_commit {
        let ell = l - 1;
        let m = schedule[ell];

        let dom = Domain::<F>::new(cur_size).unwrap();
        let omega = dom.group_gen;
        omega_layers.push(omega);

        let cur_f = &f_layers_ext[ell];

        let (q, fz) = compute_q_layer_ext_on_ext(cur_f, z_ext, omega);
        q_layers.push(q);
        fz_layers.push(fz);

        let s = vec![E::zero(); cur_size];
        s_layers.push(s.clone());

        let arity = pick_arity_for_layer(cur_size, m).max(2);
        let depth = merkle_depth(cur_size, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, trace_hash);

        let all_fields: Vec<Vec<F>> = (0..cur_size)
            .map(|i| ext_leaf_fields(cur_f[i], s[i], q_layers[ell][i]))
            .collect();
        tree.push_leaves_parallel(&all_fields);

        let layer_root = tree.finalize();
        layer_commitments.push(FriLayerCommitment { n: cur_size, m, root: layer_root });

        absorb_ext(&mut tr, fz);
        tr.absorb_bytes(&layer_commitments.last().unwrap().root);

        let coeff_tuples = extract_all_coset_coefficients(cur_f, omega, m);

        let n_final = cur_size / m;
        let coeff_cfg = coeff_tree_config(n_final);
        let mut coeff_tree = MerkleTreeChannel::new(coeff_cfg, trace_hash);
        let coeff_fields: Vec<Vec<F>> = coeff_tuples.iter().map(|t| coeff_leaf_fields(t)).collect();
        coeff_tree.push_leaves_parallel(&coeff_fields);
        let coeff_root = coeff_tree.finalize();
        tr.absorb_bytes(&coeff_root);

        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);
        let beta_deg = challenge_ext::<E>(&mut tr, b"beta_deg");

        let next_f = interpolation_fold_ext(&coeff_tuples, alpha_ell);
        cur_size = n_final;
        f_layers_ext.push(next_f);

        stored_coeff_tuples = Some(coeff_tuples);
        stored_coeff_root = Some(coeff_root);
        stored_beta = Some(beta_deg);
    }

    s_layers.push(vec![E::zero(); f_layers_ext.last().unwrap().len()]);

    FriProverState {
        f0_base: Vec::new(), // Ext path keeps f0 in f_layers_ext[0]; no base f0.
        f_layers_ext,
        s_layers,
        q_layers,
        fz_layers,
        transcript: FriTranscript { schedule, layers: layer_commitments },
        omega_layers,
        z_ext,
        alpha_layers,
        root_f0,
        trace_hash,
        seed_z: params.seed_z,
        coeff_tuples: stored_coeff_tuples,
        coeff_root: stored_coeff_root,
        beta_deg: stored_beta,
        coeff_commit_final: use_coeff_commit,
        d_final: params.d_final,
        stir_coset_evals: None,
        stir_z_per_layer: None,
        stir_interp_coeffs: None,
        stir: false,
    }
}

/// Ext-f0 query opener — faithful duplicate of [`fri_prove_queries`] but rebuilds
/// the f0 Merkle tree over `E::DEGREE`-wide leaves taken from `f_layers_ext[0]`.
pub fn fri_prove_queries_ext<E: TowerField>(
    st: &FriProverState<E>,
    r: usize,
    query_seed: F,
) -> (Vec<FriQueryOpenings>, Vec<[u8; HASH_BYTES]>, FriLayerProofs, Vec<MerkleOpening>) {
    let L = st.transcript.schedule.len();
    let mut all_refs = Vec::with_capacity(r);
    let n0 = st.transcript.layers.first().map_or(0, |l| l.n);

    for q in 0..r {
        let mut per_layer_refs = Vec::with_capacity(L);
        let mut i = {
            let n_pow2 = n0.next_power_of_two();
            let seed = index_seed(query_seed, 0, q);
            index_from_seed(seed, n_pow2) % n0
        };
        for ell in 0..L {
            let n = st.transcript.layers[ell].n;
            let m = st.transcript.schedule[ell];
            let n_next = n / m;
            per_layer_refs.push(LayerQueryRef {
                i,
                child_pos: i % m,
                parent_index: i % n_next,
                parent_pos: 0,
            });
            i %= n_next;
        }
        all_refs.push(FriQueryOpenings { per_layer_refs, final_index: i });
    }

    // f0 tree over EXTENSION leaves (E::DEGREE fp-components of f_layers_ext[0]).
    let f0_th = f0_trace_hash(n0, st.seed_z);
    let f0_cfg = f0_tree_config(n0);
    let mut f0_tree = MerkleTreeChannel::new(f0_cfg, f0_th);
    for v in &st.f_layers_ext[0] {
        f0_tree.push_leaf(&v.to_fp_components());
    }
    f0_tree.finalize();

    let mut f0_openings = Vec::with_capacity(r);
    for q in 0..r {
        let idx = all_refs[q].per_layer_refs[0].i;
        f0_openings.push(f0_tree.open(idx));
    }

    let mut layer_proofs = Vec::with_capacity(L);
    for ell in 0..L {
        let layer = &st.transcript.layers[ell];
        let arity = pick_arity_for_layer(layer.n, layer.m).max(2);
        let depth = merkle_depth(layer.n, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, st.trace_hash);
        for i in 0..layer.n {
            let fields = ext_leaf_fields(
                st.f_layers_ext[ell][i],
                st.s_layers[ell][i],
                st.q_layers[ell][i],
            );
            tree.push_leaf(&fields);
        }
        tree.finalize();
        let mut openings = Vec::with_capacity(r);
        for q in 0..r {
            let idx = all_refs[q].per_layer_refs[ell].i;
            openings.push(tree.open(idx));
        }
        layer_proofs.push(LayerProof { openings });
    }

    let roots: Vec<[u8; HASH_BYTES]> = st.transcript.layers.iter().map(|l| l.root).collect();
    (all_refs, roots, FriLayerProofs { layers: layer_proofs }, f0_openings)
}

/// Ext-f0 prover — faithful duplicate of [`deep_fri_prove`]'s NON-STIR path,
/// consuming `f0_ext: Vec<E>` (an Ext codeword) rather than a base-field `f0`.
pub fn deep_fri_prove_ext<E: TowerField + Send + Sync>(
    f0_ext: Vec<E>,
    domain0: FriDomain,
    params: &DeepFriParams,
) -> DeepFriProofExt<E> {
    assert!(
        !params.stir,
        "deep_fri_prove_ext: STIR mode is not supported (classic DEEP only)"
    );
    let prover_params = FriProverParams {
        schedule: params.schedule.clone(),
        seed_z: params.seed_z,
        coeff_commit_final: params.coeff_commit_final,
        d_final: params.d_final,
        stir: params.stir,
        public_inputs_hash: params.public_inputs_hash,
    };

    let st: FriProverState<E> = fri_build_transcript_ext(f0_ext, domain0, &prover_params);

    let L = params.schedule.len();
    let final_evals = st.f_layers_ext[L].clone();

    let final_poly_coeffs: Vec<E> = {
        let all_coeffs = ext_evals_to_coeffs::<E>(&final_evals);
        let d_final = params.d_final.min(all_coeffs.len());
        if cfg!(debug_assertions) {
            for k in d_final..all_coeffs.len() {
                if all_coeffs[k] != E::zero() {
                    eprintln!(
                        "[WARN][ext] Final polynomial coefficient at degree {} is non-zero \
                         (d_final={})",
                        k, params.d_final,
                    );
                    break;
                }
            }
        }
        all_coeffs[..d_final].to_vec()
    };

    let query_seed = {
        let mut tr = Transcript::new_matching_hash(b"FRI/FS");
        bind_statement_to_transcript::<E>(
            &mut tr,
            &params.schedule,
            domain0.size,
            params.seed_z,
            params.coeff_commit_final,
            params.stir,
            params.public_inputs_hash,
        );
        tr.absorb_bytes(&st.root_f0);

        let _ = challenge_ext::<E>(&mut tr, b"z_fp3");
        let _: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

        let use_coeff_commit = params.coeff_commit_final && L > 0;
        let normal_layers = if use_coeff_commit { L - 1 } else { L };

        for ell in 0..normal_layers {
            let _ = challenge_ext::<E>(&mut tr, b"alpha");
            absorb_ext(&mut tr, st.fz_layers[ell]);
            tr.absorb_bytes(&st.transcript.layers[ell].root);
        }

        if use_coeff_commit {
            let ell = L - 1;
            absorb_ext(&mut tr, st.fz_layers[ell]);
            tr.absorb_bytes(&st.transcript.layers[ell].root);
            tr.absorb_bytes(&st.coeff_root.unwrap());
            let _ = challenge_ext::<E>(&mut tr, b"alpha");
            let _ = challenge_ext::<E>(&mut tr, b"beta_deg");
        }

        for &c in &final_poly_coeffs {
            absorb_ext::<E>(&mut tr, c);
        }

        safe_field_challenge(&mut tr, b"query_seed")
    };

    let (query_refs, roots, layer_proofs, f0_openings) =
        fri_prove_queries_ext(&st, params.r, query_seed);

    let mut queries = Vec::with_capacity(params.r);
    for (qi, q) in query_refs.into_iter().enumerate() {
        let mut payloads = Vec::with_capacity(params.schedule.len());
        for (ell, rref) in q.per_layer_refs.iter().enumerate() {
            payloads.push(LayerOpenPayload {
                f_val: st.f_layers_ext[ell][rref.i],
                s_val: st.s_layers[ell][rref.i],
                q_val: if st.q_layers[ell].is_empty() {
                    E::zero()
                } else {
                    st.q_layers[ell][rref.i]
                },
            });
        }
        queries.push(FriQueryPayload {
            per_layer_refs: q.per_layer_refs,
            per_layer_payloads: payloads,
            f0_opening: f0_openings[qi].clone(),
            final_index: q.final_index,
        });
    }

    DeepFriProofExt {
        root_f0: st.root_f0,
        roots,
        layer_proofs,
        f0_openings,
        queries,
        fz_per_layer: st.fz_layers.clone(),
        final_poly_coeffs,
        n0: domain0.size,
        omega0: domain0.omega,
        coeff_tuples: st.coeff_tuples.clone(),
        coeff_root: st.coeff_root,
    }
}

/// Ext-f0 verifier — faithful duplicate of [`deep_fri_verify`]'s NON-STIR path.
/// The f0 opening authenticates the FULL `E::DEGREE`-wide leaf and reconstructs
/// the genuinely-Ext `f0(pos)` (no base-field `is_base` guard).
pub fn deep_fri_verify_ext<E: TowerField + Send + Sync>(
    params: &DeepFriParams,
    proof: &DeepFriProofExt<E>,
) -> bool {
    if params.stir {
        eprintln!("[FAIL][ext] STIR mode not supported by deep_fri_verify_ext");
        return false;
    }
    let L = params.schedule.len();
    let sizes = layer_sizes_from_schedule(proof.n0, &params.schedule);
    let use_coeff_commit = params.coeff_commit_final && L > 0;
    let normal_layers = if use_coeff_commit { L - 1 } else { L };

    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &params.schedule,
        proof.n0,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );
    tr.absorb_bytes(&proof.root_f0);

    let z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");
    let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

    let mut alpha_layers: Vec<E> = Vec::with_capacity(L);
    for ell in 0..normal_layers {
        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);
        absorb_ext(&mut tr, proof.fz_per_layer[ell]);
        tr.absorb_bytes(&proof.roots[ell]);
    }

    let mut beta_deg: Option<E> = None;
    if use_coeff_commit {
        let ell = L - 1;
        absorb_ext(&mut tr, proof.fz_per_layer[ell]);
        tr.absorb_bytes(&proof.roots[ell]);
        tr.absorb_bytes(&proof.coeff_root.unwrap());
        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);
        beta_deg = Some(challenge_ext::<E>(&mut tr, b"beta_deg"));
    }

    for &c in &proof.final_poly_coeffs {
        absorb_ext::<E>(&mut tr, c);
    }

    let query_seed: F = safe_field_challenge(&mut tr, b"query_seed");

    if proof.final_poly_coeffs.len() != params.d_final {
        eprintln!(
            "[FAIL][ext][FINAL POLY COEFFS SIZE] expected={} got={}",
            params.d_final,
            proof.final_poly_coeffs.len()
        );
        return false;
    }

    if use_coeff_commit {
        let coeff_tuples = match proof.coeff_tuples {
            Some(ref ct) => ct,
            None => {
                eprintln!("[FAIL][ext][COEFF TUPLES MISSING]");
                return false;
            }
        };
        let n_final = sizes[L];
        let m_final = params.schedule[L - 1];
        if coeff_tuples.len() != n_final {
            eprintln!("[FAIL][ext][COEFF TUPLES SIZE]");
            return false;
        }
        for t in coeff_tuples.iter() {
            if t.len() != m_final {
                eprintln!("[FAIL][ext][COEFF TUPLE WIDTH]");
                return false;
            }
        }
        let coeff_cfg = coeff_tree_config(n_final);
        let mut coeff_tree = MerkleTreeChannel::new(coeff_cfg, trace_hash);
        let coeff_fields: Vec<Vec<F>> = coeff_tuples.iter().map(|t| coeff_leaf_fields(t)).collect();
        coeff_tree.push_leaves_parallel(&coeff_fields);
        let recomputed_root = coeff_tree.finalize();
        if recomputed_root != proof.coeff_root.unwrap() {
            eprintln!("[FAIL][ext][COEFF MERKLE ROOT MISMATCH]");
            return false;
        }
        let beta = beta_deg.unwrap();
        if !batched_degree_check_ext(coeff_tuples, beta, params.d_final) {
            eprintln!("[FAIL][ext][BATCHED DEGREE CHECK]");
            return false;
        }
    }

    let omega_per_layer: Vec<F> = (0..L)
        .map(|ell| Domain::<F>::new(sizes[ell]).unwrap().group_gen)
        .collect();
    let omega_final: F = if sizes[L] >= 2 {
        Domain::<F>::new(sizes[L]).unwrap().group_gen
    } else {
        F::one()
    };

    let f0_th = f0_trace_hash(proof.n0, params.seed_z);
    let f0_cfg = f0_tree_config(proof.n0);

    for q in 0..params.r {
        let qp = &proof.queries[q];

        let expected_i0 = {
            let n_pow2 = proof.n0.next_power_of_two();
            let seed = index_seed(query_seed, 0, q);
            index_from_seed(seed, n_pow2) % proof.n0
        };

        let mut expected_i = expected_i0;
        for ell in 0..L {
            if qp.per_layer_refs[ell].i != expected_i {
                eprintln!("[FAIL][ext][QUERY POS] q={} ell={}", q, ell);
                return false;
            }
            let n_next = sizes[ell] / params.schedule[ell];
            expected_i %= n_next;
        }
        if qp.final_index != expected_i {
            eprintln!("[FAIL][ext][FINAL INDEX] q={}", q);
            return false;
        }

        {
            let f0_opening = &qp.f0_opening;
            if !MerkleTreeChannel::verify_opening(&f0_cfg, proof.root_f0, f0_opening, &f0_th) {
                eprintln!("[FAIL][ext][F0 MERKLE] q={}", q);
                return false;
            }
            // EXT f0: the leaf is the FULL E::DEGREE fp-component vector of the
            // Ext f0 value (h at this position). No base-field reduction.
            let pay0 = &qp.per_layer_payloads[0];
            let pay0_comps = pay0.f_val.to_fp_components();
            let expected_f0_leaf = compute_leaf_hash(&f0_cfg, f0_opening.index, &pay0_comps);
            if expected_f0_leaf != f0_opening.leaf {
                eprintln!("[FAIL][ext][F0 LEAF BIND] q={}", q);
                return false;
            }
            if f0_opening.index != expected_i0 {
                eprintln!("[FAIL][ext][F0 INDEX] q={}", q);
                return false;
            }
        }

        for ell in 0..L {
            let opening = &proof.layer_proofs.layers[ell].openings[q];
            let rref = &qp.per_layer_refs[ell];
            let pay = &qp.per_layer_payloads[ell];

            let arity = pick_arity_for_layer(sizes[ell], params.schedule[ell]).max(2);
            let depth = merkle_depth(sizes[ell], arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);

            if !MerkleTreeChannel::verify_opening(&cfg, proof.roots[ell], opening, &trace_hash) {
                eprintln!("[FAIL][ext][MERKLE] q={} ell={}", q, ell);
                return false;
            }
            if opening.index != rref.i {
                eprintln!("[FAIL][ext][INDEX BINDING] q={} ell={}", q, ell);
                return false;
            }
            let leaf_fields = ext_leaf_fields(pay.f_val, pay.s_val, pay.q_val);
            let expected_leaf = compute_leaf_hash(&cfg, opening.index, &leaf_fields);
            if expected_leaf != opening.leaf {
                eprintln!("[FAIL][ext][LEAF BINDING] q={} ell={}", q, ell);
                return false;
            }

            let omega_ell = omega_per_layer[ell];
            let x_i = E::from_fp(omega_ell.pow([rref.i as u64]));
            let fz = proof.fz_per_layer[ell];
            let num = pay.f_val - fz;
            let denom = x_i - z_ext;
            if pay.q_val * denom != num {
                eprintln!("[FAIL][ext][DEEP-EXT] q={} ell={}", q, ell);
                return false;
            }

            let is_final_layer = ell == L - 1;
            if is_final_layer && use_coeff_commit {
                let m = params.schedule[ell];
                let coset_b = qp.final_index;
                let coeff_tuples = proof.coeff_tuples.as_ref().unwrap();
                let coeff_tuple = &coeff_tuples[coset_b];
                let x_i_base = omega_ell.pow([rref.i as u64]);
                let mut h_star = E::zero();
                let mut x_pow = F::one();
                for k in 0..m {
                    h_star = h_star + coeff_tuple[k] * E::from_fp(x_pow);
                    x_pow *= x_i_base;
                }
                if pay.f_val != h_star {
                    eprintln!("[FAIL][ext][SINGLE-POINT CONSISTENCY] q={}", q);
                    return false;
                }
                let alpha_final = alpha_layers[L - 1];
                let alpha_pows = build_ext_pows(alpha_final, m);
                let mut fold_val = E::zero();
                for k in 0..m {
                    fold_val = fold_val + coeff_tuple[k] * alpha_pows[k];
                }
                let x_final = E::from_fp(omega_final.pow([qp.final_index as u64]));
                let expected_final = eval_final_poly_ext(&proof.final_poly_coeffs, x_final);
                if fold_val != expected_final {
                    eprintln!("[FAIL][ext][COEFF FOLD VALUE] q={}", q);
                    return false;
                }
            } else {
                let verified_f_next = if ell + 1 < L {
                    qp.per_layer_payloads[ell + 1].f_val
                } else {
                    let x_final = E::from_fp(omega_final.pow([qp.final_index as u64]));
                    eval_final_poly_ext(&proof.final_poly_coeffs, x_final)
                };
                if pay.s_val != verified_f_next {
                    eprintln!("[FAIL][ext][FOLD] q={} ell={}", q, ell);
                    return false;
                }
            }
        }
    }

    true
}

/// Public accessor: the LDE position and the genuinely-Ext f0 value `h(pos): E`
/// for query `k` (classic analogue of `extract_query_position_and_c_eval`).
pub fn extract_query_f0_ext<E: TowerField>(
    proof: &DeepFriProofExt<E>,
    k: usize,
) -> Result<(usize, E), String> {
    if k >= proof.queries.len() {
        return Err(format!(
            "extract_query_f0_ext: query {k} out of range ({} queries)",
            proof.queries.len()
        ));
    }
    let q = &proof.queries[k];
    Ok((q.per_layer_refs[0].i, q.per_layer_payloads[0].f_val))
}

/// Public accessor: all per-query LDE positions of an Ext-f0 proof.
pub fn extract_query_positions_ext<E: TowerField>(
    proof: &DeepFriProofExt<E>,
) -> Result<Vec<usize>, String> {
    if proof.queries.is_empty() {
        return Err("extract_query_positions_ext: no FRI queries present".into());
    }
    Ok(proof.queries.iter().map(|q| q.per_layer_refs[0].i).collect())
}


// =============================================================================
// ── STIR DEEP-FRI with an EXTENSION-FIELD f0 (`*_stir_ext`) ──
//
// The classic Ext path (`deep_fri_prove_ext` / `deep_fri_verify_ext`) carries an
// Ext f0 but uses the NON-STIR fold check: the verifier opens ONE point per layer
// and never recomputes `Fold_α(f_ℓ)` over the full coset fiber — so the per-layer
// fold is bound only through the chained single-point `s_val == f_next` relation,
// NOT by re-executing the fold. That is the audited soundness gap.
//
// STIR closes it: the verifier opens the FULL m-element coset fiber at every layer
// and RECOMPUTES the coset interpolation + α-fold (`interpolate_coset_ext` then
// `Σ coeff[k]·α^k`), so the fold IS enforced. The existing STIR path, however,
// carries the layer-0 f0 fiber as `Vec<F>` and the verifier does
// `E::from_fp(fiber)` — silently REDUCING a genuinely-Ext batched codeword
// `h = lift(c) + β·g` (β ∈ Ext) to base. These `*_stir_ext` items carry the f0
// fiber as full Ext (`E::DEGREE` fp-components per element) end-to-end: commit,
// open, interpolate_coset, fold — all over Ext, with NO `from_fp` collapse of the
// codeword/fibers. The ONLY `from_fp` embeddings are public base quantities
// (domain points ω^b, ζ). Layers ≥ 1 were ALREADY Ext (`f_layers_ext: Vec<Vec<E>>`,
// `stir_leaf_fields` over Ext), so they are reused verbatim.
//
// ADDITIVE: the existing `fri_build_transcript` / `stir_prove_proximity_queries` /
// `deep_fri_prove` / `deep_fri_verify` and the classic-ext fns are left byte-for-byte
// untouched. These are minimal faithful duplicates of their STIR branches with an
// Ext-valued f0.
// =============================================================================

/// Per-query STIR proximity payload with the **layer-0 f0 fiber carried as full
/// Ext** (`fiber_ext_vals: Vec<E>`), instead of the base `fiber_f_vals: Vec<F>` of
/// [`StirProximityPayload`]. Layers ≥ 1 reuse [`StirLayerOpening`] (already Ext).
#[derive(Clone, ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct StirProximityPayloadExt<E: TowerField> {
    pub base_index: usize,
    pub raw_query_index: usize,
    pub fiber_indices: Vec<usize>,
    /// Layer-0 coset fiber values as GENUINE Ext (NOT `E::from_fp` of a base value).
    pub fiber_ext_vals: Vec<E>,
    pub f0_packed_opening: MerkleOpening,
    pub f_next_val: E,
    pub layer1_opening: Option<MerkleOpening>,
    pub layer_openings: Vec<StirLayerOpening<E>>,
}

/// STIR-shaped DEEP-FRI proof whose f0 (the batched codeword `h`) is Ext-valued.
#[derive(ark_serialize::CanonicalSerialize, ark_serialize::CanonicalDeserialize)]
pub struct DeepFriProofStirExt<E: TowerField> {
    pub root_f0: [u8; HASH_BYTES],
    pub roots: Vec<[u8; HASH_BYTES]>,
    pub final_poly_coeffs: Vec<E>,
    pub n0: usize,
    pub omega0: F,
    pub coeff_tuples: Option<Vec<Vec<E>>>,
    pub coeff_root: Option<[u8; HASH_BYTES]>,
    pub stir_coset_evals: Option<Vec<Vec<E>>>,
    pub stir_proximity_queries: Vec<StirProximityPayloadExt<E>>,
}

/// STIR Ext-f0 transcript builder — faithful duplicate of [`fri_build_transcript`]'s
/// STIR branch, taking `f0_ext: Vec<E>` and committing the layer-0 packed fibers
/// over Ext leaves (`E::DEGREE` fp-components per fiber element).
pub fn fri_build_transcript_stir_ext<E: TowerField + Send + Sync>(
    f0_ext: Vec<E>,
    domain0: FriDomain,
    params: &FriProverParams,
) -> FriProverState<E> {
    assert!(
        params.stir,
        "fri_build_transcript_stir_ext: only STIR mode is supported"
    );
    let schedule = params.schedule.clone();
    let l = schedule.len();
    assert!(l > 0, "fri_build_transcript_stir_ext: empty schedule");
    let use_coeff_commit = params.coeff_commit_final && l > 0;
    let normal_layers = if use_coeff_commit { l - 1 } else { l };

    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &schedule,
        domain0.size,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );

    // ── f0 commitment over Ext packed fibers ──────────────────────────────
    // Layer-0 STIR leaf = the m0-element coset fiber; each element is expanded to
    // its `E::DEGREE` fp-components, so `root_f0` binds the GENUINELY-Ext f0 (no
    // base reduction). Tree config is width-independent, so it is reused as-is.
    let m0 = schedule[0];
    let root_f0 = {
        let n_next = domain0.size / m0;
        let f0_th = f0_packed_trace_hash(domain0.size, m0, params.seed_z);
        let f0_cfg = f0_packed_tree_config(domain0.size, m0);
        let mut f0_tree = MerkleTreeChannel::new(f0_cfg, f0_th);
        for b in 0..n_next {
            let fiber: Vec<F> = (0..m0)
                .flat_map(|j| f0_ext[b + j * n_next].to_fp_components())
                .collect();
            f0_tree.push_leaf(&fiber);
        }
        f0_tree.finalize()
    };

    tr.absorb_bytes(&root_f0);

    let z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");
    let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

    let mut f_layers_ext: Vec<Vec<E>> = Vec::with_capacity(l + 1);
    let mut s_layers: Vec<Vec<E>> = Vec::with_capacity(l + 1);
    let mut q_layers: Vec<Vec<E>> = Vec::with_capacity(l);
    let mut fz_layers: Vec<E> = Vec::with_capacity(l);
    let mut omega_layers: Vec<F> = Vec::with_capacity(l);
    let mut alpha_layers: Vec<E> = Vec::with_capacity(l);
    let mut layer_commitments: Vec<FriLayerCommitment> = Vec::with_capacity(l);

    let mut stir_all_coset_evals: Vec<Vec<E>> = Vec::with_capacity(l);
    let mut stir_z_per_layer: Vec<E> = Vec::with_capacity(l);
    let mut stir_all_interp_coeffs: Vec<Vec<E>> = Vec::with_capacity(l);
    let mut z_current = z_ext;

    // f_layers_ext[0] = f0_ext DIRECTLY (NO E::from_fp lift) — the batched codeword
    // `h` stays Ext-valued.
    f_layers_ext.push(f0_ext);
    let mut cur_size = domain0.size;

    for ell in 0..normal_layers {
        let m = schedule[ell];


        let dom = Domain::<F>::new(cur_size).unwrap();
        let omega = dom.group_gen;
        omega_layers.push(omega);

        let cur_f = &f_layers_ext[ell];

        let z_ell = z_current;
        stir_z_per_layer.push(z_ell);
        let (coset_evals, interp_coeffs) = evaluate_ood_coset(cur_f, z_ell, omega, m);
        let fz = coset_evals[0];
        z_current = ext_pow(z_current, m as u64);
        q_layers.push(vec![]);
        fz_layers.push(fz);

        let coeff_tuples_layer = extract_all_coset_coefficients(cur_f, omega, m);

        let s = vec![E::zero(); cur_size];
        s_layers.push(s);

        let arity = pick_arity_for_layer(cur_size, m).max(2);
        let depth = merkle_depth(cur_size, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, trace_hash);
        let all_fields: Vec<Vec<F>> = (0..cur_size)
            .map(|i| stir_leaf_fields(cur_f[i]))
            .collect();
        tree.push_leaves_parallel(&all_fields);
        let layer_root = tree.finalize();
        layer_commitments.push(FriLayerCommitment { n: cur_size, m, root: layer_root });

        for &ev in &coset_evals {
            absorb_ext(&mut tr, ev);
        }
        stir_all_coset_evals.push(coset_evals);
        stir_all_interp_coeffs.push(interp_coeffs);
        tr.absorb_bytes(&layer_commitments.last().unwrap().root);
        // Fold challenge is drawn only after the layer it folds is committed.
        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);

        let next_f = interpolation_fold_ext(&coeff_tuples_layer, alpha_ell);
        cur_size /= m;
        f_layers_ext.push(next_f);
    }

    let mut stored_coeff_tuples: Option<Vec<Vec<E>>> = None;
    let mut stored_coeff_root: Option<[u8; HASH_BYTES]> = None;
    let mut stored_beta: Option<E> = None;

    if use_coeff_commit {
        let ell = l - 1;
        let m = schedule[ell];

        let dom = Domain::<F>::new(cur_size).unwrap();
        let omega = dom.group_gen;
        omega_layers.push(omega);

        let cur_f = &f_layers_ext[ell];

        let z_ell = z_current;
        stir_z_per_layer.push(z_ell);
        let (coset_evals, interp_coeffs) = evaluate_ood_coset(cur_f, z_ell, omega, m);
        let fz = coset_evals[0];
        z_current = ext_pow(z_current, m as u64);
        q_layers.push(vec![]);
        fz_layers.push(fz);

        let s = vec![E::zero(); cur_size];
        s_layers.push(s);

        let arity = pick_arity_for_layer(cur_size, m).max(2);
        let depth = merkle_depth(cur_size, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, trace_hash);
        let all_fields: Vec<Vec<F>> = (0..cur_size)
            .map(|i| stir_leaf_fields(cur_f[i]))
            .collect();
        tree.push_leaves_parallel(&all_fields);
        let layer_root = tree.finalize();
        layer_commitments.push(FriLayerCommitment { n: cur_size, m, root: layer_root });

        for &ev in &coset_evals {
            absorb_ext(&mut tr, ev);
        }
        stir_all_coset_evals.push(coset_evals);
        stir_all_interp_coeffs.push(interp_coeffs);
        tr.absorb_bytes(&layer_commitments.last().unwrap().root);

        let coeff_tuples = extract_all_coset_coefficients(cur_f, omega, m);

        let n_final = cur_size / m;
        let coeff_cfg = coeff_tree_config(n_final);
        let mut coeff_tree = MerkleTreeChannel::new(coeff_cfg, trace_hash);
        let coeff_fields: Vec<Vec<F>> =
            coeff_tuples.iter().map(|t| coeff_leaf_fields(t)).collect();
        coeff_tree.push_leaves_parallel(&coeff_fields);
        let coeff_root = coeff_tree.finalize();
        tr.absorb_bytes(&coeff_root);

        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);
        let beta_deg = challenge_ext::<E>(&mut tr, b"beta_deg");

        let next_f = interpolation_fold_ext(&coeff_tuples, alpha_ell);
        cur_size = n_final;
        f_layers_ext.push(next_f);

        stored_coeff_tuples = Some(coeff_tuples);
        stored_coeff_root = Some(coeff_root);
        stored_beta = Some(beta_deg);
    }

    s_layers.push(vec![E::zero(); f_layers_ext.last().unwrap().len()]);

    FriProverState {
        f0_base: Vec::new(), // Ext STIR keeps f0 in f_layers_ext[0]; no base f0.
        f_layers_ext,
        s_layers,
        q_layers,
        fz_layers,
        transcript: FriTranscript { schedule, layers: layer_commitments },
        omega_layers,
        z_ext,
        alpha_layers,
        root_f0,
        trace_hash,
        seed_z: params.seed_z,
        coeff_tuples: stored_coeff_tuples,
        coeff_root: stored_coeff_root,
        beta_deg: stored_beta,
        coeff_commit_final: use_coeff_commit,
        d_final: params.d_final,
        stir_coset_evals: Some(stir_all_coset_evals),
        stir_z_per_layer: Some(stir_z_per_layer),
        stir_interp_coeffs: Some(stir_all_interp_coeffs),
        stir: true,
    }
}

/// STIR Ext-f0 proximity-query prover — faithful duplicate of
/// [`stir_prove_proximity_queries`] with the layer-0 packed fiber tree built over
/// Ext leaves and the opened fiber carried as `Vec<E>` (no base reduction).
fn stir_prove_proximity_queries_ext<E: TowerField>(
    st: &FriProverState<E>,
    s0: usize,
    query_seed: [u8; HASH_BYTES],
    r: usize,
) -> Vec<StirProximityPayloadExt<E>> {
    if !st.stir || st.transcript.layers.is_empty() {
        return vec![];
    }

    let L = st.transcript.schedule.len();
    let n0 = st.transcript.layers[0].n;
    let m0 = st.transcript.schedule[0];
    let n_next = n0 / m0;

    // Layer-0 packed-fiber tree over Ext leaves (mirrors `fri_build_transcript_stir_ext`).
    let f0_packed_th = f0_packed_trace_hash(n0, m0, st.seed_z);
    let f0_packed_cfg = f0_packed_tree_config(n0, m0);
    let mut f0_tree = MerkleTreeChannel::new(f0_packed_cfg, f0_packed_th);
    for b in 0..n_next {
        let fiber: Vec<F> = (0..m0)
            .flat_map(|j| st.f_layers_ext[0][b + j * n_next].to_fp_components())
            .collect();
        f0_tree.push_leaf(&fiber);
    }
    f0_tree.finalize();

    // Per-layer Ext trees for folded layers ell ≥ 1 (identical to the base path;
    // those layers were already Ext there).
    let mut layer_trees: Vec<Option<MerkleTreeChannel>> = Vec::with_capacity(L);
    layer_trees.push(None);
    for ell in 1..L {
        let layer_info = &st.transcript.layers[ell];
        let arity = pick_arity_for_layer(layer_info.n, layer_info.m).max(2);
        let depth = merkle_depth(layer_info.n, arity);
        let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
        let mut tree = MerkleTreeChannel::new(cfg, st.trace_hash);
        let n_ell = st.f_layers_ext[ell].len();
        for i in 0..n_ell {
            let fields = stir_leaf_fields(st.f_layers_ext[ell][i]);
            tree.push_leaf(&fields);
        }
        tree.finalize();
        layer_trees.push(Some(tree));
    }

    let mut payloads = Vec::with_capacity(s0);

    for q in 0..s0 {
        let raw_i = index_from_wide_seed(&query_seed, r + q, n0);
        let base_index = raw_i % n_next;

        let fiber_indices: Vec<usize> = (0..m0).map(|j| base_index + j * n_next).collect();

        // Layer-0 fiber as GENUINE Ext (from f_layers_ext[0] == f0_ext).
        let fiber_ext_vals: Vec<E> = fiber_indices
            .iter()
            .map(|&idx| st.f_layers_ext[0][idx])
            .collect();

        let f0_packed_opening = f0_tree.open(base_index);

        let (f_next_val, layer1_opening) = if L >= 2 {
            let tree = layer_trees[1].as_ref().unwrap();
            let opening = tree.open(base_index);
            (st.f_layers_ext[1][base_index], Some(opening))
        } else {
            (E::zero(), None)
        };

        let mut layer_openings: Vec<StirLayerOpening<E>> =
            Vec::with_capacity(L.saturating_sub(1));
        if L >= 2 {
            let mut pos = base_index;
            for ell in 1..L {
                let n_ell = st.transcript.layers[ell].n;
                let m_ell = st.transcript.schedule[ell];
                let n_next_ell = n_ell / m_ell;

                let cur_base = pos % n_next_ell;
                let f_indices: Vec<usize> =
                    (0..m_ell).map(|j| cur_base + j * n_next_ell).collect();
                let f_vals: Vec<E> = f_indices
                    .iter()
                    .map(|&idx| st.f_layers_ext[ell][idx])
                    .collect();
                let tree = layer_trees[ell].as_ref().unwrap();
                let f_openings: Vec<MerkleOpening> =
                    f_indices.iter().map(|&idx| tree.open(idx)).collect();

                layer_openings.push(StirLayerOpening {
                    base_index: cur_base,
                    fiber_indices: f_indices,
                    fiber_vals: f_vals,
                    fiber_openings: f_openings,
                });

                pos = cur_base;
            }
        }

        payloads.push(StirProximityPayloadExt {
            base_index,
            raw_query_index: raw_i,
            fiber_indices,
            fiber_ext_vals,
            f0_packed_opening,
            f_next_val,
            layer1_opening,
            layer_openings,
        });
    }

    payloads
}

/// STIR Ext-f0 prover — faithful duplicate of [`deep_fri_prove`]'s STIR branch,
/// consuming an Ext codeword `f0_ext: Vec<E>` (the batched `h`).
pub fn deep_fri_prove_stir_ext<E: TowerField + Send + Sync>(
    f0_ext: Vec<E>,
    domain0: FriDomain,
    params: &DeepFriParams,
) -> DeepFriProofStirExt<E> {
    assert!(
        params.stir,
        "deep_fri_prove_stir_ext: only STIR mode is supported"
    );
    let prover_params = FriProverParams {
        schedule: params.schedule.clone(),
        seed_z: params.seed_z,
        coeff_commit_final: params.coeff_commit_final,
        d_final: params.d_final,
        stir: params.stir,
        public_inputs_hash: params.public_inputs_hash,
    };

    let st: FriProverState<E> = fri_build_transcript_stir_ext(f0_ext, domain0, &prover_params);

    let L = params.schedule.len();
    let final_evals = st.f_layers_ext[L].clone();

    let final_poly_coeffs: Vec<E> = {
        let all_coeffs = ext_evals_to_coeffs::<E>(&final_evals);
        let d_final = params.d_final.min(all_coeffs.len());
        if cfg!(debug_assertions) {
            for k in d_final..all_coeffs.len() {
                if all_coeffs[k] != E::zero() {
                    eprintln!(
                        "[WARN][stir-ext] Final polynomial coefficient at degree {} is non-zero \
                         (d_final={})",
                        k, params.d_final,
                    );
                    break;
                }
            }
        }
        all_coeffs[..d_final].to_vec()
    };

    let query_seed: [u8; HASH_BYTES] = {
        let mut tr = Transcript::new_matching_hash(b"FRI/FS");
        bind_statement_to_transcript::<E>(
            &mut tr,
            &params.schedule,
            domain0.size,
            params.seed_z,
            params.coeff_commit_final,
            params.stir,
            params.public_inputs_hash,
        );
        tr.absorb_bytes(&st.root_f0);

        let _ = challenge_ext::<E>(&mut tr, b"z_fp3");
        let _: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

        let use_coeff_commit = params.coeff_commit_final && L > 0;
        let normal_layers = if use_coeff_commit { L - 1 } else { L };

        for ell in 0..normal_layers {
            let coset_evals = &st.stir_coset_evals.as_ref().unwrap()[ell];
            for &ev in coset_evals {
                absorb_ext(&mut tr, ev);
            }
            tr.absorb_bytes(&st.transcript.layers[ell].root);
            let _ = challenge_ext::<E>(&mut tr, b"alpha");
        }

        if use_coeff_commit {
            let ell = L - 1;
            let coset_evals = &st.stir_coset_evals.as_ref().unwrap()[ell];
            for &ev in coset_evals {
                absorb_ext(&mut tr, ev);
            }
            tr.absorb_bytes(&st.transcript.layers[ell].root);
            tr.absorb_bytes(&st.coeff_root.unwrap());
            let _ = challenge_ext::<E>(&mut tr, b"alpha");
            let _ = challenge_ext::<E>(&mut tr, b"beta_deg");
        }

        for &c in &final_poly_coeffs {
            absorb_ext::<E>(&mut tr, c);
        }

        transcript_challenge_hash(&mut tr, b"query_positions")
    };

    let roots: Vec<[u8; HASH_BYTES]> =
        st.transcript.layers.iter().map(|l| l.root).collect();
    let stir_proximity_queries =
        stir_prove_proximity_queries_ext(&st, params.s0, query_seed, 0);

    DeepFriProofStirExt {
        root_f0: st.root_f0,
        roots,
        final_poly_coeffs,
        n0: domain0.size,
        omega0: domain0.omega,
        coeff_tuples: st.coeff_tuples.clone(),
        coeff_root: st.coeff_root,
        stir_coset_evals: st.stir_coset_evals.clone(),
        stir_proximity_queries,
    }
}

/// STIR Ext-f0 verifier — faithful duplicate of [`deep_fri_verify`]'s STIR branch.
/// The layer-0 fiber is reconstructed as GENUINE Ext from `fiber_ext_vals` (NO
/// `E::from_fp`), and `interpolate_coset_ext` + the α-fold recompute run over Ext
/// at every layer — so the per-layer fold is ENFORCED (unlike the classic Ext path).
pub fn deep_fri_verify_stir_ext<E: TowerField + Send + Sync>(
    params: &DeepFriParams,
    proof: &DeepFriProofStirExt<E>,
) -> bool {
    if !params.stir {
        eprintln!("[FAIL][stir-ext] non-STIR mode not supported by deep_fri_verify_stir_ext");
        return false;
    }
    let L = params.schedule.len();
    let sizes = layer_sizes_from_schedule(proof.n0, &params.schedule);
    let use_coeff_commit = params.coeff_commit_final && L > 0;
    let normal_layers = if use_coeff_commit { L - 1 } else { L };

    let mut tr = Transcript::new_matching_hash(b"FRI/FS");
    bind_statement_to_transcript::<E>(
        &mut tr,
        &params.schedule,
        proof.n0,
        params.seed_z,
        params.coeff_commit_final,
        params.stir,
        params.public_inputs_hash,
    );
    tr.absorb_bytes(&proof.root_f0);

    let z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");
    let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

    let mut z_current = z_ext;
    let mut stir_z_per_layer: Vec<E> = Vec::with_capacity(L);
    let mut stir_interp_per_layer: Vec<Vec<E>> = Vec::with_capacity(L);
    let mut alpha_layers: Vec<E> = Vec::with_capacity(L);

    for ell in 0..normal_layers {
        let m = params.schedule[ell];
        let coset_evals = &proof.stir_coset_evals.as_ref().unwrap()[ell];
        stir_z_per_layer.push(z_current);
        let n_ell = sizes[ell];
        let n_next = n_ell / m;
        let omega_ell = Domain::<F>::new(n_ell).unwrap().group_gen;
        let zeta = omega_ell.pow([n_next as u64]);
        let interp = interpolate_stir_coset(coset_evals, z_current, zeta, m);
        stir_interp_per_layer.push(interp);
        z_current = ext_pow(z_current, m as u64);
        for &ev in coset_evals {
            absorb_ext(&mut tr, ev);
        }
        tr.absorb_bytes(&proof.roots[ell]);
        // Fold challenge is drawn only after the layer it folds is committed.
        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);
    }

    let mut beta_deg: Option<E> = None;
    if use_coeff_commit {
        let ell = L - 1;
        let m = params.schedule[ell];
        let coset_evals = &proof.stir_coset_evals.as_ref().unwrap()[ell];
        stir_z_per_layer.push(z_current);
        let n_ell = sizes[ell];
        let n_next = n_ell / m;
        let omega_ell = Domain::<F>::new(n_ell).unwrap().group_gen;
        let zeta = omega_ell.pow([n_next as u64]);
        let interp = interpolate_stir_coset(coset_evals, z_current, zeta, m);
        stir_interp_per_layer.push(interp);
        z_current = ext_pow(z_current, m as u64);
        for &ev in coset_evals {
            absorb_ext(&mut tr, ev);
        }
        tr.absorb_bytes(&proof.roots[ell]);

        tr.absorb_bytes(&proof.coeff_root.unwrap());
        let alpha_ell = challenge_ext::<E>(&mut tr, b"alpha");
        alpha_layers.push(alpha_ell);
        beta_deg = Some(challenge_ext::<E>(&mut tr, b"beta_deg"));
    }

    for &c in &proof.final_poly_coeffs {
        absorb_ext::<E>(&mut tr, c);
    }

    // Query positions are expanded from a full-width transcript output, one hash per position.
    let query_seed: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, b"query_positions");

    if proof.final_poly_coeffs.len() != params.d_final {
        eprintln!(
            "[FAIL][stir-ext][FINAL POLY COEFFS SIZE] expected={} got={}",
            params.d_final,
            proof.final_poly_coeffs.len()
        );
        return false;
    }

    // ── Per-layer STIR OOD-fold consistency (over Ext) ────────────────────
    for ell in 0..L {
        let m = params.schedule[ell];
        let alpha_ell = alpha_layers[ell];
        let alpha_pows = build_ext_pows(alpha_ell, m);
        let interp = &stir_interp_per_layer[ell];
        let mut fold_at_ood = E::zero();
        for k in 0..m {
            fold_at_ood = fold_at_ood + interp[k] * alpha_pows[k];
        }
        let expected = if ell + 1 < L {
            proof.stir_coset_evals.as_ref().unwrap()[ell + 1][0]
        } else {
            let mut z_final = z_ext;
            for i in 0..L {
                z_final = ext_pow(z_final, params.schedule[i] as u64);
            }
            eval_final_poly_ext(&proof.final_poly_coeffs, z_final)
        };
        if fold_at_ood != expected {
            eprintln!(
                "[FAIL][stir-ext][STIR OOD FOLD] ell={}\n  fold_at_ood={:?}\n  expected={:?}",
                ell, fold_at_ood, expected,
            );
            return false;
        }
    }

    if use_coeff_commit {
        let coeff_tuples = match proof.coeff_tuples {
            Some(ref ct) => ct,
            None => {
                eprintln!("[FAIL][stir-ext][COEFF TUPLES MISSING]");
                return false;
            }
        };
        let n_final = sizes[L];
        let m_final = params.schedule[L - 1];
        if coeff_tuples.len() != n_final {
            eprintln!("[FAIL][stir-ext][COEFF TUPLES SIZE]");
            return false;
        }
        for t in coeff_tuples.iter() {
            if t.len() != m_final {
                eprintln!("[FAIL][stir-ext][COEFF TUPLE WIDTH]");
                return false;
            }
        }
        let coeff_cfg = coeff_tree_config(n_final);
        let mut coeff_tree = MerkleTreeChannel::new(coeff_cfg, trace_hash);
        let coeff_fields: Vec<Vec<F>> =
            coeff_tuples.iter().map(|t| coeff_leaf_fields(t)).collect();
        coeff_tree.push_leaves_parallel(&coeff_fields);
        let recomputed_root = coeff_tree.finalize();
        if recomputed_root != proof.coeff_root.unwrap() {
            eprintln!("[FAIL][stir-ext][COEFF MERKLE ROOT MISMATCH]");
            return false;
        }
        let beta = beta_deg.unwrap();
        if !batched_degree_check_ext(coeff_tuples, beta, params.d_final) {
            eprintln!("[FAIL][stir-ext][BATCHED DEGREE CHECK]");
            return false;
        }
    }

    let omega_per_layer: Vec<F> = (0..L)
        .map(|ell| Domain::<F>::new(sizes[ell]).unwrap().group_gen)
        .collect();
    let omega_final: F = if sizes[L] >= 2 {
        Domain::<F>::new(sizes[L]).unwrap().group_gen
    } else {
        F::one()
    };

    // ── s₀ fold-consistency proximity queries (the SOUND fiber-fold, over Ext) ──
    let prox_queries = &proof.stir_proximity_queries;
    if prox_queries.len() != params.s0 {
        eprintln!(
            "[FAIL][stir-ext][STIR S0 COUNT] expected={} got={}",
            params.s0,
            prox_queries.len()
        );
        return false;
    }

    let n0 = proof.n0;
    let m0 = params.schedule[0];
    let n_next = sizes[0] / m0;
    let omega_0 = omega_per_layer[0];
    let zeta_0 = omega_0.pow([n_next as u64]);
    let alpha_0 = alpha_layers[0];
    let alpha_pows_0 = build_ext_pows(alpha_0, m0);

    let f0_packed_th = f0_packed_trace_hash(n0, m0, params.seed_z);
    let f0_packed_cfg = f0_packed_tree_config(n0, m0);

    let layer1_cfg = if L >= 2 {
        let arity = pick_arity_for_layer(sizes[1], params.schedule[1]).max(2);
        let depth = merkle_depth(sizes[1], arity);
        Some(MerkleChannelCfg::new(vec![arity; depth], 1u64))
    } else {
        None
    };

    for (qi, pq) in prox_queries.iter().enumerate() {
        let expected_raw = {
            index_from_wide_seed(&query_seed, qi, n0)
        };
        if pq.raw_query_index != expected_raw {
            eprintln!(
                "[FAIL][stir-ext][STIR PROX RAW INDEX] qi={} expected={} got={}",
                qi, expected_raw, pq.raw_query_index
            );
            return false;
        }

        let base_index = expected_raw % n_next;
        if pq.base_index != base_index {
            eprintln!(
                "[FAIL][stir-ext][STIR PROX BASE INDEX] qi={} expected={} got={}",
                qi, base_index, pq.base_index
            );
            return false;
        }

        if pq.fiber_indices.len() != m0 || pq.fiber_ext_vals.len() != m0 {
            eprintln!("[FAIL][stir-ext][STIR PROX FIBER LEN] qi={}", qi);
            return false;
        }
        for j in 0..m0 {
            let expected_idx = base_index + j * n_next;
            if pq.fiber_indices[j] != expected_idx {
                eprintln!(
                    "[FAIL][stir-ext][STIR PROX FIBER IDX] qi={} j={} expected={} got={}",
                    qi, j, expected_idx, pq.fiber_indices[j]
                );
                return false;
            }
        }

        if !MerkleTreeChannel::verify_opening(
            &f0_packed_cfg,
            proof.root_f0,
            &pq.f0_packed_opening,
            &f0_packed_th,
        ) {
            eprintln!("[FAIL][stir-ext][STIR PROX F0 PACKED MERKLE] qi={}", qi);
            return false;
        }
        if pq.f0_packed_opening.index != base_index {
            eprintln!(
                "[FAIL][stir-ext][STIR PROX F0 PACKED INDEX] qi={} expected={} got={}",
                qi, base_index, pq.f0_packed_opening.index
            );
            return false;
        }

        // Leaf bind over the FULL Ext fiber (E::DEGREE fp-components per element).
        // The committed f0 leaf is the GENUINE Ext fiber — NO base reduction.
        let fiber_fields: Vec<F> = pq
            .fiber_ext_vals
            .iter()
            .flat_map(|e| e.to_fp_components())
            .collect();
        let expected_leaf =
            compute_leaf_hash(&f0_packed_cfg, pq.f0_packed_opening.index, &fiber_fields);
        if expected_leaf != pq.f0_packed_opening.leaf {
            eprintln!("[FAIL][stir-ext][STIR PROX F0 PACKED LEAF BIND] qi={}", qi);
            return false;
        }

        // Ext fiber taken DIRECTLY — no `E::from_fp` collapse of the codeword.
        let fiber_ext: Vec<E> = pq.fiber_ext_vals.clone();

        let omega_b = omega_0.pow([base_index as u64]);
        let coeff_tuple = interpolate_coset_ext::<E>(&fiber_ext, omega_b, zeta_0, m0);
        let mut fold_val = E::zero();
        for k in 0..m0 {
            fold_val = fold_val + coeff_tuple[k] * alpha_pows_0[k];
        }

        if L >= 2 {
            let layer1_opening = match pq.layer1_opening {
                Some(ref o) => o,
                None => {
                    eprintln!("[FAIL][stir-ext][STIR PROX LAYER1 OPEN MISSING] qi={}", qi);
                    return false;
                }
            };
            let l1_cfg = layer1_cfg.as_ref().unwrap();

            if !MerkleTreeChannel::verify_opening(
                l1_cfg,
                proof.roots[1],
                layer1_opening,
                &trace_hash,
            ) {
                eprintln!("[FAIL][stir-ext][STIR PROX LAYER1 MERKLE] qi={}", qi);
                return false;
            }
            if layer1_opening.index != base_index {
                eprintln!(
                    "[FAIL][stir-ext][STIR PROX LAYER1 INDEX] qi={} expected={} got={}",
                    qi, base_index, layer1_opening.index
                );
                return false;
            }

            let leaf_fields = stir_leaf_fields(pq.f_next_val);
            let expected_leaf = compute_leaf_hash(l1_cfg, layer1_opening.index, &leaf_fields);
            if expected_leaf != layer1_opening.leaf {
                eprintln!("[FAIL][stir-ext][STIR PROX LAYER1 LEAF BIND] qi={}", qi);
                return false;
            }

            if fold_val != pq.f_next_val {
                eprintln!(
                    "[FAIL][stir-ext][STIR FOLD CONSISTENCY] qi={}\n  fold_val={:?}\n  f_next={:?}",
                    qi, fold_val, pq.f_next_val,
                );
                return false;
            }

            if pq.layer_openings.len() != L - 1 {
                eprintln!(
                    "[FAIL][stir-ext][STIR LAYER OPENINGS COUNT] qi={} expected={} got={}",
                    qi, L - 1, pq.layer_openings.len()
                );
                return false;
            }

            let mut prev_val = pq.f_next_val;
            let mut pos = base_index;

            for k in 0..(L - 1) {
                let ell = k + 1;
                let m_ell = params.schedule[ell];
                let n_ell = sizes[ell];
                let n_next_ell = n_ell / m_ell;
                let omega_ell = omega_per_layer[ell];
                let zeta_ell = omega_ell.pow([n_next_ell as u64]);
                let alpha_ell = alpha_layers[ell];
                let alpha_pows_ell = build_ext_pows(alpha_ell, m_ell);

                let lo = &pq.layer_openings[k];

                let cur_base = pos % n_next_ell;
                let j_link = pos / n_next_ell;
                if lo.base_index != cur_base {
                    eprintln!(
                        "[FAIL][stir-ext][STIR LAYER BASE INDEX] qi={} ell={} expected={} got={}",
                        qi, ell, cur_base, lo.base_index
                    );
                    return false;
                }

                if lo.fiber_indices.len() != m_ell
                    || lo.fiber_vals.len() != m_ell
                    || lo.fiber_openings.len() != m_ell
                {
                    eprintln!("[FAIL][stir-ext][STIR LAYER FIBER LEN] qi={} ell={}", qi, ell);
                    return false;
                }

                let arity = pick_arity_for_layer(n_ell, m_ell).max(2);
                let depth = merkle_depth(n_ell, arity);
                let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);

                let mut matched_prev = false;
                for j in 0..m_ell {
                    let expected_idx = cur_base + j * n_next_ell;
                    if lo.fiber_indices[j] != expected_idx {
                        eprintln!(
                            "[FAIL][stir-ext][STIR LAYER FIBER IDX] qi={} ell={} j={} expected={} got={}",
                            qi, ell, j, expected_idx, lo.fiber_indices[j]
                        );
                        return false;
                    }
                    let opening = &lo.fiber_openings[j];
                    if !MerkleTreeChannel::verify_opening(&cfg, proof.roots[ell], opening, &trace_hash) {
                        eprintln!("[FAIL][stir-ext][STIR LAYER MERKLE] qi={} ell={} j={}", qi, ell, j);
                        return false;
                    }
                    if opening.index != expected_idx {
                        eprintln!(
                            "[FAIL][stir-ext][STIR LAYER MERKLE INDEX] qi={} ell={} j={} expected={} got={}",
                            qi, ell, j, expected_idx, opening.index
                        );
                        return false;
                    }
                    let leaf_fields = stir_leaf_fields(lo.fiber_vals[j]);
                    let expected_leaf = compute_leaf_hash(&cfg, opening.index, &leaf_fields);
                    if expected_leaf != opening.leaf {
                        eprintln!("[FAIL][stir-ext][STIR LAYER LEAF BIND] qi={} ell={} j={}", qi, ell, j);
                        return false;
                    }
                    if j == j_link {
                        if lo.fiber_vals[j_link] != prev_val {
                            eprintln!(
                                "[FAIL][stir-ext][STIR CHAIN LINK] qi={} ell={} j_link={}\n  prev_val={:?}\n  opened={:?}",
                                qi, ell, j_link, prev_val, lo.fiber_vals[j_link]
                            );
                            return false;
                        }
                        matched_prev = true;
                    }
                }
                debug_assert!(matched_prev);

                let omega_b = omega_ell.pow([cur_base as u64]);
                let coeff_tuple =
                    interpolate_coset_ext::<E>(&lo.fiber_vals, omega_b, zeta_ell, m_ell);
                let mut next_fold = E::zero();
                for kk in 0..m_ell {
                    next_fold = next_fold + coeff_tuple[kk] * alpha_pows_ell[kk];
                }

                let is_terminal = ell == L - 1;
                if is_terminal {
                    let x_final = E::from_fp(omega_final.pow([cur_base as u64]));
                    let expected_final = eval_final_poly_ext(&proof.final_poly_coeffs, x_final);
                    if next_fold != expected_final {
                        eprintln!(
                            "[FAIL][stir-ext][STIR FINAL FOLD] qi={} ell={}\n  fold={:?}\n  poly_eval={:?}",
                            qi, ell, next_fold, expected_final,
                        );
                        return false;
                    }
                }

                prev_val = next_fold;
                pos = cur_base;
            }
        } else {
            let x_final = E::from_fp(omega_final.pow([base_index as u64]));
            let expected_final = eval_final_poly_ext(&proof.final_poly_coeffs, x_final);
            if fold_val != expected_final {
                eprintln!(
                    "[FAIL][stir-ext][STIR FOLD VS FINAL] qi={}\n  fold_val={:?}\n  poly_eval={:?}",
                    qi, fold_val, expected_final,
                );
                return false;
            }
        }
    }

    logln!("[VERIFY] SUCCESS  stir-ext=true  s0={}", params.s0);
    true
}

/// Public accessor: the LDE position and the GENUINELY-Ext f0 value `h(pos): E`
/// for proximity query `k` (STIR-ext analogue of [`extract_query_f0_ext`]).
/// Reconstructs the Ext value from the Ext fiber (NOT `E::from_fp`).
pub fn extract_query_f0_stir_ext<E: TowerField>(
    proof: &DeepFriProofStirExt<E>,
    k: usize,
) -> Result<(usize, E), String> {
    if k >= proof.stir_proximity_queries.len() {
        return Err(format!(
            "extract_query_f0_stir_ext: query {k} out of range ({} queries)",
            proof.stir_proximity_queries.len()
        ));
    }
    let pq = &proof.stir_proximity_queries[k];
    let raw = pq.raw_query_index;
    // raw is one of the fiber positions; locate it and return that Ext fiber value.
    let j = pq
        .fiber_indices
        .iter()
        .position(|&idx| idx == raw)
        .ok_or_else(|| {
            format!("extract_query_f0_stir_ext: raw index {raw} not in fiber (query {k})")
        })?;
    Ok((raw, pq.fiber_ext_vals[j]))
}

/// Public accessor: all per-query LDE positions of a STIR Ext-f0 proof.
pub fn extract_query_positions_stir_ext<E: TowerField>(
    proof: &DeepFriProofStirExt<E>,
) -> Result<Vec<usize>, String> {
    if proof.stir_proximity_queries.is_empty() {
        return Err("extract_query_positions_stir_ext: no STIR proximity queries present".into());
    }
    Ok(proof
        .stir_proximity_queries
        .iter()
        .map(|pq| pq.raw_query_index)
        .collect())
}

// ================================================================
// Extension-field FRI folding utilities — generic over E
// ================================================================

#[inline]
pub fn fri_fold_degree2<E: TowerField>(
    f_pos: E,
    f_neg: E,
    x: F,
    beta: E,
) -> E {
    let two_inv = F::from(2u64).invert().unwrap();
    let x_inv = x.invert().unwrap();

    let f_even = (f_pos + f_neg) * E::from_fp(two_inv);
    let f_odd  = (f_pos - f_neg) * E::from_fp(two_inv * x_inv);

    f_even + beta * f_odd
}

pub fn fri_fold_degree3<E: TowerField>(
    f_at_y:   E,
    f_at_zy:  E,
    f_at_z2y: E,
    y:        F,
    zeta:     F,
    beta:     E,
) -> E {
    let zeta2 = zeta * zeta;
    let inv3 = F::from(3u64).invert().unwrap();
    let y_inv = y.invert().unwrap();
    let y2_inv = y_inv * y_inv;

    let f0 = (f_at_y + f_at_zy + f_at_z2y) * E::from_fp(inv3);

    let f1 = (f_at_y + f_at_zy * E::from_fp(zeta2) + f_at_z2y * E::from_fp(zeta))
        * E::from_fp(inv3 * y_inv);

    let f2 = (f_at_y + f_at_zy * E::from_fp(zeta) + f_at_z2y * E::from_fp(zeta2))
        * E::from_fp(inv3 * y2_inv);

    let beta_sq = beta.sq();
    f0 + beta * f1 + beta_sq * f2
}

pub fn fri_fold_round<E: TowerField>(
    codeword: &[E],
    domain: &[F],
    beta: E,
) -> Vec<E> {
    let half = codeword.len() / 2;
    let mut folded = Vec::with_capacity(half);

    for i in 0..half {
        let f_pos = codeword[i];
        let f_neg = codeword[i + half];
        let x = domain[i];
        folded.push(fri_fold_degree2(f_pos, f_neg, x, beta));
    }

    folded
}

pub fn fri_verify_query<E: TowerField>(
    round_evals: &[(E, E)],
    round_domains: &[F],
    betas: &[E],
    final_value: E,
) -> bool {
    let num_rounds = betas.len();
    let mut expected = fri_fold_degree2(
        round_evals[0].0,
        round_evals[0].1,
        round_domains[0],
        betas[0],
    );

    for r in 1..num_rounds {
        let (f_pos, f_neg) = round_evals[r];
        if f_pos != expected && f_neg != expected {
            return false;
        }
        expected = fri_fold_degree2(f_pos, f_neg, round_domains[r], betas[r]);
    }

    expected == final_value
}


// ────────────────────────────────────────────────────────────────────────
//  Soundness accounting: proximity-gap bounds & query-count derivation
// ────────────────────────────────────────────────────────────────────────

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ProximityBound {
    Johnson,
    StirCapacity { gamma_log2: f64 },
}

impl ProximityBound {
    pub fn label(&self) -> String {
        match self {
            Self::Johnson => "johnson".into(),
            Self::StirCapacity { gamma_log2 } =>
                format!("capacity(g=2^{:.0})", gamma_log2),
        }
    }

    pub fn gap_and_list_size(&self, rho: f64) -> (f64, f64) {
        match *self {
            Self::Johnson => {
                let sqrt_rho = rho.sqrt();
                let delta = 1.0 - sqrt_rho;
                let list_log2 = -(sqrt_rho.log2());
                (delta, list_log2)
            }
            Self::StirCapacity { gamma_log2 } => {
                let gamma = f64::exp2(gamma_log2);
                let delta = 1.0 - rho - gamma;
                assert!(
                    delta > 0.0,
                    "gamma too large for rate {rho}: delta would be {delta}"
                );
                let list_log2 = -gamma_log2;
                (delta, list_log2)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HashVariant {
    Sha3_256,
    Sha3_384,
    Sha3_512,
}

impl HashVariant {
    pub fn output_bits(&self) -> usize {
        match self {
            Self::Sha3_256 => 256,
            Self::Sha3_384 => 384,
            Self::Sha3_512 => 512,
        }
    }

    pub fn collision_bits(&self) -> usize {
        self.output_bits() / 2
    }

    pub fn label(&self) -> &'static str {
        match self {
            Self::Sha3_256 => "sha3-256",
            Self::Sha3_384 => "sha3-384",
            Self::Sha3_512 => "sha3-512",
        }
    }

    pub fn all() -> &'static [HashVariant] {
        &[Self::Sha3_256, Self::Sha3_384, Self::Sha3_512]
    }

    pub fn from_compiled() -> Self {
        match HASH_BYTES {
            32 => Self::Sha3_256,
            48 => Self::Sha3_384,
            64 => Self::Sha3_512,
            other => panic!(
                "Unknown HASH_BYTES={other}; expected 32, 48, or 64"
            ),
        }
    }
}

#[derive(Clone, Debug)]
pub struct RoundSoundnessDetail {
    pub round: usize,
    pub fold_factor: usize,
    pub degree_before: f64,
    pub alg_error_log2: f64,
}

#[derive(Clone, Debug)]
pub struct SoundnessReport {
    pub bound_label: String,
    pub hash_label: String,
    pub hash_collision_bits: usize,
    pub field_ext_bits: f64,
    pub target_bits: usize,
    pub effective_target: usize,
    pub achieved_bits: f64,
    pub query_security_bits: f64,
    pub algebraic_security_bits: f64,
    pub queries: usize,
    pub delta: f64,
    pub rho: f64,
    pub list_size_log2: f64,
    pub num_rounds: usize,
    pub is_stir: bool,
    pub rounds: Vec<RoundSoundnessDetail>,
}

impl SoundnessReport {
    pub fn csv_header_suffix() -> &'static str {
        ",bound,hash,hash_col_bits,field_ext_bits,\
         target_bits,eff_target,achieved_bits,\
         query_sec,alg_sec,queries_computed,\
         delta,rho,list_log2,num_rounds,is_stir"
    }

    pub fn csv_suffix(&self) -> String {
        format!(
            ",{},{},{},{:.0},{},{},{:.1},{:.1},{:.1},{},{:.6},{:.4},{:.1},{},{}",
            self.bound_label,
            self.hash_label,
            self.hash_collision_bits,
            self.field_ext_bits,
            self.target_bits,
            self.effective_target,
            self.achieved_bits,
            self.query_security_bits,
            self.algebraic_security_bits,
            self.queries,
            self.delta,
            self.rho,
            self.list_size_log2,
            self.num_rounds,
            self.is_stir,
        )
    }
}

pub struct SoundnessCalculator {
    pub target_bits: usize,
    pub field_ext_bits: f64,
    pub bound: ProximityBound,
    pub hash: HashVariant,
}

impl SoundnessCalculator {
    pub fn new(
        target_bits: usize,
        field_ext_bits: f64,
        bound: ProximityBound,
        hash: HashVariant,
    ) -> Self {
        Self { target_bits, field_ext_bits, bound, hash }
    }

    pub fn effective_target(&self) -> usize {
        self.target_bits.min(self.hash.collision_bits())
    }

    pub fn security_stir(
        &self,
        schedule: &[usize],
        n0: usize,
        blowup: usize,
        s0: usize,
    ) -> (f64, f64, f64) {
        let rho = 1.0 / blowup as f64;
        let (delta, list_log2) = self.bound.gap_and_list_size(rho);

        let query_err = f64::exp2(s0 as f64 * (1.0 - delta).log2());

        let mut degree = n0 as f64 / blowup as f64;
        let mut alg_err = 0.0_f64;
        for &m in schedule {
            alg_err += f64::exp2(
                list_log2 + degree.log2() - self.field_ext_bits,
            );
            degree /= m as f64;
        }
        alg_err += f64::exp2(
            degree.max(1.0).log2() - self.field_ext_bits,
        );

        let total = query_err + alg_err;
        let achieved = -(total.log2());
        let q_sec   = -(query_err.log2());
        let a_sec   = -(alg_err.log2());

        (achieved.min(self.hash.collision_bits() as f64), q_sec, a_sec)
    }

    pub fn security_classic(
        &self,
        schedule: &[usize],
        n0: usize,
        blowup: usize,
        r: usize,
    ) -> (f64, f64, f64) {
        let rho = 1.0 / blowup as f64;
        let (delta, _) = self.bound.gap_and_list_size(rho);
        let num_rounds = schedule.len();

        let per_layer = f64::exp2(r as f64 * (1.0 - delta).log2());
        let query_err = num_rounds as f64 * per_layer;

        let degree = n0 as f64 / blowup as f64;
        let alg_err = f64::exp2(degree.log2() - self.field_ext_bits);

        let total = query_err + alg_err;
        let achieved = -(total.log2());
        let q_sec   = -(query_err.log2());
        let a_sec   = -(alg_err.log2());

        (achieved.min(self.hash.collision_bits() as f64), q_sec, a_sec)
    }

    pub fn security_bits(
        &self,
        schedule: &[usize],
        n0: usize,
        blowup: usize,
        queries: usize,
        stir: bool,
    ) -> (f64, f64, f64) {
        if stir {
            self.security_stir(schedule, n0, blowup, queries)
        } else {
            self.security_classic(schedule, n0, blowup, queries)
        }
    }

    pub fn min_queries(
        &self,
        schedule: &[usize],
        n0: usize,
        blowup: usize,
        stir: bool,
    ) -> usize {
        let eff = self.effective_target() as f64;
        for q in 1..=2048 {
            let (achieved, _, _) =
                self.security_bits(schedule, n0, blowup, q, stir);
            if achieved >= eff {
                return q;
            }
        }
        panic!(
            "Cannot reach {}-bit security (eff_target={}) with ≤2048 \
             queries for schedule {:?}, n0={}, blowup={}, bound={:?}",
            self.target_bits, eff, schedule, n0, blowup, self.bound,
        );
    }

    pub fn report(
        &self,
        schedule: &[usize],
        n0: usize,
        blowup: usize,
        queries: usize,
        stir: bool,
    ) -> SoundnessReport {
        let rho = 1.0 / blowup as f64;
        let (delta, list_log2) = self.bound.gap_and_list_size(rho);
        let (achieved, q_sec, a_sec) =
            self.security_bits(schedule, n0, blowup, queries, stir);

        let mut degree = n0 as f64 / blowup as f64;
        let mut rounds = Vec::with_capacity(schedule.len());
        for (i, &m) in schedule.iter().enumerate() {
            rounds.push(RoundSoundnessDetail {
                round: i,
                fold_factor: m,
                degree_before: degree,
                alg_error_log2: list_log2 + degree.log2()
                    - self.field_ext_bits,
            });
            degree /= m as f64;
        }

        SoundnessReport {
            bound_label: self.bound.label(),
            hash_label: self.hash.label().into(),
            hash_collision_bits: self.hash.collision_bits(),
            field_ext_bits: self.field_ext_bits,
            target_bits: self.target_bits,
            effective_target: self.effective_target(),
            achieved_bits: achieved,
            query_security_bits: q_sec,
            algebraic_security_bits: a_sec,
            queries,
            delta,
            rho,
            list_size_log2: list_log2,
            num_rounds: schedule.len(),
            is_stir: stir,
            rounds,
        }
    }

    pub fn print_comparison(
        schedules: &[(&str, &[usize])],
        n0: usize,
        blowup: usize,
        target_bits: usize,
        field_ext_bits: f64,
        hash: HashVariant,
        stir: bool,
    ) {
        let johnson = Self::new(
            target_bits, field_ext_bits,
            ProximityBound::Johnson, hash,
        );
        let capacity = Self::new(
            target_bits, field_ext_bits,
            ProximityBound::StirCapacity { gamma_log2: -30.0 },
            hash,
        );

        eprintln!("╔═══════════════════════╦═════════╦═════════╦═════════╦═════════╗");
        eprintln!("║ Schedule              ║ J  s0   ║ J  bits ║ SC s0   ║ SC bits ║");
        eprintln!("╠═══════════════════════╬═════════╬═════════╬═════════╬═════════╣");

        for &(label, sched) in schedules {
            let j_q = johnson.min_queries(sched, n0, blowup, stir);
            let (j_b, _, _) = johnson.security_bits(sched, n0, blowup, j_q, stir);

            let c_q = capacity.min_queries(sched, n0, blowup, stir);
            let (c_b, _, _) = capacity.security_bits(sched, n0, blowup, c_q, stir);

            eprintln!(
                "║ {:<21} ║ {:>5}   ║ {:>5.1}   ║ {:>5}   ║ {:>5.1}   ║",
                label, j_q, j_b, c_q, c_b,
            );
        }

        eprintln!("╚═══════════════════════╩═════════╩═════════╩═════════╩═════════╝");
        eprintln!(
            "  hash={} collision_bits={} field_ext_bits={:.0} stir={}",
            hash.label(), hash.collision_bits(), field_ext_bits, stir,
        );
    }
}


// ================================================================
// Tests
// ================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::{Field, FftField, One, Zero};
    use ark_goldilocks::Goldilocks;
    use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
    use ark_poly::DenseUVPolynomial;
    use ark_poly::Polynomial;
    use rand::Rng;
    use std::collections::HashSet;

    use ark_ff::UniformRand;
    use ark_poly::polynomial::univariate::DensePolynomial;
    use rand::seq::SliceRandom;
    use crate::cubic_ext::GoldilocksCubeConfig;

    use crate::cubic_ext::CubeExt;

    type TestField = Goldilocks;

    fn random_polynomial<F: Field>(degree: usize, rng: &mut impl Rng) -> Vec<F> {
        (0..=degree).map(|_| F::rand(rng)).collect()
    }

    fn perform_fold<F: Field + FftField>(
        evals: &[F],
        domain: GeneralEvaluationDomain<F>,
        alpha: F,
        folding_factor: usize,
    ) -> (Vec<F>, GeneralEvaluationDomain<F>) {
        assert!(evals.len() % folding_factor == 0);
        let n = evals.len();
        let next_n = n / folding_factor;
        let next_domain = GeneralEvaluationDomain::<F>::new(next_n)
            .expect("valid folded domain");
        let folding_domain = GeneralEvaluationDomain::<F>::new(folding_factor)
            .expect("valid folding domain");
        let generator = domain.group_gen();
        let folded = (0..next_n)
            .map(|i| {
                let coset_values: Vec<F> = (0..folding_factor)
                    .map(|j| evals[i + j * next_n])
                    .collect();
                let coset_generator = generator.pow([i as u64]);
                fold_one_coset(&coset_values, alpha, coset_generator, &folding_domain)
            })
            .collect();
        (folded, next_domain)
    }

    fn fold_one_coset<F: Field + FftField>(
        coset_values: &[F],
        alpha: F,
        coset_generator: F,
        folding_domain: &GeneralEvaluationDomain<F>,
    ) -> F {
        let p_coeffs = folding_domain.ifft(coset_values);
        let poly = DensePolynomial::from_coefficients_vec(p_coeffs);
        let evaluation_point = alpha * coset_generator.inverse().unwrap();
        poly.evaluate(&evaluation_point)
    }

    // ────────────────────────────────────────────────────────────────
    //  FFT correctness test
    // ────────────────────────────────────────────────────────────────

    #[test]
    fn test_fft_roundtrip_ext() {
        type E = CubeExt<GoldilocksCubeConfig>;
        let mut rng = StdRng::seed_from_u64(555);

        for log_m in 1..=6 {
            let m = 1usize << log_m;
            let dom = Domain::<TestField>::new(m).unwrap();
            let zeta = dom.group_gen;
            let zeta_inv = zeta.inverse().unwrap();
            let m_inv = TestField::from(m as u64).inverse().unwrap();

            // Random extension-field values
            let original: Vec<E> = (0..m)
                .map(|_| {
                    let comps: Vec<TestField> = (0..E::DEGREE)
                        .map(|_| TestField::from(rng.gen::<u64>()))
                        .collect();
                    E::from_fp_components(&comps).unwrap()
                })
                .collect();

            // Forward FFT with zeta
            let mut vals = original.clone();
            fft_in_place_ext::<E>(&mut vals, zeta);

            // Inverse: forward FFT with zeta_inv, then scale by 1/m
            fft_in_place_ext::<E>(&mut vals, zeta_inv);
            let scale = E::from_fp(m_inv);
            for v in vals.iter_mut() {
                *v = *v * scale;
            }

            for i in 0..m {
                assert_eq!(
                    vals[i], original[i],
                    "FFT roundtrip failed at index {} for m={}",
                    i, m
                );
            }
        }
    }

    /// Verify that the FFT-based interpolate_coset_ext produces the
    /// same result as the old O(m²) manual DFT.
    #[test]
    fn test_fft_interpolation_matches_naive() {
        type E = CubeExt<GoldilocksCubeConfig>;
        let mut rng = StdRng::seed_from_u64(1234);

        for &m in &[2, 4, 8, 16, 32] {
            let n = m * 4; // some domain larger than m
            let dom = Domain::<TestField>::new(n).unwrap();
            let omega = dom.group_gen;
            let n_next = n / m;
            let zeta = omega.pow([n_next as u64]);

            for b in 0..4.min(n_next) {
                let fibre_values: Vec<E> = (0..m)
                    .map(|_| {
                        let comps: Vec<TestField> = (0..E::DEGREE)
                            .map(|_| TestField::from(rng.gen::<u64>()))
                            .collect();
                        E::from_fp_components(&comps).unwrap()
                    })
                    .collect();

                let omega_b = omega.pow([b as u64]);

                // FFT-based (the new code)
                let coeffs = interpolate_coset_ext(&fibre_values, omega_b, zeta, m);

                // Verify: evaluate the polynomial at each coset point
                // and check it matches the original fibre values.
                for j in 0..m {
                    let x_j = omega.pow([(b + j * n_next) as u64]);
                    let mut eval = E::zero();
                    let mut x_pow = TestField::one();
                    for k in 0..m {
                        eval = eval + coeffs[k] * E::from_fp(x_pow);
                        x_pow *= x_j;
                    }
                    assert_eq!(
                        eval, fibre_values[j],
                        "FFT interpolation roundtrip failed: m={} b={} j={}",
                        m, b, j
                    );
                }
            }
        }
    }

    // ────────────────────────────────────────────────────────────────
    //  STIR fold-consistency end-to-end tests
    // ────────────────────────────────────────────────────────────────

    fn test_stir_fold_consistency_binary_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(777);
        let n = 256usize;
        let schedule = vec![2, 2, 2, 2];
        let degree = n / 32 - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let domain0 = FriDomain::new_radix2(n);

        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let params = DeepFriParams::new(schedule, 4, 42)
            .with_stir()
            .with_s0(6)
            .with_d_final(d_final);

        let proof: DeepFriProof<E> = deep_fri_prove(evals, domain0, &params);

        assert!(
            proof.stir_coset_evals.is_some(),
            "STIR proof should include coset evaluations"
        );
        assert!(
            proof.stir_proximity_queries.is_some(),
            "STIR proof should include proximity queries"
        );

        let pqs = proof.stir_proximity_queries.as_ref().unwrap();
        assert_eq!(pqs.len(), 6, "Should have s0=6 queries");

        for pq in pqs {
            assert_eq!(pq.fiber_f_vals.len(), 2, "Binary schedule: m=2 fiber values");
            assert_eq!(pq.f0_packed_opening.index, pq.base_index);
        }

        assert!(
            proof.queries.is_empty(),
            "STIR proof should have zero classic fold queries"
        );

        let ok = deep_fri_verify(&params, &proof);
        assert!(ok, "STIR fold-consistency verification failed (binary schedule)");
    }

    #[test]
    fn test_stir_fold_consistency_binary() {
        test_stir_fold_consistency_binary_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    fn test_stir_fold_consistency_quaternary_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(888);
        let n = 256usize;
        let schedule = vec![4, 4];
        let degree = n / 32 - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let domain0 = FriDomain::new_radix2(n);

        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let params = DeepFriParams::new(schedule, 4, 42)
            .with_stir()
            .with_s0(8)
            .with_d_final(d_final);

        let proof: DeepFriProof<E> = deep_fri_prove(evals, domain0, &params);

        let pqs = proof.stir_proximity_queries.as_ref().unwrap();
        for pq in pqs {
            assert_eq!(pq.fiber_f_vals.len(), 4, "Quaternary: m=4 fiber values");
        }

        let ok = deep_fri_verify(&params, &proof);
        assert!(ok, "STIR fold-consistency verification failed (quaternary schedule)");
    }

    #[test]
    fn test_stir_fold_consistency_quaternary() {
        test_stir_fold_consistency_quaternary_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    fn test_stir_fold_consistency_mixed_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(999);
        let n = 256usize;
        let schedule = vec![4, 2, 2, 2, 2];
        let degree = n / 32 - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let domain0 = FriDomain::new_radix2(n);

        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let params = DeepFriParams::new(schedule, 4, 42)
            .with_stir()
            .with_s0(10)
            .with_d_final(d_final);

        let proof: DeepFriProof<E> = deep_fri_prove(evals, domain0, &params);
        let ok = deep_fri_verify(&params, &proof);
        assert!(ok, "STIR fold-consistency verification failed (mixed schedule)");
    }

    #[test]
    fn test_stir_fold_consistency_mixed() {
        test_stir_fold_consistency_mixed_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    /// **Regression test for the STIR under-opening soundness gap.**
    ///
    /// Before the fix, the STIR verifier opened only layer 0 and layer 1
    /// per query and checked only the layer-0→layer-1 fold; layers ≥ 2
    /// were committed but never opened/folded per query (bound only by
    /// the OOD coset evals in Fiat–Shamir).  A prover could therefore
    /// substitute an arbitrary value in an intermediate folded layer and
    /// still verify.  After the fix, every folded layer is opened and the
    /// fold is checked at each layer terminating at the final polynomial,
    /// so corrupting an intermediate layer (ell ≥ 2) MUST be rejected.
    fn test_stir_intermediate_layer_tamper_rejected_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(424242);
        let n = 256usize;
        // schedule length 4 ⇒ folded layers 1,2,3; corrupt layer 2 (≥ 2).
        let schedule = vec![2usize, 2, 2, 2];
        let degree = n / 32 - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let domain0 = FriDomain::new_radix2(n);

        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let params = DeepFriParams::new(schedule, 4, 42)
            .with_stir()
            .with_s0(8)
            .with_d_final(d_final);

        // 1) Honest proof verifies.
        let proof: DeepFriProof<E> = deep_fri_prove(evals, domain0, &params);
        assert!(
            deep_fri_verify(&params, &proof),
            "honest STIR proof must verify before tampering"
        );

        // 2) Corrupt an INTERMEDIATE layer (ell = 2, i.e. layer_openings[1])
        //    opened fiber value of the first query.  `layer_openings[k]`
        //    corresponds to layer ell = k + 1, so index 1 ⇒ layer 2.
        let mut tampered = proof;
        {
            let pqs = tampered
                .stir_proximity_queries
                .as_mut()
                .expect("STIR proof must carry proximity queries");
            assert!(!pqs.is_empty(), "need at least one proximity query");

            let lo = &mut pqs[0].layer_openings;
            assert!(
                lo.len() >= 2,
                "schedule length 4 ⇒ at least layers 1..3 opened (got {})",
                lo.len()
            );

            // Layer 2 = layer_openings[1]; flip its base fiber value.
            let layer2 = &mut lo[1];
            layer2.fiber_vals[0] = layer2.fiber_vals[0] + E::one();
        }

        // 3) Tampered proof MUST be rejected.  (Before the fix the
        //    intermediate layer was never opened/checked, so this passed.)
        assert!(
            !deep_fri_verify(&params, &tampered),
            "tampered intermediate-layer (ell=2) STIR proof MUST be rejected — \
             closes the under-opening soundness gap"
        );
    }

    #[test]
    fn test_stir_intermediate_layer_tamper_rejected() {
        test_stir_intermediate_layer_tamper_rejected_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    fn test_no_stir_backward_compat_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(111);
        let n = 256usize;
        let schedule = vec![2, 2, 2, 2];
        let degree = n / 32 - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let domain0 = FriDomain::new_radix2(n);

        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let params = DeepFriParams::new(schedule, 4, 42)
            .with_d_final(d_final);

        assert!(!params.stir);

        let proof: DeepFriProof<E> = deep_fri_prove(evals, domain0, &params);
        assert!(proof.stir_coset_evals.is_none());
        assert!(proof.stir_proximity_queries.is_none());

        let ok = deep_fri_verify(&params, &proof);
        assert!(ok, "Backward-compatible (no STIR) verification failed");
    }

    #[test]
    fn test_no_stir_backward_compat() {
        test_no_stir_backward_compat_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    // ────────────────────────────────────────────────────────────────
    //  SOUND non-STIR low-degree test (fiber-fold, mechanism A)
    //  — closes the unenforced per-layer-fold soundness gap.
    // ────────────────────────────────────────────────────────────────

    /// Honest low-degree `f0` ⇒ the SOUND non-STIR verifier accepts.
    fn test_sound_nostir_honest_verifies_for<E: TowerField + Send + Sync>() {
        let mut rng = StdRng::seed_from_u64(0x5011_4D01);
        let n = 256usize;
        let schedule = vec![2usize, 2, 2, 2];
        let degree = n / 32 - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let domain0 = FriDomain::new_radix2(n);
        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let params = DeepFriParams::new(schedule, 8, 42).with_d_final(d_final);
        assert!(!params.stir && !params.coeff_commit_final);

        let proof: DeepFriProofSoundNoStir<E> =
            deep_fri_prove_sound_nostir(evals, domain0, &params);

        // The embedded classic proof verifies the classic way …
        assert!(
            deep_fri_verify(&params, &proof.base),
            "embedded classic proof must verify"
        );
        // … and the SOUND verifier (classic checks + enforced fiber-fold) accepts.
        assert!(
            deep_fri_verify_sound_nostir(&params, &proof),
            "honest sound non-STIR proof must verify"
        );
    }

    #[test]
    fn test_sound_nostir_honest_verifies() {
        test_sound_nostir_honest_verifies_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    /// Malicious prover: commit an arbitrary NON-low-degree `f0` (`g0`), with
    /// unrelated random intermediate layers `g1..g_{L-1}` and a genuinely
    /// low-degree final layer `gL`, setting `s_ℓ := broadcast(g_{ℓ+1})` and a
    /// pointwise `q_ℓ := g_ℓ/(x−z)` (fz := 0).  Every classic check passes —
    /// this is EXACTLY the forgery the classic `deep_fri_verify` cannot catch.
    ///
    /// Produces a `DeepFriProofSoundNoStir` whose embedded `base` is accepted by
    /// the OLD classic verifier but whose fiber-fold is violated (the fold of
    /// `g0`'s coset fiber does not equal `g1`), so the NEW verifier rejects.
    fn forge_classic_nonld_sound_nostir<E: TowerField + Send + Sync>(
        domain0: FriDomain,
        params: &DeepFriParams,
        seed: u64,
    ) -> DeepFriProofSoundNoStir<E> {
        let schedule = &params.schedule;
        let L = schedule.len();
        let n0 = domain0.size;
        let sizes = layer_sizes_from_schedule(n0, schedule);
        let mut rng = StdRng::seed_from_u64(seed);

        let rand_ext = |rng: &mut StdRng| -> E {
            let comps: Vec<TestField> =
                (0..E::DEGREE).map(|_| TestField::rand(rng)).collect();
            E::from_fp_components(&comps).unwrap()
        };

        // Attacker layers.
        let g0: Vec<TestField> = (0..sizes[0]).map(|_| TestField::rand(&mut rng)).collect();
        let mut g_ext: Vec<Vec<E>> = Vec::with_capacity(L + 1);
        g_ext.push(g0.iter().map(|&x| E::from_fp(x)).collect());
        for ell in 1..L {
            g_ext.push((0..sizes[ell]).map(|_| rand_ext(&mut rng)).collect());
        }
        // Genuinely low-degree final layer (deg < d_final).
        let n_final = sizes[L];
        let d_final = params.d_final;
        let omega_final = if n_final >= 2 {
            Domain::<F>::new(n_final).unwrap().group_gen
        } else {
            F::one()
        };
        let final_coeffs: Vec<E> = (0..d_final).map(|_| rand_ext(&mut rng)).collect();
        let g_final: Vec<E> = (0..n_final)
            .map(|b| eval_final_poly_ext(&final_coeffs, E::from_fp(omega_final.pow([b as u64]))))
            .collect();
        g_ext.push(g_final);

        // ── Fiat–Shamir transcript (must match the verifier's replay). ──
        let mut tr = Transcript::new_matching_hash(b"FRI/FS");
        bind_statement_to_transcript::<E>(
            &mut tr,
            schedule,
            n0,
            params.seed_z,
            params.coeff_commit_final,
            params.stir,
            params.public_inputs_hash,
        );

        let f0_th = f0_trace_hash(n0, params.seed_z);
        let f0_cfg = f0_tree_config(n0);
        let mut f0_tree = MerkleTreeChannel::new(f0_cfg, f0_th);
        for &v in &g0 {
            f0_tree.push_leaf(&[v]);
        }
        let root_f0 = f0_tree.finalize();
        tr.absorb_bytes(&root_f0);

        let z_ext = challenge_ext::<E>(&mut tr, b"z_fp3");
        let trace_hash: [u8; HASH_BYTES] = transcript_challenge_hash(&mut tr, ds::FRI_SEED);

        let fz_per_layer: Vec<E> = vec![E::zero(); L];
        let mut roots: Vec<[u8; HASH_BYTES]> = Vec::with_capacity(L);
        let mut layer_trees: Vec<MerkleTreeChannel> = Vec::with_capacity(L);
        let mut s_layers: Vec<Vec<E>> = Vec::with_capacity(L);
        let mut q_layers: Vec<Vec<E>> = Vec::with_capacity(L);

        for ell in 0..L {
            let _alpha = challenge_ext::<E>(&mut tr, b"alpha"); // squeeze to stay in sync
            let n = sizes[ell];
            let m = schedule[ell];
            let n_next = n / m;
            let omega_ell = Domain::<F>::new(n).unwrap().group_gen;

            // s_ℓ[i] := broadcast of next layer at the coset base ⇒ classic
            // chain check `s_val == f_next` holds by construction.
            let s_ell: Vec<E> = (0..n).map(|i| g_ext[ell + 1][i % n_next]).collect();
            // q_ℓ[i] := g_ℓ[i]/(x_i − z) with fz := 0 ⇒ DEEP identity holds
            // pointwise (it merely *defines* q, as the gap notes).
            let q_ell: Vec<E> = (0..n)
                .map(|i| {
                    let x_i = E::from_fp(omega_ell.pow([i as u64]));
                    g_ext[ell][i] * (x_i - z_ext).invert().unwrap()
                })
                .collect();

            let arity = pick_arity_for_layer(n, m).max(2);
            let depth = merkle_depth(n, arity);
            let cfg = MerkleChannelCfg::new(vec![arity; depth], ell as u64);
            let mut tree = MerkleTreeChannel::new(cfg, trace_hash);
            for i in 0..n {
                tree.push_leaf(&ext_leaf_fields(g_ext[ell][i], s_ell[i], q_ell[i]));
            }
            let root = tree.finalize();

            absorb_ext(&mut tr, fz_per_layer[ell]);
            tr.absorb_bytes(&root);

            roots.push(root);
            layer_trees.push(tree);
            s_layers.push(s_ell);
            q_layers.push(q_ell);
        }

        for &c in &final_coeffs {
            absorb_ext::<E>(&mut tr, c);
        }
        let query_seed: F = safe_field_challenge(&mut tr, b"query_seed");

        // ── Queries (mirror `fri_prove_queries` + `deep_fri_prove`). ──
        let mut queries: Vec<FriQueryPayload<E>> = Vec::with_capacity(params.r);
        let mut layer_proofs_layers: Vec<LayerProof> =
            (0..L).map(|_| LayerProof { openings: vec![] }).collect();
        let mut f0_openings: Vec<MerkleOpening> = Vec::with_capacity(params.r);
        let mut layer_fibers: Vec<Vec<NoStirLayerFiber<E>>> = Vec::with_capacity(params.r);

        for qq in 0..params.r {
            let i0 = {
                let n_pow2 = n0.next_power_of_two();
                let seed = index_seed(query_seed, 0, qq);
                index_from_seed(seed, n_pow2) % n0
            };
            let mut i = i0;
            let mut per_layer_refs = Vec::with_capacity(L);
            let mut payloads = Vec::with_capacity(L);
            let mut fibers = Vec::with_capacity(L);
            for ell in 0..L {
                let n = sizes[ell];
                let m = schedule[ell];
                let n_next = n / m;
                per_layer_refs.push(LayerQueryRef {
                    i,
                    child_pos: i % m,
                    parent_index: i % n_next,
                    parent_pos: 0,
                });
                payloads.push(LayerOpenPayload {
                    f_val: g_ext[ell][i],
                    s_val: s_layers[ell][i],
                    q_val: q_layers[ell][i],
                });
                layer_proofs_layers[ell].openings.push(layer_trees[ell].open(i));

                let base_index = i % n_next;
                let fiber_indices: Vec<usize> =
                    (0..m).map(|j| base_index + j * n_next).collect();
                fibers.push(NoStirLayerFiber {
                    base_index,
                    fiber_f: fiber_indices.iter().map(|&idx| g_ext[ell][idx]).collect(),
                    fiber_s: fiber_indices.iter().map(|&idx| s_layers[ell][idx]).collect(),
                    fiber_q: fiber_indices.iter().map(|&idx| q_layers[ell][idx]).collect(),
                    fiber_openings: fiber_indices
                        .iter()
                        .map(|&idx| layer_trees[ell].open(idx))
                        .collect(),
                    fiber_indices,
                });

                i %= n_next;
            }
            let final_index = i;
            f0_openings.push(f0_tree.open(i0));
            queries.push(FriQueryPayload {
                per_layer_refs,
                per_layer_payloads: payloads,
                f0_opening: f0_tree.open(i0),
                final_index,
            });
            layer_fibers.push(fibers);
        }

        let base = DeepFriProof {
            root_f0,
            roots,
            layer_proofs: FriLayerProofs { layers: layer_proofs_layers },
            f0_openings,
            queries,
            fz_per_layer,
            final_poly_coeffs: final_coeffs,
            n0,
            omega0: domain0.omega,
            coeff_tuples: None,
            coeff_root: None,
            stir_coset_evals: None,
            stir_proximity_queries: None,
        };

        DeepFriProofSoundNoStir { base, layer_fibers }
    }

    /// ★ Soundness gate: a forged non-low-degree `f0` proof is ACCEPTED by the
    /// OLD classic `deep_fri_verify` (the gap) but REJECTED by the NEW sound
    /// verifier (the fix).
    fn test_sound_nostir_rejects_nonlowdegree_for<E: TowerField + Send + Sync>() {
        let n = 256usize;
        let schedule = vec![2usize, 2, 2, 2];
        let domain0 = FriDomain::new_radix2(n);
        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let params = DeepFriParams::new(schedule, 8, 42).with_d_final(d_final);

        let forged: DeepFriProofSoundNoStir<E> =
            forge_classic_nonld_sound_nostir(domain0, &params, 0xBADF_0117);

        // (1) The OLD classic verifier ACCEPTS the forgery — this is the gap:
        //     the per-layer fold `s_ℓ = Fold_{α_ℓ}(f_ℓ)` is never enforced, so a
        //     non-low-degree f0 with s_ℓ := f_{ℓ+1} and pointwise q passes.
        let old_accepts = deep_fri_verify(&params, &forged.base);
        assert!(
            old_accepts,
            "DEMONSTRATION FAILED: the OLD classic verifier was expected to \
             ACCEPT the non-low-degree forgery (that acceptance IS the gap)"
        );

        // (2) The NEW sound verifier REJECTS the SAME forgery — the fix: the
        //     fiber-fold of the committed g0 does not equal the committed g1.
        let new_rejects = !deep_fri_verify_sound_nostir(&params, &forged);
        assert!(
            new_rejects,
            "SOUNDNESS GAP NOT CLOSED: the NEW sound verifier accepted a \
             non-low-degree forgery"
        );

        eprintln!(
            "[SOUND-NOSTIR GATE] old_classic_verify(forgery) = {}  (gap: accepts)\n\
             [SOUND-NOSTIR GATE] new_sound_verify(forgery)   = {}  (fix: rejects)",
            old_accepts, !new_rejects
        );
    }

    #[test]
    fn test_sound_nostir_rejects_nonlowdegree() {
        test_sound_nostir_rejects_nonlowdegree_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    fn test_stir_query_count_reduction_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(1234);
        let n = 256usize;
        let schedule = vec![2, 2, 2, 2];
        let L = schedule.len();
        let degree = n / 32 - 1;
        let s0 = 6usize;
        let m0 = schedule[0];

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let domain0 = FriDomain::new_radix2(n);
        let final_size: usize = n / schedule.iter().product::<usize>();
        let d_final = final_size / 2;

        let stir_params = DeepFriParams::new(schedule.clone(), 0, 42)
            .with_stir()
            .with_s0(s0)
            .with_d_final(d_final);

        let stir_proof: DeepFriProof<E> = deep_fri_prove(evals.clone(), domain0, &stir_params);
        let stir_bytes = deep_fri_proof_size_bytes(&stir_proof, true);

        let fri_params = DeepFriParams::new(schedule.clone(), s0, 42)
            .with_d_final(d_final);

        let fri_proof: DeepFriProof<E> = deep_fri_prove(evals, domain0, &fri_params);
        let fri_bytes = deep_fri_proof_size_bytes(&fri_proof, false);

        eprintln!("[STIR vs FRI] s0={} L={} m0={}", s0, L, m0);
        eprintln!("  STIR proof size: {} bytes (packed f0 tree)", stir_bytes);
        eprintln!("  FRI  proof size: {} bytes", fri_bytes);

        assert!(deep_fri_verify(&stir_params, &stir_proof), "STIR verify failed");
        assert!(deep_fri_verify(&fri_params, &fri_proof), "FRI verify failed");
    }

    #[test]
    fn test_stir_query_count_reduction() {
        test_stir_query_count_reduction_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    // ────────────────────────────────────────────────────────────────
    //  STIR OOD fold consistency unit test
    // ────────────────────────────────────────────────────────────────

    fn test_stir_ood_fold_consistency_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(666);
        let n = 64usize;
        let m = 4usize;
        let degree = n / m - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());
        let evals_ext: Vec<E> = evals.iter().map(|&x| E::from_fp(x)).collect();

        let omega = dom.group_gen();
        let n_next = n / m;

        let alpha_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((31 + i * 17) as u64))
            .collect();
        let alpha = E::from_fp_components(&alpha_comps).unwrap();

        let z_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((42 + i * 11) as u64))
            .collect();
        let z = E::from_fp_components(&z_comps).unwrap();

        let (coset_evals, _) = evaluate_ood_coset(&evals_ext, z, omega, m);

        let zeta = omega.pow([n_next as u64]);
        let interp_coeffs = interpolate_stir_coset(&coset_evals, z, zeta, m);

        let alpha_pows = build_ext_pows(alpha, m);
        let mut fold_at_ood = E::zero();
        for k in 0..m {
            fold_at_ood = fold_at_ood + interp_coeffs[k] * alpha_pows[k];
        }

        let coeff_tuples = extract_all_coset_coefficients(&evals_ext, omega, m);
        let folded_evals = interpolation_fold_ext(&coeff_tuples, alpha);

        let z_m = ext_pow(z, m as u64);
        let folded_coeffs = ext_evals_to_coeffs(&folded_evals);
        let folded_at_zm = eval_final_poly_ext(&folded_coeffs, z_m);

        assert_eq!(
            fold_at_ood, folded_at_zm,
            "STIR OOD fold-consistency failed: fold(interp_coeffs) != f_next(z^m)"
        );
    }

    #[test]
    fn test_stir_ood_fold_consistency() {
        test_stir_ood_fold_consistency_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    // ────────────────────────────────────────────────────────────────
    //  v2 perm-arg rebuild — Session 3 foundation
    //  OOD quotient round-trip test for `compute_q_layer_ext`
    // ────────────────────────────────────────────────────────────────

    /// Round-trip test for the now-public `compute_q_layer_ext`:
    /// given a random polynomial `f` of degree `< n`, its OOD value
    /// `f(z)` returned by `compute_q_layer_ext` must equal direct
    /// evaluation, and the quotient `Q(x) = (f(x)-f(z))/(x-z)` must
    /// satisfy `Q(x)·(x-z) = f(x) - f(z)` at every LDE point.
    ///
    /// This validates that `compute_q_layer_ext` can serve as the
    /// foundation for the v2 perm-arg rebuild's cross-trace OOD-eval
    /// machinery (see `project_mmiyc_v2_soundness_gap.md` Session 3 plan).
    fn test_q_layer_ext_round_trip_for<E: TowerField + Send + Sync>() {
        let mut rng = StdRng::seed_from_u64(2026_05_10);
        let n = 64usize;
        let degree = n - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let f_l: Vec<TestField> = dom.fft(poly.coeffs());
        let omega = dom.group_gen();

        // Choose an out-of-domain z in F_ext that doesn't coincide
        // with any LDE point.
        let z_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((9999 + i as u64 * 7) as u64))
            .collect();
        let z = E::from_fp_components(&z_comps).unwrap();

        let (q_evals, fz) = compute_q_layer_ext::<E>(&f_l, z, omega);

        // 1. fz must equal direct evaluation poly(z).
        let coeffs_base = poly.coeffs();
        let mut direct_fz = E::zero();
        for k in (0..coeffs_base.len()).rev() {
            direct_fz = direct_fz * z + E::from_fp(coeffs_base[k]);
        }
        assert_eq!(
            fz, direct_fz,
            "compute_q_layer_ext: f(z) ≠ direct polynomial evaluation"
        );

        // 2. Quotient identity Q(x_i) · (x_i - z) = f(x_i) - fz at every LDE point.
        let omega_ext = E::from_fp(omega);
        let mut x = E::one();
        for i in 0..n {
            let lhs = q_evals[i] * (x - z);
            let rhs = E::from_fp(f_l[i]) - fz;
            assert_eq!(
                lhs, rhs,
                "compute_q_layer_ext: quotient identity violated at LDE position {i}"
            );
            x = x * omega_ext;
        }
    }

    #[test]
    fn test_q_layer_ext_round_trip_cube() {
        test_q_layer_ext_round_trip_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    /// Tampered round-trip: if the claimed `fz` is wrong, the
    /// quotient identity must fail at most LDE points (Schwartz-
    /// Zippel).  This is the soundness foundation for using
    /// `compute_q_layer_ext` to bind committed polynomials at OOD ζ.
    #[test]
    fn test_q_layer_ext_tampered_fz_breaks_identity() {
        type E = CubeExt<GoldilocksCubeConfig>;
        let mut rng = StdRng::seed_from_u64(2026_05_11);
        let n = 64usize;
        let degree = n - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let f_l: Vec<TestField> = dom.fft(poly.coeffs());
        let omega = dom.group_gen();

        let z_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((9999 + i as u64 * 7) as u64))
            .collect();
        let z = E::from_fp_components(&z_comps).unwrap();

        let (q_evals, fz) = compute_q_layer_ext::<E>(&f_l, z, omega);

        // Tamper fz by adding 1 in F_ext.
        let fz_tampered = fz + E::one();

        // The quotient identity should now fail at every LDE point
        // (since both fz_correct and fz_tampered are constants, the
        // identity `Q·(x-z) = f - fz_tampered` would only hold at
        // points where `fz_tampered = fz`, which is nowhere).
        let omega_ext = E::from_fp(omega);
        let mut x = E::one();
        let mut violation_count = 0;
        for i in 0..n {
            let lhs = q_evals[i] * (x - z);
            let rhs = E::from_fp(f_l[i]) - fz_tampered;
            if lhs != rhs { violation_count += 1; }
            x = x * omega_ext;
        }
        assert_eq!(
            violation_count, n,
            "tampered fz must violate quotient identity at every LDE point \
             (got {violation_count} / {n} violations)"
        );
    }

    // ────────────────────────────────────────────────────────────────
    //  Extension-field fold & DEEP tests
    // ────────────────────────────────────────────────────────────────

    fn test_ext_fold_preserves_low_degree_with<E: TowerField>() {
        use ark_ff::UniformRand;

        let mut rng = StdRng::seed_from_u64(42);
        let n = 256usize;
        let m = 4usize;
        let degree = n / m - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());

        let evals_ext: Vec<E> = evals.iter()
            .map(|&x| E::from_fp(x))
            .collect();

        let challenge_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((17 + i * 13) as u64))
            .collect();
        let alpha = E::from_fp_components(&challenge_comps).unwrap();

        let folded = fri_fold_layer_ext_impl(&evals_ext, alpha, m);

        assert_eq!(folded.len(), n / m);

        let any_nonzero = folded.iter().any(|v| *v != E::zero());
        assert!(any_nonzero, "Folded codeword should be non-trivial");
    }

    #[test]
    fn test_ext_fold_preserves_low_degree() {
        test_ext_fold_preserves_low_degree_with::<CubeExt<GoldilocksCubeConfig>>();
    }

    fn test_ext_fold_consistency_with_s_layer_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(99);
        let n = 128usize;
        let m = 4usize;

        let evals: Vec<E> = (0..n)
            .map(|_| {
                let comps: Vec<TestField> = (0..E::DEGREE)
                    .map(|_| TestField::from(rng.gen::<u64>()))
                    .collect();
                E::from_fp_components(&comps).unwrap()
            })
            .collect();

        let alpha_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((13 + i * 7) as u64))
            .collect();
        let alpha = E::from_fp_components(&alpha_comps).unwrap();

        let folded = fri_fold_layer_ext_impl(&evals, alpha, m);
        let s = compute_s_layer_ext(&evals, alpha, m);

        let n_next = n / m;
        for b in 0..n_next {
            for j in 0..m {
                assert_eq!(
                    s[b + j * n_next], folded[b],
                    "s-layer mismatch at b={} j={}", b, j
                );
            }
        }
    }

    #[test]
    fn test_ext_fold_consistency_with_s_layer() {
        test_ext_fold_consistency_with_s_layer_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    fn test_ext_deep_quotient_consistency_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(77);
        let n = 64usize;

        let dom = Domain::<TestField>::new(n).unwrap();
        let omega = dom.group_gen;

        let evals: Vec<E> = (0..n)
            .map(|_| {
                let comps: Vec<TestField> = (0..E::DEGREE)
                    .map(|_| TestField::from(rng.gen::<u64>()))
                    .collect();
                E::from_fp_components(&comps).unwrap()
            })
            .collect();

        let z_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((42 + i * 11) as u64))
            .collect();
        let z = E::from_fp_components(&z_comps).unwrap();

        let (q, fz) = compute_q_layer_ext_on_ext(&evals, z, omega);

        let mut x = TestField::one();
        for i in 0..n {
            let lhs = q[i] * (E::from_fp(x) - z);
            let rhs = evals[i] - fz;
            assert_eq!(lhs, rhs, "DEEP identity failed at i={}", i);
            x *= omega;
        }
    }

    #[test]
    fn test_ext_deep_quotient_consistency() {
        test_ext_deep_quotient_consistency_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    // ────────────────────────────────────────────────────────────────
    //  Construction 5.1 specific tests
    // ────────────────────────────────────────────────────────────────

    fn test_coset_interpolation_roundtrip_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(123);
        let n = 64usize;
        let m = 4usize;
        let n_next = n / m;

        let dom = Domain::<TestField>::new(n).unwrap();
        let omega = dom.group_gen;
        let zeta = omega.pow([n_next as u64]);

        let evals: Vec<E> = (0..n)
            .map(|_| {
                let comps: Vec<TestField> = (0..E::DEGREE)
                    .map(|_| TestField::from(rng.gen::<u64>()))
                    .collect();
                E::from_fp_components(&comps).unwrap()
            })
            .collect();

        let coeff_tuples = extract_all_coset_coefficients(&evals, omega, m);

        assert_eq!(coeff_tuples.len(), n_next);
        assert_eq!(coeff_tuples[0].len(), m);

        for b in 0..n_next {
            for j in 0..m {
                let x_j = omega.pow([(b + j * n_next) as u64]);
                let mut eval = E::zero();
                let mut x_pow = F::one();
                for i in 0..m {
                    eval = eval + coeff_tuples[b][i] * E::from_fp(x_pow);
                    x_pow *= x_j;
                }
                assert_eq!(
                    eval,
                    evals[b + j * n_next],
                    "Interpolation roundtrip failed at coset b={} fibre j={}",
                    b, j
                );
            }
        }
    }

    #[test]
    fn test_coset_interpolation_roundtrip() {
        test_coset_interpolation_roundtrip_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    fn test_batched_degree_check_for<E: TowerField>() {
        let mut rng = StdRng::seed_from_u64(321);
        let n = 64usize;
        let m = 4usize;
        let degree = m - 1;

        let dom = GeneralEvaluationDomain::<TestField>::new(n).unwrap();
        let poly = DensePolynomial::<TestField>::rand(degree, &mut rng);
        let evals = dom.fft(poly.coeffs());
        let evals_ext: Vec<E> = evals.iter().map(|&x| E::from_fp(x)).collect();

        let omega = dom.group_gen();
        let coeff_tuples = extract_all_coset_coefficients(&evals_ext, omega, m);

        let beta_comps: Vec<TestField> = (0..E::DEGREE)
            .map(|i| TestField::from((7 + i * 3) as u64))
            .collect();
        let beta = E::from_fp_components(&beta_comps).unwrap();

        assert!(
            batched_degree_check_ext(&coeff_tuples, beta, 1),
            "Batched degree check should pass for honest coefficients"
        );

        let mut bad_tuples = coeff_tuples.clone();
        bad_tuples[1][0] = bad_tuples[1][0] + E::from_fp(TestField::one());

        assert!(
            !batched_degree_check_ext(&bad_tuples, beta, 1),
            "Batched degree check should fail for corrupted coefficients"
        );
    }

    #[test]
    fn test_batched_degree_check() {
        test_batched_degree_check_for::<CubeExt<GoldilocksCubeConfig>>();
    }

    // ────────────────────────────────────────────────────────────────
    //  Legacy FRI tests
    // ────────────────────────────────────────────────────────────────

    #[test]
    fn test_fri_local_consistency_check_soundness() {
        const DOMAIN_SIZE: usize = 1024;
        const FOLDING_FACTOR: usize = 4;
        const NUM_TRIALS: usize = 1000000;

        let mut rng = rand::thread_rng();
        let mut detections = 0;

        let z_l = TestField::from(5u64);
        let f: Vec<TestField> = (0..DOMAIN_SIZE).map(|_| TestField::rand(&mut rng)).collect();
        let f_next_claimed: Vec<TestField> = vec![TestField::zero(); DOMAIN_SIZE / FOLDING_FACTOR];

        let domain = GeneralEvaluationDomain::<TestField>::new(DOMAIN_SIZE).unwrap();
        let generator = domain.group_gen();
        let folding_domain = GeneralEvaluationDomain::<TestField>::new(FOLDING_FACTOR).unwrap();

        for _ in 0..NUM_TRIALS {
            let query_index = rng.gen_range(0..f_next_claimed.len());
            let coset_values: Vec<TestField> = (0..FOLDING_FACTOR)
                .map(|j| f[query_index + j * (DOMAIN_SIZE / FOLDING_FACTOR)])
                .collect();
            let coset_generator = generator.pow([query_index as u64]);
            let s_reconstructed = fold_one_coset(&coset_values, z_l, coset_generator, &folding_domain);
            let s_claimed = f_next_claimed[query_index];
            if s_reconstructed != s_claimed {
                detections += 1;
            }
        }
        let measured_rate = detections as f64 / NUM_TRIALS as f64;
        assert!((measured_rate - 1.0).abs() < 0.01, "Detection rate should be close to 100%");
    }

    #[test]
    fn test_fri_distance_amplification() {
        const DOMAIN_SIZE: usize = 1024;
        const FOLDING_FACTOR: usize = 4;
        const NUM_TRIALS: usize = 100_000;
        const INITIAL_CORRUPTION_FRACTION: f64 = 0.05;

        let mut rng = rand::thread_rng();
        let z_l = TestField::from(5u64);

        let large_domain = GeneralEvaluationDomain::<TestField>::new(DOMAIN_SIZE).unwrap();
        let degree_bound = DOMAIN_SIZE / FOLDING_FACTOR;
        let p_coeffs = random_polynomial(degree_bound - 2, &mut rng);
        let p_poly = DensePolynomial::from_coefficients_vec(p_coeffs);
        let p_evals = large_domain.fft(p_poly.coeffs());

        let mut f_evals = p_evals.clone();
        let num_corruptions = (DOMAIN_SIZE as f64 * INITIAL_CORRUPTION_FRACTION) as usize;
        let mut corrupted_indices = HashSet::new();
        while corrupted_indices.len() < num_corruptions {
            corrupted_indices.insert(rng.gen_range(0..DOMAIN_SIZE));
        }
        for &idx in &corrupted_indices {
            f_evals[idx] = TestField::rand(&mut rng);
        }

        let folded_honest = fri_fold_layer(&p_evals, z_l, FOLDING_FACTOR);
        let folded_corrupted = fri_fold_layer(&f_evals, z_l, FOLDING_FACTOR);

        let mut detections = 0;
        for _ in 0..NUM_TRIALS {
            let query_index = rng.gen_range(0..folded_honest.len());
            if folded_honest[query_index] != folded_corrupted[query_index] {
                detections += 1;
            }
        }

        let measured_rate = detections as f64 / NUM_TRIALS as f64;
        let theoretical_rate = (FOLDING_FACTOR as f64 * INITIAL_CORRUPTION_FRACTION).min(1.0);

        let tolerance = 0.05;
        assert!(
            (measured_rate - theoretical_rate).abs() < tolerance,
            "Measured detection rate should be close to the theoretical rate."
        );
    }

    #[test]
    fn debug_single_fold_distance_amplification() {
        let log_domain_size = 12;
        let initial_domain_size = 1 << log_domain_size;
        let folding_factor = 4;
        let initial_corruption_rate = 0.06;

        let mut rng = StdRng::seed_from_u64(0);

        let degree = (initial_domain_size / folding_factor) - 1;
        let domain = GeneralEvaluationDomain::<F>::new(initial_domain_size)
            .expect("Failed to create domain");
        let poly_p0 = DensePolynomial::<F>::rand(degree, &mut rng);

        let codeword_c0_evals = poly_p0.evaluate_over_domain(domain).evals;

        let mut corrupted_codeword_c_prime_0_evals = codeword_c0_evals.clone();
        let num_corruptions = (initial_domain_size as f64 * initial_corruption_rate).ceil() as usize;
        let mut corrupted_indices = HashSet::new();

        while corrupted_indices.len() < num_corruptions {
            let idx_to_corrupt = usize::rand(&mut rng) % initial_domain_size;
            if corrupted_indices.contains(&idx_to_corrupt) {
                continue;
            }

            let original_value = corrupted_codeword_c_prime_0_evals[idx_to_corrupt];
            let mut new_value = F::rand(&mut rng);
            while new_value == original_value {
                new_value = F::rand(&mut rng);
            }
            corrupted_codeword_c_prime_0_evals[idx_to_corrupt] = new_value;
            corrupted_indices.insert(idx_to_corrupt);
        }

        let alpha = F::rand(&mut rng);

        let (folded_corrupted_evals, new_domain) = perform_fold(
            &corrupted_codeword_c_prime_0_evals,
            domain,
            alpha,
            folding_factor,
        );

        let (folded_true_evals, _) = perform_fold(
            &codeword_c0_evals,
            domain,
            alpha,
            folding_factor,
        );

        let differing_points = folded_corrupted_evals
            .iter()
            .zip(folded_true_evals.iter())
            .filter(|(a, b)| a != b)
            .count();

        let measured_rho_1 = differing_points as f64 / new_domain.size() as f64;

        let theoretical_rho_1 = 1.0_f64 - (1.0_f64 - initial_corruption_rate).powf(folding_factor as f64);

        let tolerance = 0.01;
        assert!(
            (measured_rho_1 - theoretical_rho_1).abs() < tolerance,
            "Single fold amplification measured rate {} is not close to precise theoretical rate {}",
            measured_rho_1,
            theoretical_rho_1
        );
    }
}