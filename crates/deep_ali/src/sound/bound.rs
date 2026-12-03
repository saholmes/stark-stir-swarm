//! Trace-bound, masked DEEP-ALI prover/verifier (drone-iff fork addition).
//!
//! The older `prove_one_sub_air_with_trace_zk_coset*` paths run the low-degree test on the quotient
//! only: nothing forces the committed trace columns to be low-degree. This module implements the
//! protocol analysed in the paper (Section "The mint argument"); the step numbers match it.
//!
//!   1. P commits the masked trace columns T_c on the coset D (one tree, a row per leaf).
//!   2. V sends constraint coefficients alpha_j in the EXTENSION field K.
//!   3. P commits, in one tree, the quotient Q : D -> K and a uniformly random blinder g : D -> K
//!      of degree < deg_bound (leaf = 12 base-field cells).
//!   4. V sends the out-of-domain point z in K \ F.
//!   5. P sends a_c = P_c(z) for every secret column and b_c = P_c(w z) for the columns that
//!      constraints read from the next row (w = generator of the trace domain). Q(z) is NOT sent:
//!      the verifier computes q_hat from the claims through the constraint identity.
//!   6. V sends gamma in K. The batched function is
//!        f0 = sum_t (gamma^{2t} + gamma^{2t+1} X^{s_t}) u_t(X)
//!             + gamma^{2U} (Q(X) - q_hat)/(X - z) + gamma^{2U+1} g(X),
//!      with units u_t = (T_c - a_c)/(X - z) for columns not read at the next row and
//!      u_t = (T_c - I_c)/((X - z)(X - w z)) for those that are (I_c interpolates a_c, b_c), and
//!      shifts s_t that raise each unit to degree deg_bound - 1 (degree adjustment).
//!   7. Low-degree test on f0 with degree bound deg_bound: the fold arities multiply to deg_bound,
//!      so the final layer must be constant.
//!   8. At each query x the verifier opens the trace row, Q(x) and g(x), recomputes f0(x) and
//!      compares it with the low-degree test's opening.
//!
//! Every verifier challenge except the query positions lies in K. All batched functions lie on one
//! curve in gamma. Hiding: column masks have `mask_deg` random coefficients and must cover two base
//! points per query (the opened row, and the next row through Q) plus two points of K; the blinder
//! makes f0 a uniformly random polynomial; unopened (Q, g) leaves are hidden by g.

use super::*;
use crate::fri_sound::{
    deep_fri_prove_stir_ext, deep_fri_verify_stir_ext, extract_query_f0_stir_ext,
    extract_query_positions_stir_ext, DeepFriParams, DeepFriProofStirExt,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

const DEG: usize = <Ext as TowerField>::DEGREE;

/// Field elements of fresh randomness appended to every Merkle leaf (about 256 bits), so that the
/// hash of an unopened leaf hides its contents whatever the masks leave undetermined.
pub const LEAF_SALT: usize = 4;

/// Test hook: make `prove_bound` behave as a cheating prover that sets the quotient pointwise.
/// It exists only in this crate's tests and under the non-default feature `cheat-hooks`, which
/// dependants enable for their own tests; an ordinary build has no such switch.
#[cfg(any(test, feature = "cheat-hooks"))]
pub static CHEAT_POINTWISE_QUOTIENT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Shape of a bound AIR instance. Columns `0..secret_cols` are prover-secret (masked and bound);
/// columns `secret_cols..width` are public (the verifier recomputes them).
pub struct BoundAir<'a> {
    pub n_trace: usize,
    pub blowup: usize,
    pub width: usize,
    pub secret_cols: usize,
    /// Secret columns that constraints read from the NEXT row. No public column may be read there.
    pub nxt_cols: &'a [usize],
    /// Constraint groups in evaluation order: (count, rows on which the group must hold).
    pub groups: &'a [(usize, Vec<usize>)],
    /// Power-of-two degree bound enforced by the low-degree test.
    pub deg_bound: usize,
    pub queries: usize,
    pub mask_deg: usize,
    pub coset: F,
}

#[derive(Clone, CanonicalSerialize, CanonicalDeserialize)]
pub struct BoundProof {
    pub fri_proof_bytes: Vec<u8>,
    pub trace_root: [u8; HASH_BYTES],
    /// Root of the (Q, g) tree.
    pub qg_root: [u8; HASH_BYTES],
    /// `P_c(z)` for every secret column.
    pub claims_cur: Vec<Ext>,
    /// `P_c(w z)` for every column in `nxt_cols` (same order).
    pub claims_nxt: Vec<Ext>,
    pub openings_row: Vec<TraceOpening>,
    /// (Q(x), g(x)) as 2*DEG base-field cells.
    pub openings_qg: Vec<TraceOpening>,
}

pub fn serialize_bound(p: &BoundProof) -> Vec<u8> {
    let mut buf = Vec::new();
    p.serialize_with_mode(&mut buf, Compress::Yes).expect("serialize");
    buf
}
pub fn deserialize_bound(b: &[u8]) -> Result<BoundProof, String> {
    frame_bound(b)?;
    BoundProof::deserialize_with_mode(b, Compress::Yes, Validate::Yes).map_err(|e| format!("{e:?}"))
}

// ───────────────────────── framing of untrusted proof bytes ─────────────────────────
// The serialisation library panics, instead of returning an error, when the input ends inside a
// fixed-size array (every hash in a proof is one), and it ignores bytes after the last field. The
// functions below walk the exact layout of a serialised proof first: every length field must fit
// in the bytes that remain and the walk must end at the last byte. Only then is the library asked
// to decode, so a truncated or padded proof is an error and never a panic.

struct Cur<'a> { b: &'a [u8], pos: usize }
impl<'a> Cur<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.pos.checked_add(n).filter(|e| *e <= self.b.len()).ok_or("proof truncated")?;
        let s = &self.b[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    /// A length prefix. No element is shorter than one byte, so a count above the bytes left is
    /// refused here, which also bounds every loop below by the input size.
    fn len(&mut self) -> Result<usize, String> {
        let v = u64::from_le_bytes(self.take(8)?.try_into().unwrap());
        usize::try_from(v).ok().filter(|n| *n <= self.b.len() - self.pos).ok_or_else(|| "length field exceeds the proof".to_string())
    }
    /// A vector of fixed-size items.
    fn items(&mut self, size: usize) -> Result<(), String> {
        let n = self.len()?;
        self.take(n.checked_mul(size).ok_or("length overflow")?).map(|_| ())
    }
    fn many(&mut self, mut each: impl FnMut(&mut Self) -> Result<(), String>) -> Result<(), String> {
        for _ in 0..self.len()? { each(self)?; }
        Ok(())
    }
    fn opt(&mut self) -> Result<bool, String> {
        match self.take(1)?[0] { 0 => Ok(false), 1 => Ok(true), _ => Err("invalid option tag".into()) }
    }
    fn end(&self) -> Result<(), String> { if self.pos == self.b.len() { Ok(()) } else { Err("bytes after the end of the proof".into()) } }
}

const F_BYTES: usize = 8;
const USIZE_BYTES: usize = 8;
fn ext_bytes() -> usize { ez().serialized_size(Compress::Yes) }

fn frame_merkle(c: &mut Cur) -> Result<(), String> {
    c.take(HASH_BYTES)?;
    c.many(|c| c.items(HASH_BYTES))?;
    c.take(USIZE_BYTES).map(|_| ())
}
fn frame_trace_opening(c: &mut Cur) -> Result<(), String> { c.items(F_BYTES)?; frame_merkle(c) }

/// Layout of a serialised [`BoundProof`].
fn frame_bound(b: &[u8]) -> Result<(), String> {
    let (mut c, e) = (Cur { b, pos: 0 }, ext_bytes());
    c.items(1)?;
    c.take(2 * HASH_BYTES)?;
    c.items(e)?;
    c.items(e)?;
    c.many(frame_trace_opening)?;
    c.many(frame_trace_opening)?;
    c.end()
}

/// Layout of a serialised [`DeepFriProofStirExt`] over `Ext`.
fn frame_fri(b: &[u8]) -> Result<(), String> {
    let (mut c, e) = (Cur { b, pos: 0 }, ext_bytes());
    c.take(HASH_BYTES)?;
    c.items(HASH_BYTES)?;
    c.items(e)?;
    c.take(USIZE_BYTES + F_BYTES)?;
    if c.opt()? { c.many(|c| c.items(e))?; }
    if c.opt()? { c.take(HASH_BYTES)?; }
    if c.opt()? { c.many(|c| c.items(e))?; }
    c.many(|c| {
        c.take(2 * USIZE_BYTES)?;
        c.items(USIZE_BYTES)?;
        c.items(e)?;
        frame_merkle(c)?;
        c.take(e)?;
        if c.opt()? { frame_merkle(c)?; }
        c.many(|c| {
            c.take(USIZE_BYTES)?;
            c.items(USIZE_BYTES)?;
            c.items(e)?;
            c.many(frame_merkle)
        })
    })?;
    c.end()
}

fn ez() -> Ext { <Ext as ark_ff::Zero>::zero() }
fn eo() -> Ext { <Ext as ark_ff::One>::one() }

/// Uniform field elements from SHAKE-256 (rejection sampling, no modular bias).
struct Xof(Box<dyn sha3::digest::XofReader>);
impl Xof {
    fn new(label: &[u8], parts: &[&[u8]], idx: u64) -> Self {
        use sha3::digest::{ExtendableOutput, Update};
        let mut s = sha3::Shake256::default();
        s.update(b"drone-iff/bound/xof/v2");
        s.update(&(label.len() as u64).to_le_bytes());
        s.update(label);
        for p in parts { s.update(&(p.len() as u64).to_le_bytes()); s.update(p); }
        s.update(&idx.to_le_bytes());
        Xof(Box::new(s.finalize_xof()))
    }
    fn fe(&mut self) -> F {
        const P: u64 = 0xFFFF_FFFF_0000_0001;
        loop {
            let mut b = [0u8; 8];
            self.0.read(&mut b);
            let v = u64::from_le_bytes(b);
            if v < P { return F::from(v); }
        }
    }
    fn ext(&mut self) -> Ext {
        let c: Vec<F> = (0..DEG).map(|_| self.fe()).collect();
        Ext::from_fp_components(&c).expect("ext from components")
    }
}

fn comps(e: Ext) -> [F; DEG] {
    let v = e.to_fp_components();
    let mut out = [F::zero(); DEG];
    out.copy_from_slice(&v);
    out
}
fn in_base_field(e: Ext) -> bool { comps(e)[1..].iter().all(|c| c.is_zero()) }

fn horner_ext(coeffs: &[F], z: Ext) -> Ext {
    let mut acc = ez();
    for c in coeffs.iter().rev() { acc = acc * z + Ext::from_fp(*c); }
    acc
}
fn horner_base(coeffs: &[F], x: F) -> F {
    let mut acc = F::zero();
    for c in coeffs.iter().rev() { acc = acc * x + *c; }
    acc
}

// ───────────────────────── Fiat-Shamir schedule ─────────────────────────
// h1 = H(statement, trace root)            -> alpha
// h2 = H(h1, (Q,g) root)                   -> z
// h3 = H(h2, claims)                       -> gamma; also seeds the low-degree test

fn h_trace(pi_hash: &[u8; 32], trace_root: &[u8; HASH_BYTES], ds: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"drone-iff/bound/h1/v2");
    h.update(&(ds.len() as u64).to_le_bytes());
    h.update(ds);
    h.update(pi_hash);
    h.update(trace_root);
    h.finalize().into()
}
fn h_qg(h1: &[u8; 32], qg_root: &[u8; HASH_BYTES]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"drone-iff/bound/h2/v2");
    h.update(h1);
    h.update(qg_root);
    h.finalize().into()
}
fn h_claims(h2: &[u8; 32], a: &[Ext], b: &[Ext]) -> [u8; 32] {
    use ark_ff::PrimeField;
    let mut h = Sha3_256::new();
    h.update(b"drone-iff/bound/h3/v2");
    h.update(h2);
    h.update(&(a.len() as u64).to_le_bytes());
    h.update(&(b.len() as u64).to_le_bytes());
    for e in a.iter().chain(b.iter()) {
        for c in e.to_fp_components() { h.update(&c.into_bigint().0[0].to_le_bytes()); }
    }
    h.finalize().into()
}

fn alphas(h1: &[u8; 32], n: usize) -> Vec<Ext> {
    let mut x = Xof::new(b"alpha", &[h1], 0);
    (0..n).map(|_| x.ext()).collect()
}
/// z uniform in K \ F (redrawn if it falls in the base field), and w z.
fn z_challenge(h2: &[u8; 32], n_trace: usize) -> (Ext, Ext) {
    let mut x = Xof::new(b"z", &[h2], 0);
    let z = loop { let c = x.ext(); if !in_base_field(c) { break c; } };
    (z, z * Ext::from_fp(lde_omega_pow(1, n_trace)))
}
fn gamma_challenge(h3: &[u8; 32]) -> Ext {
    let mut x = Xof::new(b"gamma", &[h3], 0);
    loop { let c = x.ext(); if c != ez() { break c; } }
}

/// Fold arity 2^FOLD_LOG per layer (FOLD_LOG = 2 -> arity k = 4, the deployed
/// higher-arity port of Chapter 5). Part of the protocol: prover and verifier use
/// this constant, and nothing outside the code (no environment variable, no proof
/// field) can change it; it is fixed in the public parameters and bound via pi_hash.
const FOLD_LOG: usize = 2;

/// Fold arities whose product is exactly `deg_bound`, so the final layer must be constant and the test
/// enforces degree < deg_bound. Arity 2^FOLD_LOG per layer; the last layer takes the remainder.
fn fold_schedule(deg_bound: usize) -> Vec<usize> {
    let mut left = deg_bound.trailing_zeros() as usize;
    let mut out = Vec::new();
    while left > 0 { let s = FOLD_LOG.min(left); out.push(1usize << s); left -= s; }
    out
}

fn fri_params(air: &BoundAir, ph: [u8; 32]) -> DeepFriParams {
    DeepFriParams {
        schedule: fold_schedule(air.deg_bound),
        r: air.queries,
        seed_z: 0xDEEF,
        coeff_commit_final: true,
        d_final: 1,
        stir: true,
        s0: air.queries,
        public_inputs_hash: Some(ph),
    }
}

// ───────────────────────── batching ─────────────────────────

struct Units {
    s1: Vec<usize>,          // secret columns not read at the next row
    s2: Vec<usize>,          // columns read at the next row
    pw: Vec<[F; DEG]>,       // components of gamma^k
    shift1: u64,             // deg_bound - 1 - (dP - 1)
    shift2: u64,             // deg_bound - 1 - (dP - 2)
    k1: (Ext, Ext),          // sum p_{2t} a_c, sum p_{2t+1} a_c over s1
    k2a: (Ext, Ext),         // over s2 with a_c
    k2b: (Ext, Ext),         // over s2 with b_c
    p_q: Ext,                // gamma^{2U}
    p_g: Ext,                // gamma^{2U+1}
    z: Ext,
    gz: Ext,
}

fn build_units(air: &BoundAir, gamma: Ext, z: Ext, gz: Ext, a: &[Ext], b: &[Ext]) -> Units {
    let is_nxt: Vec<bool> = { let mut m = vec![false; air.secret_cols]; for &c in air.nxt_cols { m[c] = true; } m };
    let s1: Vec<usize> = (0..air.secret_cols).filter(|c| !is_nxt[*c]).collect();
    let s2: Vec<usize> = air.nxt_cols.to_vec();
    let n_units = s1.len() + s2.len();
    let mut pw_e = Vec::with_capacity(2 * n_units + 2);
    let mut cur = eo();
    for _ in 0..(2 * n_units + 2) { pw_e.push(cur); cur = cur * gamma; }
    let pw: Vec<[F; DEG]> = pw_e.iter().map(|e| comps(*e)).collect();
    let d_p = air.n_trace + air.mask_deg - 1;
    let d0 = air.deg_bound - 1;
    let dot = |base: usize, n: usize, vals: &dyn Fn(usize) -> Ext| -> (Ext, Ext) {
        let (mut x, mut y) = (ez(), ez());
        for t in 0..n {
            let v = vals(t);
            x = x + pw_e[2 * (base + t)] * v;
            y = y + pw_e[2 * (base + t) + 1] * v;
        }
        (x, y)
    };
    let n1 = s1.len();
    let k1 = dot(0, n1, &|t| a[s1[t]]);
    let k2a = dot(n1, s2.len(), &|t| a[s2[t]]);
    let k2b = dot(n1, s2.len(), &|t| b[t]);
    Units {
        s1, s2, pw, p_q: pw_e[2 * n_units], p_g: pw_e[2 * n_units + 1],
        shift1: (d0 - (d_p - 1)) as u64, shift2: (d0 - (d_p - 2)) as u64,
        k1, k2a, k2b, z, gz,
    }
}

/// (sum_t p_{2(base+t)} w_t, sum_t p_{2(base+t)+1} w_t) for base-field cells.
fn dots(u: &Units, base: usize, cols: &[usize], cells: &[F]) -> (Ext, Ext) {
    let (mut x, mut y) = ([F::zero(); DEG], [F::zero(); DEG]);
    for (t, &c) in cols.iter().enumerate() {
        let w = cells[c];
        let (p0, p1) = (&u.pw[2 * (base + t)], &u.pw[2 * (base + t) + 1]);
        for k in 0..DEG { x[k] += p0[k] * w; y[k] += p1[k] * w; }
    }
    (Ext::from_fp_components(&x).unwrap(), Ext::from_fp_components(&y).unwrap())
}

/// f0 at the base point `x`, from the opened row, Q(x), q_hat and g(x).
fn f0_at(u: &Units, x: F, row: &[F], q_x: Ext, q_hat: Ext, g_x: Ext) -> Ext {
    let xe = Ext::from_fp(x);
    let inv_z = (xe - u.z).invert().expect("x != z");
    let inv_gz = (xe - u.gz).invert().expect("x != w z");
    let x1 = Ext::from_fp(x.pow([u.shift1]));
    let x2 = Ext::from_fp(x.pow([u.shift2]));
    let (l1a, l1b) = dots(u, 0, &u.s1, row);
    let (l2a, l2b) = dots(u, u.s1.len(), &u.s2, row);
    let lam = (xe - u.z) * (u.gz - u.z).invert().expect("w z != z");
    let i2a = u.k2a.0 + (u.k2b.0 - u.k2a.0) * lam;
    let i2b = u.k2a.1 + (u.k2b.1 - u.k2a.1) * lam;
    let t1 = ((l1a - u.k1.0) + x1 * (l1b - u.k1.1)) * inv_z;
    let t2 = ((l2a - i2a) + x2 * (l2b - i2b)) * inv_z * inv_gz;
    t1 + t2 + u.p_q * (q_x - q_hat) * inv_z + u.p_g * g_x
}

/// Quotient value at `z` implied by the claims: Phi_alpha(claims; z) / Z_H(z).
fn q_hat_from_claims(
    air: &BoundAir, alpha: &[Ext], z: Ext, a: &[Ext], b: &[Ext], pub_at_z: &[Ext],
    eval_e: &dyn Fn(&[Ext], &[Ext]) -> Vec<Ext>,
) -> Result<Ext, String> {
    let mut cur = vec![ez(); air.width];
    cur[..air.secret_cols].copy_from_slice(a);
    cur[air.secret_cols..].copy_from_slice(pub_at_z);
    let mut nxt = vec![ez(); air.width];
    for (t, &c) in air.nxt_cols.iter().enumerate() { nxt[c] = b[t]; }
    let cv = eval_e(&cur, &nxt);
    if cv.len() != alpha.len() { return Err("constraint count mismatch at z".into()); }
    let rows: Vec<F> = (0..air.n_trace).map(|r| lde_omega_pow(r, air.n_trace)).collect();
    let (mut phi, mut j) = (ez(), 0usize);
    for (cnt, v) in air.groups {
        let mut in_v = vec![false; air.n_trace];
        for &r in v { in_v[r] = true; }
        let mut m = eo();
        for r in 0..air.n_trace { if !in_v[r] { m = m * (z - Ext::from_fp(rows[r])); } }
        let mut g = ez();
        for _ in 0..*cnt { g = g + alpha[j] * cv[j]; j += 1; }
        phi = phi + g * m;
    }
    let zh = z.pow_u64(air.n_trace as u64) - eo();
    Ok(phi * zh.invert().ok_or("Z_H(z) = 0")?)
}

fn check_shape(air: &BoundAir) {
    assert!(air.deg_bound.is_power_of_two() && 4 * air.deg_bound <= air.n_trace * air.blowup, "rate must be at most 1/4");
    assert!(air.mask_deg > 2 * air.queries + 2 * DEG, "mask_deg too small to hide the revealed evaluations and keep unopened leaves random");
    let d_p = air.n_trace + air.mask_deg - 1;
    for (_, v) in air.groups {
        assert!(2 * d_p + (air.n_trace - v.len()) - air.n_trace < air.deg_bound, "quotient degree exceeds deg_bound");
    }
    assert!(air.nxt_cols.iter().all(|c| *c < air.secret_cols));
}

fn qg_tag(n0: usize, ds: &[u8]) -> [u8; HASH_BYTES] { trace_tree_tag(n0, 2 * DEG, &[ds, b"/bound/qg"].concat()) }

pub fn prove_bound(
    air: &BoundAir,
    trace: &[Vec<F>],
    pi_hash: [u8; 32],
    ds: &[u8],
    seed: &[u8; 32],
    eval_f: impl Fn(&[F], &[F]) -> Vec<F> + Sync,
    eval_e: impl Fn(&[Ext], &[Ext]) -> Vec<Ext>,
) -> BoundProof {
    check_shape(air);
    let (n, n0, w) = (air.n_trace, air.n_trace * air.blowup, air.width);
    assert_eq!(trace.len(), w);
    // Masks and blinder are derived from the caller's seed AND the statement, so one seed used for
    // two statements never yields the same masked polynomials under two sets of openings.
    let seed: [u8; 32] = {
        let mut x = Xof::new(b"statement-bound seed", &[&seed[..], ds, &pi_hash[..]], 0);
        let mut out = [0u8; 32];
        x.0.read(&mut out);
        out
    };
    let seed = &seed;
    let h_dom = GeneralEvaluationDomain::<F>::new(n).unwrap();
    let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n0).unwrap().get_coset(air.coset).unwrap();

    // (1) masked column polynomials (coefficient form) and their coset LDE; commit
    let col_job = |c: usize| -> (Vec<F>, Vec<F>) {
        let mut co = h_dom.ifft(&trace[c]);
        co.resize(n + air.mask_deg, F::zero());
        if c < air.secret_cols {
            let mut x = Xof::new(b"mask", &[seed], c as u64);
            for i in 0..air.mask_deg { let r = x.fe(); co[i] -= r; co[n + i] += r; }
        }
        let mut padded = co.clone();
        padded.resize(n0, F::zero());
        (co, coset.fft(&padded))
    };
    #[cfg(feature = "parallel")]
    let cols: Vec<(Vec<F>, Vec<F>)> = (0..w).into_par_iter().map(col_job).collect();
    #[cfg(not(feature = "parallel"))]
    let cols: Vec<(Vec<F>, Vec<F>)> = (0..w).map(col_job).collect();
    let (coeffs, lde): (Vec<Vec<F>>, Vec<Vec<F>>) = cols.into_iter().unzip();
    let salts = |label: &[u8]| -> Vec<Vec<F>> {
        (0..LEAF_SALT).map(|k| { let mut x = Xof::new(label, &[seed], k as u64); (0..n0).map(|_| x.fe()).collect() }).collect()
    };
    let row_salt = salts(b"trace leaf salt");
    let row_leaf = |i: usize| -> Vec<F> { (0..w).map(|c| lde[c][i]).chain((0..LEAF_SALT).map(|k| row_salt[k][i])).collect() };
    let mut tree = MerkleTreeChannel::new(trace_tree_cfg(n0), trace_tree_tag(n0, w + LEAF_SALT, ds));
    for i in 0..n0 { tree.push_leaf(&row_leaf(i)); }
    let trace_root = tree.finalize();

    // (2) alpha in K
    let h1 = h_trace(&pi_hash, &trace_root, ds);
    let total: usize = air.groups.iter().map(|g| g.0).sum();
    let alpha = alphas(&h1, total);
    let alpha_c: Vec<[F; DEG]> = alpha.iter().map(|a| comps(*a)).collect();

    // (3) quotient Q = Phi_alpha / Z_H on the coset, component by component over the base field
    let phi_at = |i: usize| -> [F; DEG] {
        let x = coset.element(i);
        let cu: Vec<F> = (0..w).map(|c| lde[c][i]).collect();
        let nx: Vec<F> = (0..w).map(|c| lde[c][(i + air.blowup) % n0]).collect();
        let cv = eval_f(&cu, &nx);
        let (mut acc, mut j) = ([F::zero(); DEG], 0usize);
        for (cnt, v) in air.groups {
            let m = crate::sound::complement_vanishing_multiplier(x, n, v);
            let mut g = [F::zero(); DEG];
            for _ in 0..*cnt { let c = cv[j]; if !c.is_zero() { for k in 0..DEG { g[k] += alpha_c[j][k] * c; } } j += 1; }
            for k in 0..DEG { acc[k] += g[k] * m; }
        }
        acc
    };
    #[cfg(feature = "parallel")]
    let phi: Vec<[F; DEG]> = (0..n0).into_par_iter().map(phi_at).collect();
    #[cfg(not(feature = "parallel"))]
    let phi: Vec<[F; DEG]> = (0..n0).map(phi_at).collect();
    #[cfg(any(test, feature = "cheat-hooks"))]
    let cheat = CHEAT_POINTWISE_QUOTIENT.load(std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(any(test, feature = "cheat-hooks")))]
    let cheat = false;
    let q_comp: Vec<Vec<F>> = (0..DEG).map(|k| {
        let col: Vec<F> = phi.iter().map(|p| p[k]).collect();
        if cheat {
            // TEST HOOK (cheating prover): Q(x) = Phi(x)/Z_H(x) pointwise. Q is then far from
            // low-degree for a violating trace, and only the low-degree test can catch it.
            return (0..n0).map(|i| col[i] * z_h_at(coset.element(i), n).inverse().unwrap()).collect();
        }
        let mut co = coset.ifft(&col);
        for i in (n..n0).rev() { let hi = co[i]; co[i - n] += hi; }
        let mut q: Vec<F> = co[n..].to_vec();
        q.resize(n0, F::zero());
        coset.fft(&q)
    }).collect();
    let q_at = |i: usize| -> Ext { Ext::from_fp_components(&(0..DEG).map(|k| q_comp[k][i]).collect::<Vec<F>>()).unwrap() };

    // blinder g: uniformly random in K[X], degree < deg_bound
    let g_comp: Vec<Vec<F>> = (0..DEG).map(|d| {
        let mut x = Xof::new(b"blinder", &[seed], d as u64);
        let mut co = vec![F::zero(); n0];
        for i in 0..air.deg_bound { co[i] = x.fe(); }
        coset.fft(&co)
    }).collect();
    let g_at = |i: usize| -> Ext { Ext::from_fp_components(&(0..DEG).map(|k| g_comp[k][i]).collect::<Vec<F>>()).unwrap() };
    let qg_salt = salts(b"quotient leaf salt");
    let qg_leaf = |i: usize| -> Vec<F> { (0..DEG).map(|k| q_comp[k][i]).chain((0..DEG).map(|k| g_comp[k][i])).chain((0..LEAF_SALT).map(|k| qg_salt[k][i])).collect() };
    let mut qg_tree = MerkleTreeChannel::new(trace_tree_cfg(n0), qg_tag(n0, ds));
    for i in 0..n0 { qg_tree.push_leaf(&qg_leaf(i)); }
    let qg_root = qg_tree.finalize();

    // (4) z, (5) claims
    let h2 = h_qg(&h1, &qg_root);
    let (z, gz) = z_challenge(&h2, n);
    let claim = |c: usize| horner_ext(&coeffs[c], z);
    #[cfg(feature = "parallel")]
    let claims_cur: Vec<Ext> = (0..air.secret_cols).into_par_iter().map(claim).collect();
    #[cfg(not(feature = "parallel"))]
    let claims_cur: Vec<Ext> = (0..air.secret_cols).map(claim).collect();
    let claims_nxt: Vec<Ext> = air.nxt_cols.iter().map(|&c| horner_ext(&coeffs[c], gz)).collect();
    let pub_at_z: Vec<Ext> = (air.secret_cols..w).map(|c| horner_ext(&coeffs[c], z)).collect();
    let q_hat = q_hat_from_claims(air, &alpha, z, &claims_cur, &claims_nxt, &pub_at_z, &eval_e).expect("q_hat");

    // (6) gamma and the batched function
    let h3 = h_claims(&h2, &claims_cur, &claims_nxt);
    let u = build_units(air, gamma_challenge(&h3), z, gz, &claims_cur, &claims_nxt);
    let f0_job = |i: usize| -> Ext {
        let row: Vec<F> = (0..w).map(|c| lde[c][i]).collect();
        f0_at(&u, coset.element(i), &row, q_at(i), q_hat, g_at(i))
    };
    #[cfg(feature = "parallel")]
    let f0: Vec<Ext> = (0..n0).into_par_iter().map(f0_job).collect();
    #[cfg(not(feature = "parallel"))]
    let f0: Vec<Ext> = (0..n0).map(f0_job).collect();

    // (7) low-degree test, (8) openings
    let fri_proof = deep_fri_prove_stir_ext::<Ext>(f0, FriDomain::new_radix2(n0), &fri_params(air, h3));
    let positions = extract_query_positions_stir_ext(&fri_proof).expect("query positions");
    let (mut orow, mut oqg) = (Vec::new(), Vec::new());
    for &pos in &positions {
        orow.push(TraceOpening { cells: row_leaf(pos), merkle: tree.open(pos) });
        oqg.push(TraceOpening { cells: qg_leaf(pos), merkle: qg_tree.open(pos) });
    }
    let mut fri_bytes = Vec::new();
    fri_proof.serialize_with_mode(&mut fri_bytes, Compress::Yes).expect("serialize FRI");
    BoundProof { fri_proof_bytes: fri_bytes, trace_root, qg_root, claims_cur, claims_nxt, openings_row: orow, openings_qg: oqg }
}

/// `public_cols[k]` = values on the trace domain of public column `secret_cols + k`.
pub fn verify_bound(
    air: &BoundAir,
    proof: &BoundProof,
    pi_hash: [u8; 32],
    ds: &[u8],
    public_cols: &[Vec<F>],
    eval_e: impl Fn(&[Ext], &[Ext]) -> Vec<Ext>,
) -> Result<(), String> {
    check_shape(air);
    let (n, n0, w) = (air.n_trace, air.n_trace * air.blowup, air.width);
    if public_cols.len() != w - air.secret_cols { return Err("public column count".into()); }
    if proof.claims_cur.len() != air.secret_cols || proof.claims_nxt.len() != air.nxt_cols.len() {
        return Err("claim count".into());
    }
    let h_dom = GeneralEvaluationDomain::<F>::new(n).unwrap();
    let pub_coeffs: Vec<Vec<F>> = public_cols.iter().map(|c| h_dom.ifft(c)).collect();

    let h1 = h_trace(&pi_hash, &proof.trace_root, ds);
    let total: usize = air.groups.iter().map(|g| g.0).sum();
    let alpha = alphas(&h1, total);
    let h2 = h_qg(&h1, &proof.qg_root);
    let (z, gz) = z_challenge(&h2, n);
    let pub_at_z: Vec<Ext> = pub_coeffs.iter().map(|c| horner_ext(c, z)).collect();
    let q_hat = q_hat_from_claims(air, &alpha, z, &proof.claims_cur, &proof.claims_nxt, &pub_at_z, &eval_e)?;
    let h3 = h_claims(&h2, &proof.claims_cur, &proof.claims_nxt);
    let u = build_units(air, gamma_challenge(&h3), z, gz, &proof.claims_cur, &proof.claims_nxt);

    frame_fri(&proof.fri_proof_bytes).map_err(|e| format!("low-degree test proof: {e}"))?;
    let fri_proof = DeepFriProofStirExt::<Ext>::deserialize_with_mode(&proof.fri_proof_bytes[..], Compress::Yes, Validate::Yes)
        .map_err(|e| format!("deserialize FRI: {e:?}"))?;
    // The low-degree test reads its domain size and layer data from the
    // proof.  Pin them to the verifier's own shape first: a smaller declared
    // domain would let the fold schedule reach a single point and so impose
    // no degree bound, and a malformed layer list would panic inside the test.
    let fp = fri_params(air, h3);
    if fri_proof.n0 != n0 { return Err(format!("low-degree test domain {} != {n0}", fri_proof.n0)); }
    // The test never reads the generator the proof carries; it is compared with the verifier's
    // own so that the field cannot be altered without the proof being refused.
    if fri_proof.omega0 != FriDomain::new_radix2(n0).omega { return Err("low-degree test domain generator".into()); }
    let layers = fp.schedule.len();
    if fri_proof.roots.len() != layers { return Err("low-degree test layer count".into()); }
    match &fri_proof.stir_coset_evals {
        Some(e) if e.len() == layers && e.iter().zip(&fp.schedule).all(|(v, &m)| v.len() == m) => {}
        _ => return Err("low-degree test out-of-domain values".into()),
    }
    if fri_proof.coeff_root.is_none() || fri_proof.coeff_tuples.is_none() {
        return Err("low-degree test final commitment missing".into());
    }
    if !deep_fri_verify_stir_ext::<Ext>(&fp, &fri_proof) { return Err("low-degree test rejected".into()); }
    let positions = extract_query_positions_stir_ext(&fri_proof)?;
    let nq = positions.len();
    if nq != air.queries { return Err(format!("query count {nq} != {}", air.queries)); }
    if proof.openings_row.len() != nq || proof.openings_qg.len() != nq { return Err("opening count".into()); }

    let cfg = trace_tree_cfg(n0);
    let tag = trace_tree_tag(n0, w + LEAF_SALT, ds);
    let qtag = qg_tag(n0, ds);
    let open_ok = |root: [u8; HASH_BYTES], tag: &[u8; HASH_BYTES], o: &TraceOpening, pos: usize, cells: usize| -> bool {
        o.cells.len() == cells && o.merkle.index == pos
            && compute_leaf_hash(&cfg, pos, &o.cells) == o.merkle.leaf
            && MerkleTreeChannel::verify_opening(&cfg, root, &o.merkle, tag)
    };
    for k in 0..nq {
        let (pos, f0_x) = extract_query_f0_stir_ext(&fri_proof, k)?;
        let (ro, qo) = (&proof.openings_row[k], &proof.openings_qg[k]);
        if !open_ok(proof.trace_root, &tag, ro, pos, w + LEAF_SALT) { return Err(format!("query {k}: trace-row opening")); }
        if !open_ok(proof.qg_root, &qtag, qo, pos, 2 * DEG + LEAF_SALT) { return Err(format!("query {k}: quotient/blinder opening")); }
        let x = air.coset * lde_omega_pow(pos, n0);
        for (j, pc) in pub_coeffs.iter().enumerate() {
            if ro.cells[air.secret_cols + j] != horner_base(pc, x) { return Err(format!("query {k}: public column mismatch")); }
        }
        let q_x = Ext::from_fp_components(&qo.cells[..DEG]).ok_or("Q cells")?;
        let g_x = Ext::from_fp_components(&qo.cells[DEG..2 * DEG]).ok_or("g cells")?;
        if f0_at(&u, x, &ro.cells[..w], q_x, q_hat, g_x) != f0_x {
            return Err(format!("query {k} (pos {pos}): batched DEEP identity mismatch"));
        }
    }
    Ok(())
}

// ═══════════════════════════════════════════════════════════════════════
//  JOINT PROVER — cross-binding of shared secret columns across sub-AIRs
// ═══════════════════════════════════════════════════════════════════════
//
// Several BoundAir statements are proved under ONE Fiat–Shamir transcript
// so they share the out-of-domain point z.  A shared secret column (same
// height n and the same `mask_ids` entry in both proofs) is masked with
// the SAME random polynomial, so at the common z its masked OOD claims
// satisfy  claim_a − claim_b = T_a(z) − T_b(z)  (the mask cancels).  The
// verifier binds the two columns by checking `claim_a == claim_b`, which
// (over a random z, by Schwartz–Zippel) holds iff the underlying columns
// are equal — a ZK-preserving binding that reveals nothing and needs no
// extra openings.  Public shared quantities bind via identical public
// column values and need no entry here.

/// A cross-binding assertion: secret column `col_a` of sub-proof `a`
/// equals secret column `col_b` of sub-proof `b`.  Both must be
/// prover-secret (`< secret_cols`), have equal height, and carry the same
/// `mask_ids` value so their masks cancel.
#[derive(Clone, Copy, Debug)]
pub struct JointBinding {
    pub a: usize,
    pub col_a: usize,
    pub b: usize,
    pub col_b: usize,
}

/// Bundle of sub-proofs sharing one transcript.
pub struct JointProof {
    pub subs: Vec<BoundProof>,
}

fn joint_h1(pi_hashes: &[[u8; 32]], roots: &[[u8; HASH_BYTES]], ds_list: &[&[u8]]) -> [u8; 32] {
    let mut parts: Vec<&[u8]> = Vec::new();
    for p in 0..pi_hashes.len() {
        parts.push(&pi_hashes[p]);
        parts.push(&roots[p]);
        parts.push(ds_list[p]);
    }
    let mut x = Xof::new(b"joint-h1", &parts, 0);
    let mut o = [0u8; 32];
    x.0.read(&mut o);
    o
}

fn joint_h2(h1: &[u8; 32], qg_roots: &[[u8; HASH_BYTES]]) -> [u8; 32] {
    let mut parts: Vec<&[u8]> = vec![&h1[..]];
    for r in qg_roots {
        parts.push(&r[..]);
    }
    let mut x = Xof::new(b"joint-h2", &parts, 0);
    let mut o = [0u8; 32];
    x.0.read(&mut o);
    o
}

fn joint_sub(h1: &[u8; 32], p: usize) -> [u8; 32] {
    let mut x = Xof::new(b"joint-sub", &[&h1[..]], p as u64);
    let mut o = [0u8; 32];
    x.0.read(&mut o);
    o
}

fn joint_z(h2: &[u8; 32]) -> Ext {
    let mut x = Xof::new(b"z", &[h2], 0);
    loop {
        let c = x.ext();
        if !in_base_field(c) {
            break c;
        }
    }
}

/// Prove several BoundAir statements jointly, binding the shared columns.
#[allow(clippy::too_many_arguments)]
pub fn prove_joint(
    airs: &[&BoundAir],
    traces: &[&[Vec<F>]],
    pi_hashes: &[[u8; 32]],
    ds_list: &[&[u8]],
    mask_ids: &[Vec<u64>],
    joint_seed: &[u8; 32],
    eval_fs: &[&(dyn Fn(&[F], &[F]) -> Vec<F> + Sync)],
    eval_es: &[&(dyn Fn(&[Ext], &[Ext]) -> Vec<Ext>)],
    bindings: &[JointBinding],
) -> JointProof {
    let np = airs.len();
    assert!(
        traces.len() == np && pi_hashes.len() == np && ds_list.len() == np
            && mask_ids.len() == np && eval_fs.len() == np && eval_es.len() == np
    );
    // Validate bindings: both secret, equal height, equal mask id.
    for bd in bindings {
        assert!(bd.col_a < airs[bd.a].secret_cols && bd.col_b < airs[bd.b].secret_cols, "binding on public column");
        assert_eq!(airs[bd.a].n_trace, airs[bd.b].n_trace, "shared columns need equal height");
        assert_eq!(airs[bd.a].mask_deg, airs[bd.b].mask_deg, "shared columns need equal mask_deg");
        assert_eq!(mask_ids[bd.a][bd.col_a], mask_ids[bd.b][bd.col_b], "shared columns need equal mask id");
    }

    // ── Phase 1: commit each masked trace. ───────────────────────────
    let mut coeffs_all: Vec<Vec<Vec<F>>> = Vec::with_capacity(np);
    let mut lde_all: Vec<Vec<Vec<F>>> = Vec::with_capacity(np);
    let mut tree_all: Vec<MerkleTreeChannel> = Vec::with_capacity(np);
    let mut roots: Vec<[u8; HASH_BYTES]> = Vec::with_capacity(np);
    let mut rowsalt_all: Vec<Vec<Vec<F>>> = Vec::with_capacity(np);
    for p in 0..np {
        let air = airs[p];
        check_shape(air);
        let (n, n0, w) = (air.n_trace, air.n_trace * air.blowup, air.width);
        assert_eq!(traces[p].len(), w);
        assert_eq!(mask_ids[p].len(), air.secret_cols);
        let h_dom = GeneralEvaluationDomain::<F>::new(n).unwrap();
        let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n0).unwrap().get_coset(air.coset).unwrap();
        let mids = &mask_ids[p];
        let col_job = |c: usize| -> (Vec<F>, Vec<F>) {
            let mut co = h_dom.ifft(&traces[p][c]);
            co.resize(n + air.mask_deg, F::zero());
            if c < air.secret_cols {
                let mut x = Xof::new(b"mask", &[joint_seed], mids[c]);
                for i in 0..air.mask_deg {
                    let r = x.fe();
                    co[i] -= r;
                    co[n + i] += r;
                }
            }
            let mut padded = co.clone();
            padded.resize(n0, F::zero());
            (co, coset.fft(&padded))
        };
        let cols: Vec<(Vec<F>, Vec<F>)> = (0..w).map(col_job).collect();
        let (coeffs, lde): (Vec<Vec<F>>, Vec<Vec<F>>) = cols.into_iter().unzip();
        let salts = |label: &[u8]| -> Vec<Vec<F>> {
            (0..LEAF_SALT)
                .map(|k| {
                    let mut x = Xof::new(label, &[joint_seed], ((p as u64) << 40) | (k as u64));
                    (0..n0).map(|_| x.fe()).collect()
                })
                .collect()
        };
        let row_salt = salts(b"trace leaf salt");
        let row_leaf = |i: usize| -> Vec<F> {
            (0..w).map(|c| lde[c][i]).chain((0..LEAF_SALT).map(|k| row_salt[k][i])).collect()
        };
        let mut tree = MerkleTreeChannel::new(trace_tree_cfg(n0), trace_tree_tag(n0, w + LEAF_SALT, ds_list[p]));
        for i in 0..n0 {
            tree.push_leaf(&row_leaf(i));
        }
        let root = tree.finalize();
        coeffs_all.push(coeffs);
        lde_all.push(lde);
        tree_all.push(tree);
        roots.push(root);
        rowsalt_all.push(row_salt);
    }

    let h1j = joint_h1(pi_hashes, &roots, ds_list);

    // ── Phase 2: per-proof alpha, quotient, blinder, qg commit. ──────
    let mut alpha_all: Vec<Vec<Ext>> = Vec::with_capacity(np);
    let mut qcomp_all: Vec<Vec<Vec<F>>> = Vec::with_capacity(np);
    let mut gcomp_all: Vec<Vec<Vec<F>>> = Vec::with_capacity(np);
    let mut qgtree_all: Vec<MerkleTreeChannel> = Vec::with_capacity(np);
    let mut qgroots: Vec<[u8; HASH_BYTES]> = Vec::with_capacity(np);
    let mut qgsalt_all: Vec<Vec<Vec<F>>> = Vec::with_capacity(np);
    for p in 0..np {
        let air = airs[p];
        let (n, n0, w) = (air.n_trace, air.n_trace * air.blowup, air.width);
        let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n0).unwrap().get_coset(air.coset).unwrap();
        let lde = &lde_all[p];
        let total: usize = air.groups.iter().map(|g| g.0).sum();
        let alpha = alphas(&joint_sub(&h1j, p), total);
        let alpha_c: Vec<[F; DEG]> = alpha.iter().map(|a| comps(*a)).collect();
        let phi_at = |i: usize| -> [F; DEG] {
            let x = coset.element(i);
            let cu: Vec<F> = (0..w).map(|c| lde[c][i]).collect();
            let nx: Vec<F> = (0..w).map(|c| lde[c][(i + air.blowup) % n0]).collect();
            let cv = (eval_fs[p])(&cu, &nx);
            let (mut acc, mut j) = ([F::zero(); DEG], 0usize);
            for (cnt, v) in air.groups {
                let m = crate::sound::complement_vanishing_multiplier(x, n, v);
                let mut g = [F::zero(); DEG];
                for _ in 0..*cnt {
                    let c = cv[j];
                    if !c.is_zero() {
                        for k in 0..DEG {
                            g[k] += alpha_c[j][k] * c;
                        }
                    }
                    j += 1;
                }
                for k in 0..DEG {
                    acc[k] += g[k] * m;
                }
            }
            acc
        };
        let phi: Vec<[F; DEG]> = (0..n0).map(phi_at).collect();
        let q_comp: Vec<Vec<F>> = (0..DEG)
            .map(|k| {
                let col: Vec<F> = phi.iter().map(|p| p[k]).collect();
                let mut co = coset.ifft(&col);
                for i in (n..n0).rev() {
                    let hi = co[i];
                    co[i - n] += hi;
                }
                let mut q: Vec<F> = co[n..].to_vec();
                q.resize(n0, F::zero());
                coset.fft(&q)
            })
            .collect();
        let g_comp: Vec<Vec<F>> = (0..DEG)
            .map(|d| {
                let mut x = Xof::new(b"blinder", &[joint_seed], ((p as u64) << 40) | (d as u64));
                let mut co = vec![F::zero(); n0];
                for i in 0..air.deg_bound {
                    co[i] = x.fe();
                }
                coset.fft(&co)
            })
            .collect();
        let qg_salt: Vec<Vec<F>> = (0..LEAF_SALT)
            .map(|k| {
                let mut x = Xof::new(b"quotient leaf salt", &[joint_seed], ((p as u64) << 40) | (k as u64));
                (0..n0).map(|_| x.fe()).collect()
            })
            .collect();
        let qg_leaf = |i: usize| -> Vec<F> {
            (0..DEG)
                .map(|k| q_comp[k][i])
                .chain((0..DEG).map(|k| g_comp[k][i]))
                .chain((0..LEAF_SALT).map(|k| qg_salt[k][i]))
                .collect()
        };
        let mut qg_tree = MerkleTreeChannel::new(trace_tree_cfg(n0), qg_tag(n0, ds_list[p]));
        for i in 0..n0 {
            qg_tree.push_leaf(&qg_leaf(i));
        }
        let qg_root = qg_tree.finalize();
        alpha_all.push(alpha);
        qcomp_all.push(q_comp);
        gcomp_all.push(g_comp);
        qgroots.push(qg_root);
        qgtree_all.push(qg_tree);
        qgsalt_all.push(qg_salt);
    }

    let h2j = joint_h2(&h1j, &qgroots);
    let z = joint_z(&h2j);

    // ── Phase 3: per-proof claims at the common z, f0, FRI, openings. ─
    let mut subs: Vec<BoundProof> = Vec::with_capacity(np);
    for p in 0..np {
        let air = airs[p];
        let (n, n0, w) = (air.n_trace, air.n_trace * air.blowup, air.width);
        let coset = ark_poly::Radix2EvaluationDomain::<F>::new(n0).unwrap().get_coset(air.coset).unwrap();
        let coeffs = &coeffs_all[p];
        let lde = &lde_all[p];
        let q_comp = &qcomp_all[p];
        let g_comp = &gcomp_all[p];
        let gz = z * Ext::from_fp(lde_omega_pow(1, n));
        let claims_cur: Vec<Ext> = (0..air.secret_cols).map(|c| horner_ext(&coeffs[c], z)).collect();
        let claims_nxt: Vec<Ext> = air.nxt_cols.iter().map(|&c| horner_ext(&coeffs[c], gz)).collect();
        let pub_at_z: Vec<Ext> = (air.secret_cols..w).map(|c| horner_ext(&coeffs[c], z)).collect();
        let q_hat = q_hat_from_claims(air, &alpha_all[p], z, &claims_cur, &claims_nxt, &pub_at_z, eval_es[p]).expect("q_hat");
        let h3 = h_claims(&h2j, &claims_cur, &claims_nxt);
        let u = build_units(air, gamma_challenge(&h3), z, gz, &claims_cur, &claims_nxt);
        let q_at = |i: usize| -> Ext { Ext::from_fp_components(&(0..DEG).map(|k| q_comp[k][i]).collect::<Vec<F>>()).unwrap() };
        let g_at = |i: usize| -> Ext { Ext::from_fp_components(&(0..DEG).map(|k| g_comp[k][i]).collect::<Vec<F>>()).unwrap() };
        let f0: Vec<Ext> = (0..n0)
            .map(|i| {
                let row: Vec<F> = (0..w).map(|c| lde[c][i]).collect();
                f0_at(&u, coset.element(i), &row, q_at(i), q_hat, g_at(i))
            })
            .collect();
        let fri_proof = deep_fri_prove_stir_ext::<Ext>(f0, FriDomain::new_radix2(n0), &fri_params(air, h3));
        let positions = extract_query_positions_stir_ext(&fri_proof).expect("query positions");
        let row_salt = &rowsalt_all[p];
        let qg_salt = &qgsalt_all[p];
        let row_leaf = |i: usize| -> Vec<F> {
            (0..w).map(|c| lde[c][i]).chain((0..LEAF_SALT).map(|k| row_salt[k][i])).collect()
        };
        let qg_leaf = |i: usize| -> Vec<F> {
            (0..DEG).map(|k| q_comp[k][i]).chain((0..DEG).map(|k| g_comp[k][i])).chain((0..LEAF_SALT).map(|k| qg_salt[k][i])).collect()
        };
        let (mut orow, mut oqg) = (Vec::new(), Vec::new());
        for &pos in &positions {
            orow.push(TraceOpening { cells: row_leaf(pos), merkle: tree_all[p].open(pos) });
            oqg.push(TraceOpening { cells: qg_leaf(pos), merkle: qgtree_all[p].open(pos) });
        }
        let mut fri_bytes = Vec::new();
        fri_proof.serialize_with_mode(&mut fri_bytes, Compress::Yes).expect("serialize FRI");
        subs.push(BoundProof {
            fri_proof_bytes: fri_bytes,
            trace_root: roots[p],
            qg_root: qgroots[p],
            claims_cur,
            claims_nxt,
            openings_row: orow,
            openings_qg: oqg,
        });
    }

    JointProof { subs }
}

/// Verify a joint proof: each sub-proof under the common transcript, plus
/// the shared-column claim equalities.
#[allow(clippy::too_many_arguments)]
pub fn verify_joint(
    airs: &[&BoundAir],
    proof: &JointProof,
    pi_hashes: &[[u8; 32]],
    ds_list: &[&[u8]],
    public_cols: &[Vec<Vec<F>>],
    eval_es: &[&(dyn Fn(&[Ext], &[Ext]) -> Vec<Ext>)],
    bindings: &[JointBinding],
) -> Result<(), String> {
    let np = airs.len();
    if proof.subs.len() != np {
        return Err("sub-proof count".into());
    }
    for p in 0..np {
        check_shape(airs[p]);
    }
    // Recompute the joint challenges.
    let roots: Vec<[u8; HASH_BYTES]> = proof.subs.iter().map(|s| s.trace_root).collect();
    let qgroots: Vec<[u8; HASH_BYTES]> = proof.subs.iter().map(|s| s.qg_root).collect();
    let h1j = joint_h1(pi_hashes, &roots, ds_list);
    let h2j = joint_h2(&h1j, &qgroots);
    let z = joint_z(&h2j);

    for p in 0..np {
        let air = airs[p];
        let sub = &proof.subs[p];
        let (n, n0, w) = (air.n_trace, air.n_trace * air.blowup, air.width);
        if public_cols[p].len() != w - air.secret_cols {
            return Err(format!("proof {p}: public column count"));
        }
        if sub.claims_cur.len() != air.secret_cols || sub.claims_nxt.len() != air.nxt_cols.len() {
            return Err(format!("proof {p}: claim count"));
        }
        let h_dom = GeneralEvaluationDomain::<F>::new(n).unwrap();
        let pub_coeffs: Vec<Vec<F>> = public_cols[p].iter().map(|c| h_dom.ifft(c)).collect();
        let total: usize = air.groups.iter().map(|g| g.0).sum();
        let alpha = alphas(&joint_sub(&h1j, p), total);
        let gz = z * Ext::from_fp(lde_omega_pow(1, n));
        let pub_at_z: Vec<Ext> = pub_coeffs.iter().map(|c| horner_ext(c, z)).collect();
        let q_hat = q_hat_from_claims(air, &alpha, z, &sub.claims_cur, &sub.claims_nxt, &pub_at_z, eval_es[p])
            .map_err(|e| format!("proof {p}: {e}"))?;
        let h3 = h_claims(&h2j, &sub.claims_cur, &sub.claims_nxt);
        let u = build_units(air, gamma_challenge(&h3), z, gz, &sub.claims_cur, &sub.claims_nxt);

        frame_fri(&sub.fri_proof_bytes).map_err(|e| format!("proof {p}: low-degree test proof: {e}"))?;
        let fri_proof = DeepFriProofStirExt::<Ext>::deserialize_with_mode(&sub.fri_proof_bytes[..], Compress::Yes, Validate::Yes)
            .map_err(|e| format!("proof {p}: deserialize FRI: {e:?}"))?;
        let fp = fri_params(air, h3);
        if fri_proof.n0 != n0 {
            return Err(format!("proof {p}: low-degree test domain {} != {n0}", fri_proof.n0));
        }
        if fri_proof.omega0 != FriDomain::new_radix2(n0).omega {
            return Err(format!("proof {p}: low-degree test domain generator"));
        }
        let layers = fp.schedule.len();
        if fri_proof.roots.len() != layers {
            return Err(format!("proof {p}: low-degree test layer count"));
        }
        match &fri_proof.stir_coset_evals {
            Some(e) if e.len() == layers && e.iter().zip(&fp.schedule).all(|(v, &m)| v.len() == m) => {}
            _ => return Err(format!("proof {p}: low-degree test out-of-domain values")),
        }
        if fri_proof.coeff_root.is_none() || fri_proof.coeff_tuples.is_none() {
            return Err(format!("proof {p}: low-degree test final commitment missing"));
        }
        if !deep_fri_verify_stir_ext::<Ext>(&fp, &fri_proof) {
            return Err(format!("proof {p}: low-degree test rejected"));
        }
        let positions = extract_query_positions_stir_ext(&fri_proof).map_err(|e| format!("proof {p}: {e}"))?;
        let nq = positions.len();
        if nq != air.queries {
            return Err(format!("proof {p}: query count {nq} != {}", air.queries));
        }
        if sub.openings_row.len() != nq || sub.openings_qg.len() != nq {
            return Err(format!("proof {p}: opening count"));
        }
        let cfg = trace_tree_cfg(n0);
        let tag = trace_tree_tag(n0, w + LEAF_SALT, ds_list[p]);
        let qtag = qg_tag(n0, ds_list[p]);
        let open_ok = |root: [u8; HASH_BYTES], tag: &[u8; HASH_BYTES], o: &TraceOpening, pos: usize, cells: usize| -> bool {
            o.cells.len() == cells && o.merkle.index == pos
                && compute_leaf_hash(&cfg, pos, &o.cells) == o.merkle.leaf
                && MerkleTreeChannel::verify_opening(&cfg, root, &o.merkle, tag)
        };
        for k in 0..nq {
            let (pos, f0_x) = extract_query_f0_stir_ext(&fri_proof, k).map_err(|e| format!("proof {p}: {e}"))?;
            let (ro, qo) = (&sub.openings_row[k], &sub.openings_qg[k]);
            if !open_ok(sub.trace_root, &tag, ro, pos, w + LEAF_SALT) {
                return Err(format!("proof {p} query {k}: trace-row opening"));
            }
            if !open_ok(sub.qg_root, &qtag, qo, pos, 2 * DEG + LEAF_SALT) {
                return Err(format!("proof {p} query {k}: quotient/blinder opening"));
            }
            let x = air.coset * lde_omega_pow(pos, n0);
            for (j, pc) in pub_coeffs.iter().enumerate() {
                if ro.cells[air.secret_cols + j] != horner_base(pc, x) {
                    return Err(format!("proof {p} query {k}: public column mismatch"));
                }
            }
            let q_x = Ext::from_fp_components(&qo.cells[..DEG]).ok_or("Q cells")?;
            let g_x = Ext::from_fp_components(&qo.cells[DEG..2 * DEG]).ok_or("g cells")?;
            if f0_at(&u, x, &ro.cells[..w], q_x, q_hat, g_x) != f0_x {
                return Err(format!("proof {p} query {k} (pos {pos}): batched DEEP identity mismatch"));
            }
        }
    }

    // Shared-column cross-binding: masks cancel at the common z.
    for bd in bindings {
        if airs[bd.a].n_trace != airs[bd.b].n_trace {
            return Err("binding: unequal height".into());
        }
        if proof.subs[bd.a].claims_cur[bd.col_a] != proof.subs[bd.b].claims_cur[bd.col_b] {
            return Err(format!(
                "cross-binding failed: proof {} col {} != proof {} col {}",
                bd.a, bd.col_a, bd.b, bd.col_b
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod joint_tests {
    use super::*;

    // Two height-64 sub-AIRs, each enforcing col0 ∈ {0,1} on all rows,
    // sharing col0.  Honest: identical col0 ⇒ binding holds.  A 0↔1 flip
    // in one proof's col0 keeps that proof valid (still boolean) but
    // breaks the shared binding.
    fn toy_air() -> (usize, usize) {
        (64usize, 4usize) // (n_trace, width)
    }

    fn build(col0: &[F]) -> Vec<Vec<F>> {
        let (n, w) = toy_air();
        let mut t: Vec<Vec<F>> = (0..w).map(|_| vec![F::zero(); n]).collect();
        for r in 0..n {
            t[0][r] = col0[r];
        }
        t
    }

    #[test]
    fn joint_binding_honest_and_tamper() {
        let (n, w) = toy_air();
        let col0: Vec<F> = (0..n).map(|r| F::from((r % 2) as u64)).collect();
        let t0 = build(&col0);
        let t1 = build(&col0);

        let eval = |c: &[F], _n: &[F]| vec![c[0] * (c[0] - F::one())];
        let eval_e = |c: &[Ext], _n: &[Ext]| vec![c[0] * (c[0] - eo())];
        let groups: Vec<(usize, Vec<usize>)> = vec![(1, (0..n).collect())];
        let nxt_cols: Vec<usize> = Vec::new();
        let (queries, mask_deg) = (55usize, 128usize);
        let deg_bound = (2 * (n + mask_deg)).next_power_of_two();
        let mut blowup = 8usize;
        while 4 * deg_bound > n * blowup {
            blowup *= 2;
        }
        let air = BoundAir {
            n_trace: n, blowup, width: w, secret_cols: w, nxt_cols: &nxt_cols,
            groups: &groups, deg_bound, queries, mask_deg,
            coset: <F as ark_ff::FftField>::GENERATOR,
        };
        let airs: Vec<&BoundAir> = vec![&air, &air];
        // col0 shares mask id 0; the rest are distinct per proof.
        let mids0 = vec![0u64, 1, 2, 3];
        let mids1 = vec![0u64, 11, 12, 13];
        let mask_ids = vec![mids0, mids1];
        let evfs: Vec<&(dyn Fn(&[F], &[F]) -> Vec<F> + Sync)> = vec![&eval, &eval];
        let eves: Vec<&(dyn Fn(&[Ext], &[Ext]) -> Vec<Ext>)> = vec![&eval_e, &eval_e];
        let bindings = vec![JointBinding { a: 0, col_a: 0, b: 1, col_b: 0 }];
        let pis = [[1u8; 32], [2u8; 32]];
        let ds: Vec<&[u8]> = vec![b"toyA", b"toyB"];
        let seed = [5u8; 32];

        // Isolation: plain prove_bound must work on this toy first.
        let pb = prove_bound(&air, &t0, pis[0], ds[0], &seed, &eval, &eval_e);
        assert!(verify_bound(&air, &pb, pis[0], ds[0], &[], &eval_e).is_ok(), "toy prove_bound sanity");
        eprintln!("toy prove_bound OK");

        // Honest.
        let tr0 = t0.clone();
        let tr1 = t1.clone();
        let traces: Vec<&[Vec<F>]> = vec![&tr0, &tr1];
        let jp = prove_joint(&airs, &traces, &pis, &ds, &mask_ids, &seed, &evfs, &eves, &bindings);
        let pubcols: Vec<Vec<Vec<F>>> = vec![Vec::new(), Vec::new()];
        assert!(
            verify_joint(&airs, &jp, &pis, &ds, &pubcols, &eves, &bindings).is_ok(),
            "honest joint proof with matching shared column must verify"
        );

        // Tamper: flip col0[0] 0→1 in proof 1 (still boolean, so proof 1
        // is individually valid, but the shared binding must now fail).
        let mut col0b = col0.clone();
        col0b[0] = F::one();
        let tb = build(&col0b);
        let traces2: Vec<&[Vec<F>]> = vec![&tr0, &tb];
        let jp2 = prove_joint(&airs, &traces2, &pis, &ds, &mask_ids, &seed, &evfs, &eves, &bindings);
        // Each sub-proof still verifies on its own...
        assert!(
            verify_joint(&airs, &jp2, &pis, &ds, &pubcols, &eves, &[]).is_ok(),
            "both tampered sub-proofs are individually valid (col0 still boolean)"
        );
        // ...but the shared binding rejects.
        let r = verify_joint(&airs, &jp2, &pis, &ds, &pubcols, &eves, &bindings);
        assert!(r.is_err(), "mismatched shared column must fail the cross-binding");
        eprintln!("joint cross-binding: honest binds; mismatch rejected ({r:?})");
    }
}
