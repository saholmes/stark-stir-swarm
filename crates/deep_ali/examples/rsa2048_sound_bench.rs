//! Sound (Theorem-4.1 DEEP-ALI) witness-binding RSA-2048 exp proof.
//! Honest trace ACCEPTS; a single tampered cell REJECTS; prints proof size.
use ark_goldilocks::Goldilocks as F;
use num_bigint::BigUint;
use rand::{Rng, SeedableRng};
use std::time::Instant;
use deep_ali::sound::Ext;
use deep_ali::sound::bound::{prove_bound, serialize_bound, verify_bound, BoundAir};
use deep_ali::rsa2048_exp_air::{build_rsa_exp_multirow_layout, fill_rsa_exp_multirow};
use deep_ali::rsa2048_field_air::RSA_NUM_LIMBS;
use deep_ali::rsa2048_sound::{eval_rsa_exp_all, rsa_exp_groups, RsaConsts};

fn gen_bits(rng: &mut rand::rngs::StdRng, bits: u32) -> BigUint {
    let bytes = (bits as usize + 7) / 8;
    let mut buf = vec![0u8; bytes];
    rng.fill(&mut buf[..]);
    buf[0] |= 0x80; // top bit set -> 2048-bit
    BigUint::from_bytes_be(&buf)
}

fn main() {
    let (n_trace, blowup, queries, mask_deg, deg_bound) = (32usize, 512usize, 55usize, 128usize, 512usize);
    let (layout, width) = build_rsa_exp_multirow_layout(0);
    let mut rng = rand::rngs::StdRng::seed_from_u64(1);
    let n = gen_bits(&mut rng, 2048);
    let s = &gen_bits(&mut rng, 2047) % &n;
    let em = s.modpow(&BigUint::from(65537u64), &n);

    let mut trace: Vec<Vec<F>> = (0..width).map(|_| vec![F::from(0u64); n_trace]).collect();
    fill_rsa_exp_multirow(&mut trace, &layout, n_trace, &n, &s, &em);

    let cf = RsaConsts::<F>::new();
    let ce = RsaConsts::<Ext>::new();
    let eval_f = |c: &[F], nx: &[F]| eval_rsa_exp_all(c, nx, &layout, &cf);
    let eval_e = |c: &[Ext], nx: &[Ext]| eval_rsa_exp_all(c, nx, &layout, &ce);

    let mut nxt_cols: Vec<usize> = Vec::new();
    for base in [layout.acc_base, layout.s_base, layout.n_base, layout.em_base] {
        nxt_cols.extend(base..base + RSA_NUM_LIMBS);
    }
    let groups = rsa_exp_groups(n_trace);
    let air = BoundAir {
        n_trace, blowup, width, secret_cols: width, nxt_cols: &nxt_cols,
        groups: &groups, deg_bound, queries, mask_deg,
        coset: <F as ark_ff::FftField>::GENERATOR,
    };
    println!("RSA-2048 sound AIR: width={width}, n_trace={n_trace}, blowup={blowup}, r={queries}, constraints={}",
             groups.iter().map(|g| g.0).sum::<usize>());
    let ph = [3u8; 32]; let seed = [4u8; 32]; let ds = b"rsa-sound";

    let t = Instant::now();
    let proof = prove_bound(&air, &trace, ph, ds, &seed, &eval_f, &eval_e);
    let prove_s = t.elapsed().as_secs_f64();
    let bytes = serialize_bound(&proof);
    let t = Instant::now();
    let ok = verify_bound(&air, &proof, ph, ds, &[], &eval_e).is_ok();
    let verify_s = t.elapsed().as_secs_f64();
    println!("HONEST: verify={ok}  proof={:.3} MiB  prove={prove_s:.1}s verify={verify_s:.2}s",
             bytes.len() as f64 / 1048576.0);
    assert!(ok, "honest RSA proof must verify");

    // tamper: flip one c-limb cell at row 0 (breaks the mul-gadget position identity)
    let mut bad = trace.clone();
    bad[layout.mul.c_limbs_base][0] = bad[layout.mul.c_limbs_base][0] + F::from(1u64);
    let bad_proof = prove_bound(&air, &bad, ph, ds, &seed, &eval_f, &eval_e);
    let bad_ok = verify_bound(&air, &bad_proof, ph, ds, &[], &eval_e).is_ok();
    println!("TAMPERED (one c-limb cell): verify={bad_ok}");
    assert!(!bad_ok, "SOUNDNESS BROKEN: tampered RSA trace verified");
    println!("=> sound witness-binding RSA-2048 proof: honest accepts, tampered rejects");
}
