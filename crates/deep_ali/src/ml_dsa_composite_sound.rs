//! ML-DSA sound composite: several real sub-AIRs of DIFFERENT heights
//! proved under ONE joint transcript (common out-of-domain point z), with
//! the matched-height cross-bindings enforced by the joint prover.
//!
//! This wires the COEFF chain (decompose → use_hint → w1_encode, all at
//! height K·N) together with the TRANSCRIPT (SHAKE-256, its own height)
//! into a single `prove_joint` call, binding the COEFF chain's shared
//! columns (r1, adjusted_r1).  It demonstrates that the composite scales
//! across heterogeneous heights and measures the combined proof size.
//! The remaining heterogeneous cross-bindings (w_approx, z_ntt, w1↔μ) are
//! mediated by the reshape network (`ml_dsa_reshape_sound`) and added as
//! their offline Beneš controls are computed.
#![allow(non_snake_case)]

#[cfg(test)]
mod tests {
    use ark_ff::{Field, PrimeField};
    use ark_goldilocks::Goldilocks as F;

    use crate::sound::bound::{prove_joint, serialize_bound, verify_joint, BoundAir, JointBinding};
    use crate::sound::Ext;

    use crate::ml_dsa_coeff_sound::{
        coeff_groups, eval_decompose_g, eval_use_hint_g, eval_w1_encode_g, CoeffConsts,
    };
    use crate::ml_dsa_decompose_air as dec;
    use crate::ml_dsa_keccak_sound::KeccakConsts;
    use crate::ml_dsa_transcript_sound as tr;
    use crate::ml_dsa_use_hint_air as uh;
    use crate::ml_dsa_w1_encode_air as w1;

    fn dec_values(n: usize) -> Vec<u32> {
        use crate::ml_dsa::params::Q;
        (0..n).map(|i| ((i as u64 * 2654435761) % Q as u64) as u32).collect()
    }

    #[test]
    #[ignore]
    fn ml_dsa_composite_joint() {
        // r and mask_deg are DERIVED from the masked LDT code rate ρ0 = deg_bound/|H0|
        // (= 1/4 at check_shape), not the ESORICS/basic-AIR 1/32 constant: masking
        // inflates deg_bound above the trace length, so r must track the coarser rate
        // (L1/L3/L5 → 144/212/283). Applied to every sub-AIR of the composite. Env may
        // only raise r / mask_deg above the rate-safe floors.
        let q_override = std::env::var("SOUND_QUERIES").ok().and_then(|v| v.parse::<usize>().ok());
        let m_override = std::env::var("SOUND_MASK_DEG").ok().and_then(|v| v.parse::<usize>().ok());
        // Target inverse rate 1/ρ0 (default 32 = analysed 1/32 headline, r=55/81/108;
        // SOUND_INV_RATE=4 → deployment 1/4, r=144/212/283). Applied to every sub-AIR
        // of the composite via the mk closure.
        let inv_rate = std::env::var("SOUND_INV_RATE").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(32);
        let r_floor = crate::stark_level::num_queries_for_blowup(inv_rate);
        let q = q_override.map_or(r_floor, |x| x.max(r_floor));
        let md = {
            let floor = 2 * q + 2 * crate::permutation_argument::EXT_DEGREE + 1;
            m_override.map_or(floor, |m| m.max(floor))
        };
        let to_u32 = |f: F| -> u32 { f.into_bigint().0[0] as u32 };
        let active = (crate::ml_dsa::params::K * crate::ml_dsa::params::N).min(1024);
        let h_coeff = active.next_power_of_two(); // 1024

        // ── COEFF chain (consistent traces so the bindings hold) ──
        let rvals = dec_values(active);
        let mut t_dec = (0..dec::WIDTH).map(|_| vec![F::ZERO; h_coeff]).collect::<Vec<_>>();
        dec::fill_trace(&mut t_dec, h_coeff, &rvals);
        let r1: Vec<u32> = (0..active).map(|row| to_u32(t_dec[dec::col_r1()][row])).collect();
        let r0_sign: Vec<u32> = (0..active).map(|row| to_u32(t_dec[dec::col_r0_sign()][row])).collect();
        let uh_in: Vec<(u32, u32, u32)> =
            (0..active).map(|i| (r1[i], r0_sign[i], (i as u32) & 1)).collect();
        let mut t_uh = (0..uh::WIDTH).map(|_| vec![F::ZERO; h_coeff]).collect::<Vec<_>>();
        uh::fill_trace(&mut t_uh, h_coeff, &uh_in);
        let adj: Vec<u32> = (0..active).map(|row| to_u32(t_uh[uh::COL_ADJUSTED_R1][row])).collect();
        let mut t_w1 = (0..w1::WIDTH).map(|_| vec![F::ZERO; h_coeff]).collect::<Vec<_>>();
        w1::fill_trace(&mut t_w1, h_coeff, &adj);

        // ── TRANSCRIPT (2-block SHAKE-256) ──
        let msg: Vec<u8> = (0..200u16).map(|i| (i as u8).wrapping_mul(37).wrapping_add(11)).collect();
        let h_tr = 64usize;
        let (t_tr, n_blocks, ctilde) = tr::build_trace(&msg, h_tr);
        let tr_pub = tr::public_columns(h_tr, n_blocks, &ctilde);

        // ── BoundAirs ──
        let g_dec: &'static _ = Box::leak(Box::new(coeff_groups(dec::NUM_CONSTRAINTS, active)));
        let g_uh: &'static _ = Box::leak(Box::new(coeff_groups(uh::NUM_CONSTRAINTS, active)));
        let g_w1: &'static _ = Box::leak(Box::new(coeff_groups(w1::NUM_CONSTRAINTS, active)));
        let g_tr: &'static _ = Box::leak(Box::new(tr::transcript_sound_groups(n_blocks)));

        let mk = |n: usize, w: usize, sc: usize, g: &'static Vec<(usize, Vec<usize>)>,
                  nxt: &'static [usize], queries: usize, mask_deg: usize| -> BoundAir<'static> {
            let deg_bound = (2 * (n + mask_deg)).next_power_of_two();
            let mut blowup = 8usize;
            while inv_rate * deg_bound > n * blowup {
                blowup *= 2;
            }
            BoundAir {
                n_trace: n, blowup, width: w, secret_cols: sc, nxt_cols: nxt,
                groups: g, deg_bound, queries, mask_deg,
                coset: <F as ark_ff::FftField>::GENERATOR,
            }
        };
        let empty: &'static [usize] = &[];
        let tr_nxt: &'static [usize] =
            Box::leak((0..crate::keccak_f1600_air::STATE_BITS).collect::<Vec<usize>>().into_boxed_slice());

        let air_dec = mk(h_coeff, dec::WIDTH, dec::WIDTH, g_dec, empty, q, md);
        let air_uh = mk(h_coeff, uh::WIDTH, uh::WIDTH, g_uh, empty, q, md);
        let air_w1 = mk(h_coeff, w1::WIDTH, w1::WIDTH, g_w1, empty, q, md);
        let air_tr = mk(h_tr, tr::WIDTH, tr::SECRET_COLS, g_tr, tr_nxt, q, md);
        let airs: Vec<&BoundAir> = vec![&air_dec, &air_uh, &air_w1, &air_tr];

        // mask ids (COEFF chain shares r1 and adjusted_r1).
        const SH_R1: u64 = 1_000_000;
        const SH_ADJ: u64 = 2_000_000;
        let mut m_dec: Vec<u64> = (0..dec::WIDTH as u64).collect();
        m_dec[dec::col_r1()] = SH_R1;
        let mut m_uh: Vec<u64> = (100..100 + uh::WIDTH as u64).collect();
        m_uh[uh::COL_R1] = SH_R1;
        m_uh[uh::COL_ADJUSTED_R1] = SH_ADJ;
        let mut m_w1: Vec<u64> = (200..200 + w1::WIDTH as u64).collect();
        m_w1[w1::col_r1()] = SH_ADJ;
        let m_tr: Vec<u64> = (3_000_000..3_000_000 + tr::SECRET_COLS as u64).collect();
        let mask_ids = vec![m_dec, m_uh, m_w1, m_tr];

        // eval closures.
        let cfs: Vec<CoeffConsts<F>> = (0..3).map(|_| CoeffConsts::new()).collect();
        let ces: Vec<CoeffConsts<Ext>> = (0..3).map(|_| CoeffConsts::new()).collect();
        let kf = KeccakConsts::<F>::new();
        let ke = KeccakConsts::<Ext>::new();
        let ef_dec = |c: &[F], _n: &[F]| eval_decompose_g(c, &cfs[0]);
        let ee_dec = |c: &[Ext], _n: &[Ext]| eval_decompose_g(c, &ces[0]);
        let ef_uh = |c: &[F], _n: &[F]| eval_use_hint_g(c, &cfs[1]);
        let ee_uh = |c: &[Ext], _n: &[Ext]| eval_use_hint_g(c, &ces[1]);
        let ef_w1 = |c: &[F], _n: &[F]| eval_w1_encode_g(c, &cfs[2]);
        let ee_w1 = |c: &[Ext], _n: &[Ext]| eval_w1_encode_g(c, &ces[2]);
        let ef_tr = |c: &[F], n: &[F]| tr::eval_transcript_sound_g(c, n, &kf);
        let ee_tr = |c: &[Ext], n: &[Ext]| tr::eval_transcript_sound_g(c, n, &ke);
        let evfs: Vec<&(dyn Fn(&[F], &[F]) -> Vec<F> + Sync)> = vec![&ef_dec, &ef_uh, &ef_w1, &ef_tr];
        let eves: Vec<&(dyn Fn(&[Ext], &[Ext]) -> Vec<Ext>)> = vec![&ee_dec, &ee_uh, &ee_w1, &ee_tr];

        let bindings = vec![
            JointBinding { a: 0, col_a: dec::col_r1(), b: 1, col_b: uh::COL_R1 },
            JointBinding { a: 1, col_a: uh::COL_ADJUSTED_R1, b: 2, col_b: w1::col_r1() },
        ];
        let pis = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
        let ds: Vec<&[u8]> = vec![b"c-dec", b"c-uh", b"c-w1", b"c-tr"];
        let seed = [7u8; 32];

        let traces: Vec<&[Vec<F>]> = vec![&t_dec, &t_uh, &t_w1, &t_tr];
        let t = std::time::Instant::now();
        let jp = prove_joint(&airs, &traces, &pis, &ds, &mask_ids, &seed, &evfs, &eves, &bindings);
        let prove_s = t.elapsed().as_secs_f64();
        let total: usize = jp.subs.iter().map(|s| serialize_bound(s).len()).sum();
        let pubcols: Vec<Vec<Vec<F>>> = vec![Vec::new(), Vec::new(), Vec::new(), tr_pub];
        let t = std::time::Instant::now();
        let ok = verify_joint(&airs, &jp, &pis, &ds, &pubcols, &eves, &bindings).is_ok();
        let verify_s = t.elapsed().as_secs_f64();
        eprintln!(
            "ML-DSA COMPOSITE (COEFF chain + TRANSCRIPT, 4 sub-AIRs, 2 bindings): proof={:.3} MiB prove={prove_s:.2}s verify={verify_s:.3}s; HONEST verify={ok}",
            total as f64 / 1048576.0
        );
        assert!(ok, "honest ML-DSA composite must verify");

        // Tamper: break the COEFF r1 binding (use_hint built from wrong r1).
        let mut uh_in2 = uh_in.clone();
        uh_in2[0].0 = (uh_in2[0].0 + 1) % uh::M;
        let mut t_uh2 = (0..uh::WIDTH).map(|_| vec![F::ZERO; h_coeff]).collect::<Vec<_>>();
        uh::fill_trace(&mut t_uh2, h_coeff, &uh_in2);
        let traces2: Vec<&[Vec<F>]> = vec![&t_dec, &t_uh2, &t_w1, &t_tr];
        let jp2 = prove_joint(&airs, &traces2, &pis, &ds, &mask_ids, &seed, &evfs, &eves, &bindings);
        let bad = verify_joint(&airs, &jp2, &pis, &ds, &pubcols, &eves, &bindings);
        eprintln!("ML-DSA COMPOSITE: tampered r1 binding → verify={:?}", bad.is_ok());
        assert!(bad.is_err(), "tampered composite binding must reject");
    }
}
