# Sound re-measurement — all four schemes, L1/L3/L5 (AWS)

Re-measures the **sound** (DEEP-ALI trace-binding + masking/blinder ZK)
rebuild of every Table 5.4 scheme, replacing the unsound numbers:

| scheme | unsound (L1/L3/L5) | sound target |
|---|---|---|
| RSA-2048 (exp)      | 9.8 / 14.8 / 20.2 MiB | ~5.8 (L1 measured on Mac) |
| Ed25519 (K=256)     | 35.4 / 52.5 / 70.5 MiB | ~21.5 (L1) |
| ECDSA-P256 (K=256)  | 165 / 243 / 324 MiB   | ~95–110 (L1) |
| ML-DSA-44 composite | 17.4 / 31.9 / 55.1 MiB | ~14.4 (L1) |

Every sound proof comes out **smaller** than its unsound original.

**Box:** Graviton4 `r8g.4xlarge` (16 vCPU, 128 GiB) — ECDSA K=256 peaks
~40–50 GiB.  The instance IP changes on restart; get the current
`ec2-user@<IP>` and the key path from the operator (not stored here).

**Estimated wall time:** ~1.5–3 h total, ECDSA-dominated.  Setup ~20 min;
RSA < 5 min; Ed25519 ~15–20 min; ECDSA ~1–2 h (set `TAMPER_L1_ONLY=1` to
roughly halve it); ML-DSA ~15–30 min.

## 1. Ship the repo (no git on the box → rsync)

```bash
# on the Mac — fill in the current host and key
BOX=ec2-user@<CURRENT_BOX_IP>
KEY=<path-to-key>.pem

rsync -az --delete --exclude target --exclude .git \
  -e "ssh -i $KEY" \
  "/Volumes/SAHexternal 1/Documents/stark-stir-swarm/" \
  "$BOX:~/stark-stir-swarm/"
```

## 2. One-time setup on the box

```bash
ssh -i $KEY $BOX
cd ~/stark-stir-swarm/scripts/aws-bench
./setup.sh                      # rustup + deps + gnu-time (peak RSS)
rustup toolchain install nightly   # the deep_ali test build needs nightly
```

> If the script's `cargo` is stable, either `rustup default nightly` for
> the session, or edit the two `cargo test` lines in `bench-sound-all.sh`
> to `cargo +nightly test …`.

## 3. Run the sweep

```bash
cd ~/stark-stir-swarm/scripts/aws-bench

# Smoke-test first (light schemes, L1 only, ~5 min):
SCHEMES="rsa ed25519 mldsa" LEVELS="L1" ./bench-sound-all.sh

# Full sweep (all four, L1/L3/L5), with ECDSA tamper only at L1:
TAMPER_L1_ONLY=1 ./bench-sound-all.sh
```

Per run it prints and appends to `results/sound-all.csv`:

```
scheme,level,ext_field,hash,r,n_trace,blowup,prove_ms,verify_ms,proof_kib,peak_rss_mib,run_idx,ldt
rsa,L1,Fp6,SHA3-256,55,...   ed25519,L1,...   ecdsa,L1,...   mldsa,L1,...
```

and a per-run line:

```
[sound-all] ecdsa L1: proof=…MiB prove=…s honest=true tamper_rejected=true peakRSS=…MiB
```

**Acceptance gates (every scheme/level):** `honest=true` and, where a
tamper is run, `tamper_rejected=true`.  The `proof` numbers are the new
Table 5.4 figures.

## 4. Individual tests (if you want to run one by hand)

```bash
# e.g. ECDSA L3 honest+tamper, K=256:
SOUND_QUERIES=81 SOUND_MASK_DEG=192 ECDSA_QUERIES=81 ECDSA_MASK_DEG=192 ECDSA_K=256 \
  cargo +nightly test --release -p deep_ali \
  --features sha3-256,mldsa-44,parallel --no-default-features \
  ecdsa_p256_sound::tests::ecdsa_sound_measure -- --ignored --exact --nocapture
```

Test paths: `rsa2048_sound::sound_measure::rsa_sound_measure`,
`ed25519_verify_air::tests::ed25519_sound_measure`,
`ecdsa_p256_sound::tests::ecdsa_sound_measure`,
`ml_dsa_composite_sound::tests::ml_dsa_composite_joint`.

## 5. Bring results back

```bash
# on the Mac
rsync -az -e "ssh -i $KEY" \
  "$BOX:~/stark-stir-swarm/scripts/aws-bench/results/sound-all.csv" \
  "/Volumes/SAHexternal 1/Documents/stark-stir-swarm/scripts/aws-bench/results/"
```

---
Notes:
- ML-DSA here is the 4-sub-AIR composite (COEFF chain + TRANSCRIPT) proved
  jointly; the full 8-sub-AIR composite (adds V17 A/B + INTT + V17-C +
  reshape bridges) is the same `prove_joint` pattern — wire it in and the
  harness picks it up unchanged.
- FIPS SHA3-256 (Fp6) throughout; the NIST PQ level is carried by the
  query schedule, not by swapping the hash.
