# ECDSA-P256 sound re-measurement (K=256, L1/L3/L5) — AWS run

Measures the **sound** (DEEP-ALI trace-binding + masking/blinder ZK) rebuild
of the ECDSA-P256 verification circuit for Table 5.4, replacing the old
per-query-recheck (unsound) numbers `165 / 243 / 324` MiB.

The circuit is the K=256 double-scalar-mult `R = u1·G + u2·Q` plus the
inverse-free affine-x check. It is **width-dominated** (~196,193 columns):
one coset LDE at K=256 ≈ **12 GiB**, peak RSS ≈ **40–50 GiB**. Run it on a
large-RAM box — **Graviton4 `r8g.4xlarge` (16 vCPU, 128 GiB)** — not a laptop.

The proof system's hash is **FIPS SHA3-256** (Fp6 extension); the
post-quantum NIST level is carried by the query schedule, not by changing
the hash. Levels: `r = 55 / 81 / 108` → ≈130/193/259-bit soundness
(`mask_deg = 128 / 192 / 256`).

## 1. Ship the repo to the box (no git on the box → rsync)

The box IP changes on each restart — use the current one.

```bash
# on the Mac
BOX=ec2-user@<CURRENT_BOX_IP>
KEY=/Volumes/SAHexternal/.ssh/<key>.pem        # e.g. starkmlwe.pem

rsync -az --delete \
  --exclude target --exclude .git \
  -e "ssh -i $KEY" \
  "/Volumes/SAHexternal 1/Documents/stark-stir-swarm/" \
  "$BOX:~/stark-stir-swarm/"
```

## 2. One-time setup on the box

```bash
ssh -i $KEY $BOX
cd ~/stark-stir-swarm/scripts/aws-bench
./setup.sh          # rustup + build deps; installs gnu-time for peak RSS
# nightly toolchain is required for the deep_ali test build:
rustup toolchain install nightly
```

## 3. Run the three levels

```bash
cd ~/stark-stir-swarm/scripts/aws-bench
# default K=256; override with ECDSA_K for a smaller smoke run first.
CARGO=+nightly ./bench-ecdsa-sound.sh           # if the script needs the nightly channel, see note
```

> **Note on toolchain.** `bench-ecdsa-sound.sh` runs
> `cargo test --release …`. The deep_ali test build currently requires
> **nightly** (edition/features). If your default toolchain is stable,
> prefix the two cargo invocations in the script with `+nightly`, or set
> `rustup default nightly` for the session.

**Fast validation first (recommended):** confirm the end-to-end sound path
on the box before the full K=256 burn:

```bash
ECDSA_K=64 ./bench-ecdsa-sound.sh      # ~3 GiB LDE, minutes, same code path
```

## 4. What it emits

Per level it prints and CSV-appends (`results/ecdsa-sound.csv`):

```
air,level,ext_field,hash,r,n_trace,blowup,prove_ms,verify_ms,proof_kib,peak_rss_mib,run_idx,ldt
ecdsa-p256-sound,L1,Fp6,SHA3-256,55,512,16,...,...,...,...,1,stir
ecdsa-p256-sound,L3,Fp6,SHA3-256,81,512,16,...
ecdsa-p256-sound,L5,Fp6,SHA3-256,108,512,16,...
```

and, per level, a soundness line:

```
[ecdsa-sound] L1: honest=true tamper_rejected=false proof=... prove=... verify=... peakRSS=...
```

**Acceptance gates (must hold for every level):**
- `honest=true` — the honest trace verifies.
- `tamper_rejected=false` — a tampered interior cell (`r_a_proj.x`) is
  rejected (the sound binding the old prover lacked).

The three `proof` numbers are the new Table 5.4 ECDSA-P256 L1/L3/L5 sizes.

## 5. Bring results back

```bash
# on the Mac
rsync -az -e "ssh -i $KEY" \
  "$BOX:~/stark-stir-swarm/scripts/aws-bench/results/ecdsa-sound.csv" \
  "/Volumes/SAHexternal 1/Documents/stark-stir-swarm/scripts/aws-bench/results/"
```

---
Harness: `scripts/aws-bench/bench-ecdsa-sound.sh`
Test:    `deep_ali` → `ecdsa_p256_sound::tests::ecdsa_sound_measure`
Params:  env `ECDSA_K` / `ECDSA_QUERIES` / `ECDSA_MASK_DEG`
