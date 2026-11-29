#!/usr/bin/env bash
# ECDSA-P256 SOUND verify AIR (DEEP-ALI trace-binding + masking/blinder ZK).
#
# Measures the sound re-build of the K=256 ECDSA-P256 double-scalar-mult
# + affine-x verification circuit (crate deep_ali, test
# ecdsa_p256_sound::ecdsa_sound_measure) at Levels 1/3/5 for Table 5.4.
#
# Width-dominated (~196k columns): a single coset LDE at K=256 is ~12 GiB,
# peak RSS ~40-50 GiB.  Intended for a large-RAM box (Graviton4
# r8g.4xlarge, 128 GiB) -- NOT a 16 GB laptop.  On Graviton, -C
# target-cpu=native selects NEON; the proof system's hash is FIPS SHA3-256
# (Fp6 extension), so the NIST post-quantum security target is carried by
# the query schedule, not by swapping in a non-FIPS hash.
#
# Levels (thesis ch.5, r/mask_deg):  L1 = 55/128   L3 = 81/192   L5 = 108/256
#   (r = 55/81/108  ->  ~130/193/259-bit soundness, SHA3-256.)
#
# Override the step count with ECDSA_K (default 256); e.g. ECDSA_K=64 for a
# fast ~10-12 GiB validation run on a smaller box.

set -euo pipefail
cd "$(dirname "$0")"
SCRIPT_DIR="$(pwd)"
# shellcheck source=./_lib.sh
source "$SCRIPT_DIR/_lib.sh"

csv_init "ecdsa-sound"

K="${ECDSA_K:-256}"
FEATURES="sha3-256,mldsa-44,parallel"
TEST="ecdsa_p256_sound::tests::ecdsa_sound_measure"

export RUSTFLAGS="${RUSTFLAGS:-"-C target-cpu=native"}"
# Sound-size re-verify overflows rayon worker stacks without a large
# per-thread stack (see feedback_rust_min_stack_sound_reverify).
export RUST_MIN_STACK="${RUST_MIN_STACK:-8589934592}"

cd "$REPO_ROOT"

# ── Build the test binary once (release), then run it directly so the
#    measured peak RSS is the prover's, not the compiler's. ─────────────
echo "[ecdsa-sound] building test binary (release, $FEATURES)..."
cargo test --release -p deep_ali --features "$FEATURES" --no-default-features \
    --no-run 2>&1 | tee "$RESULTS_DIR/ecdsa-sound.build.log"

# Locate the freshest deep_ali test binary.
TGT="${CARGO_TARGET_DIR:-$REPO_ROOT/target}"
    BIN="$(find "$TGT/release/deps" -maxdepth 1 -type f -name 'deep_ali-*' \
        ! -name '*.d' -perm -u+x -print0 | xargs -0 ls -t 2>/dev/null | head -1)"
if [ -z "${BIN:-}" ] || [ ! -x "$BIN" ]; then
    echo "[ecdsa-sound] ERROR: could not locate deep_ali test binary" >&2
    exit 1
fi
echo "[ecdsa-sound] test binary: $BIN"

# gnu-time for peak RSS (Linux: /usr/bin/time -v; macOS: gtime).
TIME_BIN=""
if command -v /usr/bin/time >/dev/null 2>&1 && /usr/bin/time -v true >/dev/null 2>&1; then
    TIME_BIN="/usr/bin/time -v"
elif command -v gtime >/dev/null 2>&1; then
    TIME_BIN="gtime -v"
fi

run_level() {
    local level="$1" r="$2" mask="$3"
    local log="$RESULTS_DIR/ecdsa-sound.${level}.K${K}.log"
    echo
    echo "=== [ecdsa-sound] $level : K=$K r=$r mask_deg=$mask ==="
    ECDSA_K="$K" ECDSA_QUERIES="$r" ECDSA_MASK_DEG="$mask" \
        $TIME_BIN "$BIN" "$TEST" --ignored --exact --nocapture 2>&1 | tee "$log"

    # Parse the test's own print lines.
    #   "ECDSA-P256 sound AIR [L1]: k=256 width=196195 height=512 blowup=16 r=55 deg_bound=2048 constraints=..."
    #   "HONEST: verify=true proof=NNN.NNN MiB prove=NN.Ns verify=N.NNs"
    #   "TAMPERED (r_a_proj.x): verify=false"
    local height blowup proof_mib prove_s verify_s honest tamper peak_kib peak_mib
    height=$(grep -oE "height=[0-9]+" "$log" | head -1 | cut -d= -f2)
    blowup=$(grep -oE "blowup=[0-9]+" "$log" | head -1 | cut -d= -f2)
    proof_mib=$(grep -oE "proof=[0-9.]+ MiB" "$log" | head -1 | grep -oE "[0-9.]+")
    prove_s=$(grep -oE "prove=[0-9.]+s" "$log" | head -1 | grep -oE "[0-9.]+")
    verify_s=$(grep -oE "verify=[0-9.]+s" "$log" | tail -1 | grep -oE "[0-9.]+")
    honest=$(grep -oE "HONEST: verify=(true|false)" "$log" | head -1 | cut -d= -f2)
    tamper=$(grep -oE "TAMPERED .*verify=(true|false)" "$log" | head -1 | grep -oE "(true|false)$")

    peak_kib=$(grep -iE "Maximum resident set size" "$log" | grep -oE "[0-9]+" | tail -1)
    peak_mib=$(awk -v k="${peak_kib:-0}" 'BEGIN { printf "%.0f", k/1024 }')

    local proof_kib prove_ms verify_ms
    proof_kib=$(awk -v m="${proof_mib:-0}" 'BEGIN { printf "%.0f", m*1024 }')
    prove_ms=$(awk -v s="${prove_s:-0}" 'BEGIN { printf "%.0f", s*1000 }')
    verify_ms=$(awk -v s="${verify_s:-0}" 'BEGIN { printf "%.0f", s*1000 }')

    echo "[ecdsa-sound] $level: honest=$honest tamper_rejected=$tamper proof=${proof_mib}MiB prove=${prove_s}s verify=${verify_s}s peakRSS=${peak_mib}MiB"
    if [ "$honest" != "true" ] || [ "$tamper" != "false" ]; then
        echo "[ecdsa-sound] WARNING: $level soundness check FAILED (honest=$honest tamper=$tamper)" >&2
    fi

    # CSV_HEADER: air,level,ext_field,hash,r,n_trace,blowup,prove_ms,verify_ms,proof_kib,peak_rss_mib,run_idx,ldt
    csv_append "ecdsa-sound" \
      "ecdsa-p256-sound,$level,Fp6,SHA3-256,$r,${height:-0},${blowup:-0},${prove_ms},${verify_ms},${proof_kib},${peak_mib},$RUN_IDX,stir"
}

run_level L1 55  128
run_level L3 81  192
run_level L5 108 256

echo
echo "[ecdsa-sound] done; appended to results/ecdsa-sound.csv"
column -s, -t "$RESULTS_DIR/ecdsa-sound.csv" 2>/dev/null || cat "$RESULTS_DIR/ecdsa-sound.csv"
