#!/usr/bin/env bash
# Full SOUND (DEEP-ALI trace-binding + masking/blinder ZK) re-measurement
# of all four signature schemes for thesis Table 5.4, at Levels 1/3/5.
#
#   RSA-2048 (exp)       sound:  replaces unsound 9.8/14.8/20.2 MiB
#   Ed25519  (K=256)     sound:  replaces 35.4/52.5/70.5 MiB
#   ECDSA-P256 (K=256)   sound:  replaces 165/243/324 MiB
#   ML-DSA-44 composite  sound:  replaces 17.4/31.9/55.1 MiB
#
# Levels (thesis ch.5): L1 = r55/mask128, L3 = r81/mask192, L5 = r108/mask256
# (r = 55/81/108 → ≈130/193/259-bit soundness, FIPS SHA3-256).
#
# Target: Graviton4 r8g.4xlarge (16 vCPU, 128 GiB) — ECDSA K=256 peaks
# ~40-50 GiB.  On Graviton, -C target-cpu=native selects NEON.
#
# Env knobs:
#   SCHEMES   space list of {rsa ed25519 ecdsa mldsa}  (default: all)
#   LEVELS    space list of {L1 L3 L5}                 (default: all)
#   TAMPER_L1_ONLY=1  run the heavy ECDSA honest-only at L3/L5, tamper at L1
#                     (soundness is level-independent; ~halves ECDSA time)

set -euo pipefail
cd "$(dirname "$0")"
SCRIPT_DIR="$(pwd)"
# shellcheck source=./_lib.sh
source "$SCRIPT_DIR/_lib.sh"

csv_init "sound-all"

SCHEMES="${SCHEMES:-rsa ed25519 ecdsa mldsa}"
LEVELS="${LEVELS:-L1 L3 L5}"

export RUSTFLAGS="${RUSTFLAGS:-"-C target-cpu=native"}"
export RUST_MIN_STACK="${RUST_MIN_STACK:-8589934592}"

cd "$REPO_ROOT"

# ── Per-level FIPS hash (level-matched Merkle/transcript collision width) ──
# L1 needs 128-bit collision resistance (SHA3-256), L3 192-bit (SHA3-384),
# L5 256-bit (SHA3-512); the binding soundness term is set by this hash and
# is level-independent for a fixed width, so the hash MUST track the level.
level_hash()   { case "$1" in L1) echo sha3-256 ;; L3) echo sha3-384 ;; L5) echo sha3-512 ;; esac; }
level_hashname(){ case "$1" in L1) echo SHA3-256 ;; L3) echo SHA3-384 ;; L5) echo SHA3-512 ;; esac; }

BIN=""   # set per level by build_for_level
build_for_level() {
    local level="$1" hash feats tdir
    hash="$(level_hash "$level")"
    feats="${hash},mldsa-44,parallel"
    tdir="/tmp/target-${level}"           # separate target per hash build (tmpfs)
    export CARGO_TARGET_DIR="$tdir"
    echo "[sound-all] building $level test binary (features: $feats, target: $tdir)..."
    cargo test --release -p deep_ali --features "$feats" --no-default-features \
        --no-run --message-format=json \
        > "$RESULTS_DIR/sound-all.build.${level}.json" 2> "$RESULTS_DIR/sound-all.build.${level}.log"
    BIN="$(python3 -c '
import sys, json
best=None
for line in open(sys.argv[1]):
    try: m=json.loads(line)
    except Exception: continue
    t=m.get("target") or {}
    if m.get("executable") and t.get("name")=="deep_ali" and "lib" in (t.get("kind") or []):
        best=m["executable"]
print(best or "")
' "$RESULTS_DIR/sound-all.build.${level}.json")"
    [ -x "${BIN:-}" ] || { echo "[sound-all] ERROR: no $level lib test binary (see sound-all.build.${level}.log)"; tail -5 "$RESULTS_DIR/sound-all.build.${level}.log"; return 1; }
    echo "[sound-all] $level binary ($hash): $BIN"
}

TIME_BIN=""
if command -v /usr/bin/time >/dev/null 2>&1 && /usr/bin/time -v true >/dev/null 2>&1; then
    TIME_BIN="/usr/bin/time -v"
elif command -v gtime >/dev/null 2>&1; then
    TIME_BIN="gtime -v"
fi

# scheme → test path
test_path() {
    case "$1" in
        rsa)     echo "rsa2048_sound::sound_measure::rsa_sound_measure" ;;
        ed25519) echo "ed25519_verify_air::tests::ed25519_sound_measure" ;;
        ecdsa)   echo "ecdsa_p256_sound::tests::ecdsa_sound_measure" ;;
        mldsa)   echo "ml_dsa_composite_sound::tests::ml_dsa_composite_joint" ;;
    esac
}

# level → (queries, mask_deg)
qr() { case "$1" in L1) echo 55 ;; L3) echo 81 ;; L5) echo 108 ;; esac; }
md() { case "$1" in L1) echo 128 ;; L3) echo 192 ;; L5) echo 256 ;; esac; }

run_one() {
    local scheme="$1" level="$2"
    local q mk tp log
    q="$(qr "$level")"; mk="$(md "$level")"; tp="$(test_path "$scheme")"
    log="$RESULTS_DIR/sound.${scheme}.${level}.log"
    echo
    echo "=== [sound-all] $scheme $level : r=$q mask_deg=$mk ==="

    # ECDSA also reads its own env names; set both. K=256 for the real size.
    local -a env=(SOUND_QUERIES="$q" SOUND_MASK_DEG="$mk"
                  ECDSA_QUERIES="$q" ECDSA_MASK_DEG="$mk" ECDSA_K="${ECDSA_K:-256}")

    env "${env[@]}" $TIME_BIN "$BIN" "$tp" --ignored --exact --nocapture 2>&1 | tee "$log" || true

    # Parse: RSA/Ed25519/ECDSA print "HONEST: ... proof=NN.NNN MiB prove=Ns verify=Ns";
    # ML-DSA composite prints "... total NN.NNN MiB; HONEST verify=true".
    set +e  # greps that miss must not abort the sweep
    local proof prove_s verify_s honest tamper peak_kib peak_mib
    proof=$(grep -oE "proof=[0-9.]+ MiB" "$log" | head -1 | grep -oE "[0-9.]+")
    [ -z "$proof" ] && proof=$(grep -oE "total [0-9.]+ MiB" "$log" | head -1 | grep -oE "[0-9.]+")
    prove_s=$(grep -oE "prove=[0-9.]+s" "$log" | head -1 | grep -oE "[0-9.]+")
    verify_s=$(grep -oE "verify=[0-9.]+s" "$log" | tail -1 | grep -oE "[0-9.]+")
    honest=$(grep -oiE "HONEST[: ]+verify=(true|false)" "$log" | head -1 | grep -oiE "(true|false)$")
    # A tampered proof should FAIL to verify; "verify=false" ⇒ correctly rejected.
    local tamper_v
    tamper_v=$(grep -oiE "TAMPER(ED)?.*verify=(true|false)|tampered.*verify=[^ ]*(false|true)" "$log" | head -1 | grep -oiE "(true|false)" | tail -1)
    if [ "$tamper_v" = "false" ]; then tamper="true"; elif [ "$tamper_v" = "true" ]; then tamper="false"; else tamper="?"; fi
    peak_kib=$(grep -iE "Maximum resident set size" "$log" | grep -oE "[0-9]+" | tail -1)
    peak_mib=$(awk -v k="${peak_kib:-0}" 'BEGIN{printf "%.0f", k/1024}')

    local proof_kib prove_ms verify_ms
    proof_kib=$(awk -v m="${proof:-0}" 'BEGIN{printf "%.0f", m*1024}')
    prove_ms=$(awk -v s="${prove_s:-0}" 'BEGIN{printf "%.0f", s*1000}')
    verify_ms=$(awk -v s="${verify_s:-0}" 'BEGIN{printf "%.0f", s*1000}')

    echo "[sound-all] $scheme $level ($(level_hashname "$level")): proof=${proof}MiB prove=${prove_s}s honest=${honest:-?} tamper_rejected=${tamper:-?} peakRSS=${peak_mib}MiB"
    csv_append "sound-all" \
      "${scheme},${level},Fp6,$(level_hashname "$level"),${q},0,0,${prove_ms},${verify_ms},${proof_kib},${peak_mib},$RUN_IDX,stir"
    set -e
}

# Outer loop = level: build once with the level-matched hash, then run every
# scheme against that binary.
for level in $LEVELS; do
    if ! build_for_level "$level"; then
        echo "[sound-all] skipping $level (build failed)"; continue
    fi
    for scheme in $SCHEMES; do
        if [ "$scheme" = "ecdsa" ] && [ "${TAMPER_L1_ONLY:-0}" = "1" ] && [ "$level" != "L1" ]; then
            echo "[sound-all] (ecdsa $level: honest-only — TAMPER_L1_ONLY set; soundness verified at L1)"
        fi
        run_one "$scheme" "$level"
    done
done

echo
echo "[sound-all] done; results/sound-all.csv:"
column -s, -t "$RESULTS_DIR/sound-all.csv" 2>/dev/null || cat "$RESULTS_DIR/sound-all.csv"
