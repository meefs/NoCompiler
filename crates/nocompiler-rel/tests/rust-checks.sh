#!/usr/bin/env bash
# Parallel nocompiler-rel checks (typed-hints also runs Lean):
#   cargo fmt --all --check, cargo clippy --workspace --all-targets -- -D warnings (CI's commands),
#   cargo test -p nocompiler-rel, and the suites fiat.sh, tflm.sh, relcert.sh, typed-hints.sh.
#
#   crates/nocompiler-rel/tests/rust-checks.sh [LOGDIR]
#
# Each check runs under a wall-clock budget (RUST_CHECKS_SECS, default 600 s; the suites also keep
# their own per-case and per-suite budgets) and writes LOGDIR/NAME.log (default: a temporary
# directory, kept when something fails). Prints one line per check as it ends, then a summary;
# exit 1 if any check failed. Additional Lean modes (FIAT_LEAN=1, TFLM_LEAN=1) and `--prove` runs are
# not here: run those one at a time.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
T=$(dirname "$0")
LOG=${1:-$(mktemp -d)}
mkdir -p "$LOG"
BUDGET=${RUST_CHECKS_SECS:-600}
cd "$ROOT" || exit 2
# build the release binary once, so the suites do not race to build it
cargo build --release -q -p nocompiler-rel || exit 2
echo "solvers: $("$ROOT/target/release/nocompiler-rel" dev solvers)  logs: $LOG"

declare -A CMD=(
  [fmt]="cargo fmt --all --check"
  [clippy]="cargo clippy --workspace --all-targets -- -D warnings"
  [test]="cargo test --release -p nocompiler-rel --no-fail-fast"
  [fiat]="bash $T/fiat.sh"
  [tflm]="bash $T/tflm.sh"
  [relcert]="bash $T/relcert.sh"
  [typedhints]="bash $T/typed-hints.sh"
)
start=$SECONDS
declare -A PID
for name in fmt clippy test fiat tflm relcert typedhints; do
  ( t0=$SECONDS
    timeout "$BUDGET" bash -c "${CMD[$name]}" > "$LOG/$name.log" 2>&1
    rc=$?
    echo "$rc $((SECONDS - t0))" > "$LOG/$name.rc" ) &
  PID[$name]=$!
done
fail=0
for name in fmt clippy test fiat tflm relcert typedhints; do
  wait "${PID[$name]}"
  read -r rc secs < "$LOG/$name.rc"
  case $rc in
    0) st=ok ;;
    124) st="FAIL (over ${BUDGET}s)"; fail=1 ;;
    *) st="FAIL (exit $rc)"; fail=1 ;;
  esac
  printf '%-8s %-22s %4ss  %s\n' "$name" "$st" "$secs" \
    "$(grep -E 'test result|^(fiat|tflm|relcert|typed-hints):|^FAIL|^error|^warning' "$LOG/$name.log" | tail -1 | cut -c1-90)"
done
echo "rust-checks: $([ $fail = 0 ] && echo ok || echo FAILED) in $((SECONDS - start))s"
[ $fail = 0 ] && [ -z "${1:-}" ] && rm -rf "$LOG"
exit $fail
