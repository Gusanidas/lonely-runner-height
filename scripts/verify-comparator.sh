#!/usr/bin/env bash
# Full check: run `lake comparator` on comparator.json together with the two
# independent kernels that ship in the Lean toolchain (NanoDa and con-ron).
# This local check uses toolchain binaries. Palomar pins its own checkers.
# It needs elan, python3 and, for the sandbox,
# bwrap (Linux only; Debian/Ubuntu: apt install bubblewrap).
#
#   scripts/verify-comparator.sh               Linux, sandboxed, as Palomar
#   scripts/verify-comparator.sh --no-sandbox  macOS, or Linux without bwrap
#
# Without the sandbox the comparison and the kernel checks are the same, but
# the project's own build code runs unconfined, so the result is evidence only
# for someone who already trusts this repository.
set -euo pipefail
cd "$(dirname "$0")/.."

sandbox=()
use_cache=0
for arg in "$@"; do
  case "$arg" in
    --no-sandbox) sandbox=(--inadvisably-no-sandbox) ;;
    --use-existing-cache) use_cache=1 ;;
    *) echo "unknown option: $arg" >&2; exit 2 ;;
  esac
done
if [ "${#sandbox[@]}" = 0 ] && ! command -v bwrap >/dev/null 2>&1; then
  echo "error: the sandbox needs bwrap (Linux); pass --no-sandbox to run without it" >&2
  exit 1
fi

bin="$(lean --print-prefix)/bin"
for kernel in nanoda_bin con-ron; do
  [ -x "$bin/$kernel" ] || { echo "error: $bin/$kernel not found" >&2; exit 1; }
done

# comparator.json as committed names no kernels (Palomar adds them itself).
# The copy used here adds the toolchain's own.
config="$(mktemp)"
trap 'rm -f "$config"' EXIT
python3 - "$bin" > "$config" <<'PY'
import json
import sys

config = json.load(open("comparator.json", encoding="utf-8"))
config["external_kernels"] = {
    "nanoda": [sys.argv[1] + "/nanoda_bin"],
    "con-ron": [sys.argv[1] + "/con-ron"],
}
json.dump(config, sys.stdout, indent=2)
PY

if [ "$use_cache" = 0 ]; then
  lake exe cache get
fi
lake comparator --config "$config" ${sandbox[@]+"${sandbox[@]}"}
