#!/bin/sh
# Run from a checkout with Python 3.9+ and the repository's Lean toolchain.
set -eu
cd "$(dirname "$0")"
release=$(pwd)
mode=${1:-all}
case "$mode" in
  all|sixth|python) ;;
  *) echo "Usage: $0 [all|sixth|python]" >&2; exit 2 ;;
esac

# Cross-check the integer certificate, including its Lean transcription.
work=$(mktemp -d "${TMPDIR:-/tmp}/erdos410.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
python3 checks/check_smallcap.py
python3 checks/export_smallcap.py > "$work/SmallcapData.lean"
cmp formal/SmallcapData.lean "$work/SmallcapData.lean"
echo 'The generated table matches SmallcapData.lean.'

if [ "$mode" != sixth ]; then
  for script in verify check_pairing check_audit check_chains; do
    python3 "checks/$script.py"
  done
fi
if [ "$mode" = python ]; then exit 0; fi

# Build the existing project first. Only the temporary directory receives
# the new .olean files, so a previous successful run cannot mask a missing file.
cd ../../lean
lake build
lake env sh -eu -c '
  cd "$1/formal"
  export LEAN_PATH="$2:$LEAN_PATH"
  lean --version
  for mod in Smallcap Deterministic SmallcapVerify SmallcapData Sixth; do
    echo "Checking $mod"
    lean -s65536 -o "$2/$mod.olean" "$mod.lean"
  done
  if [ "$3" = sixth ]; then exit 0; fi
  for mod in Synchronization SigmaReturn Selection Projection PolynomialShift \
             Phases Parity BlockGrowth SlowPrefixes Maximal Potentials ParitySystem; do
    echo "Checking $mod"
    lean -s65536 -o "$2/$mod.olean" "$mod.lean"
  done
' sh "$release" "$work" "$mode"
echo "Checks passed ($mode)."
