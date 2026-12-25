#!/bin/bash
# run_comparators.sh [NAME...]
# Run leanprover/comparator (Lean kernel replay and nanoda) on each pair named by comparator/NAME.json, here and in plane/.
# Without NAME, all of them. Each package is built first. The tools are found through COMPARATOR_BIN, COMPARATOR_LANDRUN,
# COMPARATOR_LEAN4EXPORT and COMPARATOR_NANODA. Exit 0 only if every pair is accepted by the comparator and both kernels.
set -u
A=$(cd "$(dirname "$0")" && pwd)
: "${COMPARATOR_BIN:=$HOME/tools/comparator/.lake/build/bin/comparator}"
: "${COMPARATOR_LANDRUN:=$HOME/tools/bin/landrun}"
: "${COMPARATOR_LEAN4EXPORT:=$HOME/tools/lean4export/.lake/build/bin/lean4export}"
: "${COMPARATOR_NANODA:=$HOME/tools/nanoda_lib/target/release/nanoda_bin}"
export COMPARATOR_LANDRUN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA
for t in "$COMPARATOR_BIN" "$COMPARATOR_LANDRUN" "$COMPARATOR_LEAN4EXPORT" "$COMPARATOR_NANODA"; do
  [ -x "$t" ] || { echo "missing executable: $t"; exit 2; }
done
# `../lean` turns on Lake's artifact cache, and the comparator builds in a sandbox that can write only to the package's
# `.lake`. So both builds run with `HOME` inside `.lake`, with the toolchain's own `lake`, and share one cache there.
bad=0; found=0
for c in "$A"/comparator/*.json "$A"/plane/comparator/*.json; do
  [ -f "$c" ] || continue
  n=$(basename "$c" .json); [ $# = 0 ] || [[ " $* " == *" $n "* ]] || continue
  found=$((found + 1)); d=$(dirname "$(dirname "$c")"); log="$d/.lake/comparator-logs/$n.log"; mkdir -p "$(dirname "$log")"; t0=$(date +%s)
  mods=$(python3 -I -c 'import json,sys; c=json.load(open(sys.argv[1])); print(c["challenge_module"], c["solution_module"])' "$c")
  tc=$(cd "$d" && lean --print-prefix) || { echo "$n: no Lean toolchain"; exit 2; }; mkdir -p "$d/.lake/home"
  (cd "$d" && unset ELAN_HOME ELAN_TOOLCHAIN XDG_CACHE_HOME LAKE_CACHE_DIR && export HOME="$d/.lake/home" PATH="$tc/bin:$PATH" \
     && lake build $(printf '+%s ' $mods) && lake env "$COMPARATOR_BIN" "comparator/$n.json") < /dev/null > "$log" 2>&1; rc=$?
  dt=$(( $(date +%s) - t0 ))
  if [ $rc = 0 ] && grep -Fxq 'Your solution is okay!' "$log" && grep -q 'nanoda kernel accepts the solution' "$log" \
     && grep -q 'Lean default kernel accepts the solution' "$log"; then
    echo "$n: OK (${dt} s)"
  else
    echo "$n: FAILED rc=$rc (${dt} s), log $log"; tail -5 "$log"; bad=1
  fi
done
[ $found -gt 0 ] || { echo "no comparator settings matched"; exit 2; }
exit $bad
