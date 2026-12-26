#!/bin/bash
# check.sh LIBRARY: Comparator with its sandbox, on a machine of GitHub. It builds the statement and the proof itself.
set -eo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export COMPARATOR_LANDRUN=$RUNNER_TEMP/bin/landrun
export COMPARATOR_LEAN4EXPORT=$RUNNER_TEMP/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export
lake exe cache get $(python3 comparator/affected.py --mathlib "$1")  # only the part of Mathlib that it imports
start=$(date +%s)
lake env "$RUNNER_TEMP/comparator/.lake/build/bin/comparator" "comparator/$1.json" | tee out.txt
grep -q "Your solution is okay!" out.txt
echo "COMPARATOR_SECONDS=$(( $(date +%s) - start ))"
