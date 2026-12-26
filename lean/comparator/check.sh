#!/bin/bash
# check.sh LIBRARY: the Comparator of Lean in its sandbox, on a machine of GitHub. It builds the statement and the proof.
set -eo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
command -v bwrap > /dev/null || sudo apt-get install -y -qq bubblewrap > /dev/null
sudo sysctl -qw kernel.apparmor_restrict_unprivileged_userns=0  # the sandbox needs it in Ubuntu 24.04
lake exe cache get $(python3 comparator/affected.py --mathlib "$1")  # only the part of Mathlib that it imports
start=$(date +%s)
lake comparator --paranoid --config "comparator/$1.json"  # also with the independent kernels that come with Lean
echo "COMPARATOR_SECONDS=$(( $(date +%s) - start ))"
