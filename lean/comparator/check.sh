#!/bin/bash
# check.sh LIBRARY [altered]: the Comparator of Lean in its sandbox, on a machine of GitHub. It builds the statement and the proof.
# With "altered" it changes a statement first, and then the good answer is that Comparator rejects it.
set -eo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
command -v bwrap > /dev/null || sudo apt-get install -y -qq bubblewrap > /dev/null
sudo sysctl -qw kernel.apparmor_restrict_unprivileged_userns=0  # the sandbox needs it in Ubuntu 24.04
if [ ! -e /swap-check ]; then  # the last kernel needs more memory than the machine has for the largest proofs
  sudo fallocate -l 24G /swap-check && sudo chmod 600 /swap-check && sudo mkswap /swap-check > /dev/null && sudo swapon /swap-check
fi
lake exe cache get $(python3 comparator/affected.py --mathlib "$1")  # only the part of Mathlib that it imports
if [ "$2" = altered ]; then
  sed -i 's/ = 2 ^ (Fintype.card V - U.card)/ = 3 ^ (Fintype.card V - U.card)/' "Challenge/$1.lean"
  ! git diff --quiet -- "Challenge/$1.lean"
  if lake comparator --paranoid --config "comparator/$1.json" 2>&1 | tee altered.txt; then echo "The altered copy was accepted."; exit 1; fi
  grep "statement do not match" altered.txt  # rejected, and for this reason
  exit 0
fi
start=$(date +%s)
lake comparator --paranoid --config "comparator/$1.json"  # also with the independent kernels that come with Lean
echo "COMPARATOR_SECONDS=$(( $(date +%s) - start ))"
