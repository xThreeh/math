#!/bin/bash
# check.sh LIBRARY [VERSION]: the Comparator of Lean in its sandbox, on a machine of GitHub. It builds the statement and the proof.
# If VERSION starts with "altered" it changes the statement first, and then the good answer is that Comparator rejects it.
set -eo pipefail
cd "$(dirname "$0")/../.."  # the root of the repository, where lakefile.toml is
export PATH="$HOME/.elan/bin:$PATH"
command -v bwrap > /dev/null || sudo apt-get install -y -qq bubblewrap > /dev/null
sudo sysctl -qw kernel.apparmor_restrict_unprivileged_userns=0  # the sandbox needs it in Ubuntu 24.04
if [ ! -e /swap-check ]; then  # the last kernel needs more memory than the machine has for the largest proofs
  sudo fallocate -l 24G /swap-check && sudo chmod 600 /swap-check && sudo mkswap /swap-check > /dev/null && sudo swapon /swap-check
fi
config=$(python3 lean/comparator/affected.py --config "$1")  # in the folder of its paper
lake exe cache get $(python3 lean/comparator/affected.py --mathlib "$1")  # only the part of Mathlib that it imports
if [[ "$2" = altered* ]]; then
  python3 lean/comparator/affected.py --alter "$1"
  if git diff --quiet -- "$(python3 lean/comparator/affected.py --challenge "$1")"; then echo "The copy is not altered."; exit 1; fi
  if lake comparator --config "$config" 2>&1 | tee altered.txt; then echo "The altered copy was accepted."; exit 1; fi
  grep -E "do(es)? not match" altered.txt  # rejected because the statement or a definition in it is not the same
  exit 0
fi
start=$(date +%s)
if [ "$GITHUB_EVENT_NAME" = schedule ] || [ "$GITHUB_EVENT_NAME" = workflow_dispatch ]; then
  lake comparator --paranoid --config "$config"  # once a month or by hand: the six checkers that come with Lean
else  # for a change: the kernel of Lean and the two that share the least with it, both written in Rust
  bin="$(lake env lean --print-prefix)/bin"
  python3 - "$config" "$bin" > check.json << 'EOF'
import json, sys
c = json.load(open(sys.argv[1], encoding="utf-8"))
c["external_kernels"] = {"nanoda": [sys.argv[2] + "/nanoda_bin"], "con-ron": [sys.argv[2] + "/con-ron"]}
print(json.dumps(c))
EOF
  lake comparator --config check.json 2>&1 | tee check.txt
  for k in "nanoda kernel" "con-ron kernel" "Lean default kernel"; do grep "^$k accepts the solution" check.txt; done
fi
echo "COMPARATOR_SECONDS=$(( $(date +%s) - start ))"
