#!/bin/bash
# prepare.sh: Lean, with its Comparator, and the packages, on a machine of GitHub that keeps them for the others.
set -eo pipefail
cd "$(dirname "$0")/../.."  # the root of the repository
export PATH="$HOME/.elan/bin:$PATH"
curl --retry 8 --retry-all-errors -sSfL https://raw.githubusercontent.com/leanprover/elan/36ddaff586712bd1b667caf5ee2a55137eb5a89a/elan-init.sh | sh -s -- -y --default-toolchain none
lake build @mathlib/cache  # the program that downloads Mathlib already built
# From here on nothing makes programs: without the static libraries and the index for editors it travels faster.
cd "$(lean --print-prefix)"
find . -name '*.a' -delete; find . -name '*.ilean' -delete
