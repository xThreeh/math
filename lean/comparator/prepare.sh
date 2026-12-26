#!/bin/bash
# prepare.sh: Lean, Comparator, lean4export, the sandbox and the packages, on a machine of GitHub that keeps them for the others.
set -eo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
curl --retry 8 --retry-all-errors -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
git clone -q --depth 1 --branch v4.33.0 https://github.com/leanprover/comparator "$RUNNER_TEMP/comparator"
cp lean-toolchain "$RUNNER_TEMP/comparator/"  # it reads the compiled files, so it needs the same Lean
(cd "$RUNNER_TEMP/comparator" && lake build comparator lean4export)
GOBIN="$RUNNER_TEMP/bin" go install github.com/zouuup/landrun/cmd/landrun@latest
bash comparator/packages.sh  # without their history
lake build @mathlib/cache  # the program that downloads Mathlib
du -sm ~/.elan "$RUNNER_TEMP/comparator" .lake/packages/* .lake/packages/mathlib/.git .lake/packages/mathlib/.lake
# From here on nothing makes programs: without the linker, the static libraries and the index for editors it travels faster.
cd "$(lean --print-prefix)"
find . -name '*.a' -delete; find . -name '*.ilean' -delete
rm -rf bin/{clang,ld.lld,llvm-ar,leanc} lib/clang lib/glibc lib/libc include/clang src
for f in $(find lib -name 'libLLVM*' -o -name 'libclang*'); do ldd bin/lean bin/lake lib/lean/*.so | grep -q "${f##*/}" || rm "$f"; done
du -sm . ; find . -type f -size +20M -printf '%s %P\n' | sort -rn | head -20
