#!/bin/bash
# build.sh: compiles ../lean/DetlefsCongruences/Program.lean and Run.lean to the native program det, with the Lean of
# lean-toolchain, the same as ../lean (the program uses only Lean, without Mathlib). Run it from this folder, with elan installed.
set -e
cd "$(dirname "$0")"
mkdir -p src/DetlefsCongruences out/DetlefsCongruences
cp ../lean/DetlefsCongruences/Program.lean src/DetlefsCongruences/Program.lean
cp Run.lean src/Run.lean
export LEAN_PATH=$PWD/out
lean -R src src/DetlefsCongruences/Program.lean -o out/DetlefsCongruences/Program.olean -c out/Program.c
lean -R src src/Run.lean -c out/Run.c
leanc -O3 -o det out/Program.c out/Run.c
