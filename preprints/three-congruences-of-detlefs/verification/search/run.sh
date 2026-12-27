#!/bin/bash
# run.sh K: runs the 100 parts of the search in K processes (part i goes to process i mod K) and writes output.txt,
# one line per part: "part i true t ms" when every n of the part is prime or passes the test for the three functions.
set -e
cd "$(dirname "$0")"
K=${1:-4}
for r in $(seq 0 $((K - 1))); do ./det stride $r $K > out/stride-$r.txt & done
wait
cat out/stride-*.txt | sort -k2 -n > output.txt
grep -c " true " output.txt
