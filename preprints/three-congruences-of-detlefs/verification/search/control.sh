#!/bin/bash
# control.sh: the test of one number, `det n k p`, for every prime p < 2000 and k = 2, 3, 4. A prime satisfies the
# congruence, so the test should answer false; it answers true only for k = 3 and p = 2, where C(6, 2) = 15 is not 3 mod 8.
cd "$(dirname "$0")"
for p in $(seq 2 1999); do
  [ "$(factor $p | awk '{print NF}')" = 2 ] || continue
  for k in 2 3 4; do echo "$k $p $(./det n $k $p | cut -d' ' -f1)"; done
done
