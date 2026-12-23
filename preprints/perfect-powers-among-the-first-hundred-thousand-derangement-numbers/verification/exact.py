"""Perfect powers among the derangement numbers D(n), 3 <= n <= N, with exact integers.

Every D(n) goes to the perfect-power test of GMP, which covers all exponents. No n is discarded in advance.
Usage: python exact.py [N] [PROCESSES]   (default 10000 and 8; needs gmpy2)
"""
import sys
from multiprocessing import Pool

import gmpy2


def powers(args):
    top, step, r = args
    a, b, found = gmpy2.mpz(1), gmpy2.mpz(0), []  # D(0), D(1)
    for n in range(2, top + 1):
        a, b = b, (n - 1) * (a + b)
        if n >= 3 and n % step == r and gmpy2.is_power(b):
            found.append(n)
    return found


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    with Pool(step) as pool:
        found = sorted(sum(pool.map(powers, [(top, step, r) for r in range(step)]), []))
    print(f"3 <= n <= {top}: D(n) is a perfect power for n in {found}")
