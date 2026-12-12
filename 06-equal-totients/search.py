#!/usr/bin/env python3
"""Reproduce the counterexample to oeis-a339883.R2.H2.R1.H2.

Run without arguments for the search, or with --verify to check only
the stated witness. Uses integer arithmetic and the standard library.
"""

import argparse
from bisect import bisect_right
from itertools import combinations
from math import isqrt, prod


WITNESS = (137, 191, 647, 2027, 50_187_707_321, 27_449)


def prime(n):
    """Exact trial division. For an odd composite an odd factor is at most √n."""
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def search(bound):
    """Try m = qrsv and m + 6 = pu with 5 ≤ p < q < r < s < bound and s < v."""
    primes = [n for n in range(5, bound, 6) if prime(n)]
    triples = candidates = integral = 0
    for q, r, s in combinations(primes, 3):
        triples += 1
        b = q * r * s
        c = (q - 1) * (r - 1) * (s - 1)

        # v > s implies p > low. A positive determinant implies p ≤ high.
        low = b * (s - 1) // ((b - c) * (s - 1) + b + 6)
        high = (b - 1) // (b - c)
        for p in primes[bisect_right(primes, low):bisect_right(primes, high)]:
            det = b - p * (b - c)
            z = b - p + 6
            if det * (s - 1) > (p - 1) * z:
                continue
            candidates += 1
            v0, rem = divmod((p - 1) * z, det)
            if rem:
                continue
            u0, rem = divmod(c * z, det)
            if rem:
                continue
            u, v = u0 + 1, v0 + 1
            if v <= s or v % 6 != 5 or u % 6 != 5:
                continue
            integral += 1
            if prime(v) and prime(u):
                print(f"{triples:,} triples, {candidates:,} candidates, "
                      f"{integral:,} integral pairs passing the residue and order tests")
                return p, q, r, s, u, v
    raise SystemExit("No witness in this restricted search range.")


def verify(witness):
    """Recheck from the factorizations alone, independently of the search formula."""
    p, q, r, s, u, v = witness
    left = (q, r, s, v)
    right = (p, u)
    if len(set(witness)) != 6:
        raise ValueError("The factors must all be distinct.")
    if not all(n % 3 == 2 and prime(n) for n in witness):
        raise ValueError("Every factor must be prime and equal to 2 modulo 3.")
    m, n = prod(left), prod(right)
    if not (m > 1000 and m % 2 == 1 and m % 3 != 0 and n == m + 6):
        raise ValueError("The size, residue, or gap condition failed.")
    phi_m = prod(a - 1 for a in left)
    phi_n = prod(a - 1 for a in right)
    if phi_m != phi_n:
        raise ValueError("The two totients differ.")
    print(f"m     = {m} = {q} × {r} × {s} × {v}")
    print(f"m + 6 = {n} = {p} × {u}")
    print(f"φ(m) = φ(m + 6) = {phi_m}")
    print("All six factors are distinct primes congruent to 2 modulo 3.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="skip the search")
    parser.add_argument("--bound", type=int, default=4600, help="exclusive bound on s")
    args = parser.parse_args()
    verify(WITNESS if args.verify else search(args.bound))
