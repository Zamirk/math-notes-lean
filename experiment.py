"""Generate A354790 by enforcing the original squarefree and window rules."""
import csv
from collections import defaultdict
from heapq import heappop, heappush
from math import gcd, isqrt
from pathlib import Path

OUT = Path(__file__).parent / "figures"


def sieve(limit):
    """List the distinct prime factors of each squarefree integer up to limit."""
    factors = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if factors[p]:
            continue
        for j in range(p, limit + 1, p):
            factors[j].append(p)
    for p in range(2, isqrt(limit) + 1):
        for j in range(p * p, limit + 1, p * p):
            factors[j] = None
    return factors


def generate(count):
    """Compute each next term, without assuming any predicted position or shape."""
    factors = sieve(12 * count + 100)
    ready = []
    waiting = defaultdict(list)
    last = {}
    next_unexamined = 1
    seq = [0]
    hits = defaultdict(list)
    for n in range(1, count + 1):
        for x in waiting.pop(n, []):
            heappush(ready, x)
        while True:
            if ready:
                x = heappop(ready)
            else:
                x = next_unexamined
                if x >= len(factors):
                    raise ValueError("Increase the sieve limit to continue the search.")
                next_unexamined += 1
                if factors[x] is None:
                    continue
            available = 1 + 2 * max((last.get(p, 0) for p in factors[x]), default=0)
            if available <= n:
                break
            waiting[available].append(x)
        seq.append(x)
        for p in factors[x]:
            last[p] = n
            hits[p].append(n)
    return seq, hits


def direct(count):
    """Independent literal search on the small prefix."""
    seq = [0]
    used = set()
    for n in range(1, count + 1):
        x = 1
        while (x in used or any(x % (d*d) == 0 for d in range(2, isqrt(x)+1))
               or any(gcd(x, t) != 1 for t in seq[n - n//2:n])):
            x += 1
        seq.append(x)
        used.add(x)
    return seq


def main():
    count = 10_000
    seq, hits = generate(count)
    assert len(set(seq)) == len(seq)
    assert seq[:301] == direct(300)
    assert hits[2] == [2] + [2**k - 1 for k in range(3, count.bit_length()+1) if 2**k - 1 <= count]
    assert hits[3] == [3, 7] + [9*2**k - 1 for k in range(1, count.bit_length()) if 9*2**k - 1 <= count]
    for indices in hits.values():
        assert all(j > 2*i for i, j in zip(indices, indices[1:]))
    OUT.mkdir(exist_ok=True)
    with (OUT / "returns.csv").open("w", newline="") as file:
        w = csv.writer(file, lineterminator="\n")
        w.writerow(["prime", "index", "term", "previous_index", "delay_after_release"])
        for p in sorted(hits):
            if p > 101:
                break
            previous = None
            for n in hits[p]:
                w.writerow([p, n, seq[n], previous, n - 2*previous - 1 if previous else None])
                previous = n
    print(f"Checked {count:,} terms and a direct prefix of 300 terms.")
    return seq, hits


if __name__ == "__main__":
    main()
