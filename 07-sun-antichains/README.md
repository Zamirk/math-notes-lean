# Divisibility antichains and Mersenne numbers

[← Mathematical notes in Lean](../README.md) · Chapter 07 of 08

**[Sun’s divisibility antichains](https://github.com/Zamirk/sun-antichains-lean)** is the maintained project. It includes a [two-page research note](https://github.com/Zamirk/sun-antichains-lean/blob/main/Sun-antichains.pdf) and the latest Lean proofs. This chapter preserves the collection edition and its original links.

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Ten needs three terms. The number 1,023 needs exactly five.** The allowed terms are $2^j+4^k$ for nonnegative integers $j,k$. Use each value at most once. No chosen value may divide another. A set satisfying this last condition is a divisibility antichain.

For example, $10=2+3+5$ works. The shorter sum $2+8$ fails because $2$ divides $8$. The only remaining two-term sum would repeat $5$.

Zhi-Wei Sun asked on [OEIS A226806](https://oeis.org/A226806) which integers admit such sums. [@rleshner’s Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/40957) established existence for every integer above one except four. This project studies **how many terms suffice**.

## A sharp logarithmic bound

Let $m(n)$ be the minimum number of terms. For $n\ge 3$ with $n\ne 4$, the Lean proof gives

$$
\left\lceil\frac{w_2(n)}{2}\right\rceil
\le m(n) \le \left\lfloor 3\log_{10} n\right\rfloor,
$$

where $w_2(n)$ counts the ones in the binary expansion. Each term adds two powers of two. Binary carries can only reduce the number of ones. The upper bound comes from a recursive construction. **The coefficient 3 is sharp** for a bound of the form $m(n)\le C\log_{10} n$ on the whole domain, since $m(10)=3$.

![Exact counts through 127, with Mersenne targets marked. The upper bound rises from one to six.](figures/minima.svg)

The [data](figures/minima.csv) give a minimizing set for every represented target from 3 to 127. The finite search checks all eligible subsets in this range. The general upper and lower bounds are proved in Lean.

## Exact minima for Mersenne numbers

A target $2^r-1$ has $r$ one-bits, so it needs at least $\lceil r/2\rceil$ terms. For every $r\ge 2$ the [Mersenne theorem](Mersenne.lean) attains this minimum.

For even $r$, pair the lowest place with the highest and continue inwards. One exponent in each pair is even, so its power of two is a power of four. For odd lengths the construction can involve a carry, as in $127=65+18+20+24$.

![The ten places of 1023 pair to form 513, 258, 132, 72 and 48. Each column has a single one.](figures/pairing.svg)

[Read the proof guide](PROOF.md) for both constructions, the divisibility checks and the six choices used to prove the general bound.

## Build a representation

The general method removes up to three odd terms so the remainder is divisible by four. It solves the smaller problem and multiplies each of its terms by four. This gives a valid set within the bound, though a smaller set can exist.

For $267$ the scale is $16$. Removing $33$, $65$ and $129$ leaves $40$. Scale $10=2+3+5$ by four to finish. Try the construction with Python 3.10 or later.

```python
from graphs import represent
print(represent(267))
# [33, 65, 129, 8, 12, 20]
```

## Verification

| Lean file | Results |
|---|---|
| [Antichains.lean](Antichains.lean) | `classification` excludes precisely 1 and 4, allowing the empty sum for zero. `logarithmic`, `decimal_bound` and `ten_minimum` give the bounds and sharpness. |
| [Mersenne.lean](Mersenne.lean) | `weight_bound` controls the binary digit sum. `even_mersenne` and `odd_mersenne` construct the optimal witnesses in `mersenne_optimal`. |

With Elan, Git, Bash and Python 3.10+ installed, first run `cd 07-sun-antichains` from the collection root. Run these checks in the chapter directory.

```sh
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

The [local audit](verification/lean.txt) records 12 axiom checks and two kernel replays. The [Python script](graphs.py) checks examples of the general construction through 20,000, Mersenne lengths 2 through 64 and exact minima through 127. It reproduces both figures and the data table.

[PR #269860](https://github.com/lefttosolve2/open-math-agents/pull/269860) proposes a shorter proof of the original existence statement. The decimal bound and the exact Mersenne minima are developed here.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. [Sources and scope](ATTRIBUTION.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE).
