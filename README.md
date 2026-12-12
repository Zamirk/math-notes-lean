# Mathematical notes in Lean

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

<a name="overview"></a>

[Research notes](RESEARCH.md) · [Illustrated PDF](Mathematical-notes.pdf) · [All 15 figures](#figures) · [Verification](#reproduce-the-results) · [Sources](ATTRIBUTION.md)

A greedy rule can leave a detectable pattern thousands of terms later. The first two notes prove such patterns. The remaining chapters cover bounds from Erdős problems, two explicit counterexamples and two questions about divisibility.

## Greedy sequences

| Chapter | Result | Figures | Lean |
|---|---|---|---|
| [01 · Greedy binary sequence](01-greedy-bits/README.md) | The multiplier following a run of ones tends to infinity, with an explicit square-root lower bound. | [View](#01-greedy-bits) | [Proof](01-greedy-bits/GreedyBits.lean) |
| [02 · Squarefree Two-Up](02-squarefree-two-up/README.md) | Every prime eventually returns at exactly twice the previous position plus one. | [View](#02-squarefree-two-up) | [Proof](02-squarefree-two-up/EveryPrime.lean) |

## Steps toward Erdős problems

| Chapter | Result | Figures | Lean |
|---|---|---|---|
| [03 · Density estimates](03-density-estimates/README.md) | The admissible exponents and coefficients are classified for an estimate used in Erdős 142. | [View](#03-density-estimates) | [Proof](03-density-estimates/Threshold.lean) |
| [04 · Rainbow matchings](04-rainbow-matchings/README.md) | A bound on rainbow matchings yields a sharp covering estimate for coloured hypergraphs, motivated by Erdős 101. | [View](#04-rainbow-matchings) | [Proof](04-rainbow-matchings/Cover.lean) |

## Counterexamples

| Chapter | Result | Figures | Lean |
|---|---|---|---|
| [05 · Pandigital ratios](05-pandigital-ratios/README.md) | A proposed maximum fails in every base from four onward. A separate search finds the actual maxima through base ten. | [View](#05-pandigital-ratios) | [Proof](05-pandigital-ratios/Pandigital.lean) |
| [06 · Equal totients](06-equal-totients/README.md) | Two odd integers six apart disprove a proposed intermediate claim. The four-term OEIS question remains open. | [View](#06-equal-totients) | [Proof](06-equal-totients/TotientPair.lean#L85) |

## Number theory

| Chapter | Result | Figures | Lean |
|---|---|---|---|
| [07 · Sun’s antichains](https://github.com/Zamirk/sun-antichains-lean) | Sharp bounds on the number of summands give exact minima for Mersenne numbers. | [View](#07-sun-antichains) | [Proof](07-sun-antichains/Mersenne.lean) |
| [08 · Gerasimov’s chains](08-gerasimov-chains/README.md) | A test for extending a solution by a prime yields infinite chains and a classification of residue classes. | [View](#08-gerasimov-chains) | [Proof](08-gerasimov-chains/Extensions.lean) |

## Figures

Select a figure to enlarge it. The [research notes](RESEARCH.md) give the derivations and explain which conclusions depend on a finite search.

<a name="01-greedy-bits"></a>

### 01 · After a run of ones

**How large is the multiplier after an all-ones term?** In A109812 each term is the least unused positive integer sharing no set bit with its predecessor. The term after 2ⁿ − 1 is a multiple of 2ⁿ. This multiplier tends to infinity.

[![Exact integer quotients for one to sixteen bits, from 1 to 17.](01-greedy-bits/figures/successors.svg)](01-greedy-bits/figures/successors.svg)

At position 3,555 the term is 1,023. The next term is 11,264, so the multiplier at ten bits is 11. The proof does not assume monotonicity.

[![Ten related masks in a ten-bit example. As the low bits clear, successor values strictly decrease from 11264 to 87.](01-greedy-bits/figures/chains.svg)](01-greedy-bits/figures/chains.svg)

Read down the rows. Clearing bits yields a chain of strictly smaller successors, even though the masks occur at different positions.

[Read the argument](RESEARCH.md#01-greedy-bits) · [Lean proof](01-greedy-bits/GreedyBits.lean) · [Chapter files](01-greedy-bits) · [Back to top](#overview)

<a name="02-squarefree-two-up"></a>

### 02 · Squarefree Two-Up

**When must a prime appear again?** At position n in A354790 choose the least unused squarefree positive integer coprime to the last ⌊n/2⌋ terms. For each fixed prime, every sufficiently late occurrence at r has its next occurrence at 2r + 1.

[![Occurrences of the first ten primes among 10,000 terms, on a log scale of the shifted index.](02-squarefree-two-up/figures/returns.svg)](02-squarefree-two-up/figures/returns.svg)

The prime 5 occurs at positions 4, 14, 29, 59, 119 and 239. From 14 onward, adding one gives 15, 30, 60, 120 and 240.

[![The 191 independently verified prime counts divided by x over log x, plotted against the sieve endpoints.](02-squarefree-two-up/figures/prime-counts.svg)](02-squarefree-two-up/figures/prime-counts.svg)

A sieve checks 191 exact prime counts. The plot compares them with an approximation for scale. The Lean proof uses the integer counts.

[Read the argument](RESEARCH.md#02-squarefree-two-up) · [Lean proof](02-squarefree-two-up/EveryPrime.lean) · [Chapter files](02-squarefree-two-up) · [Back to top](#overview)

<a name="03-density-estimates"></a>

### 03 · Density thresholds

**Which coefficient works at the limiting exponent?** For positive A and B the critical exponent e in the density estimate is 1/B. Smaller positive exponents allow any positive coefficient. At 1/B the positive coefficient c must be strictly below A raised to the power −1/B.

[![For A of 4 and B of 2 the candidate cutoff with coefficient 1/4 crosses the exact curve at density one half. Coefficient 1/2 always gives half the required threshold.](03-density-estimates/figures/crossing.svg)](03-density-estimates/figures/crossing.svg)

At A = 4 and B = 2, the exponent is one half. A coefficient of one quarter eventually works. One half misses by a factor of two.

[![For exponent 1/4 the maximum coefficient grows without bound. At exponent 1/2 it tends to one half from below. At exponent 3/4 it tends to zero.](03-density-estimates/figures/coefficients.svg)](03-density-estimates/figures/coefficients.svg)

Below the critical exponent the ceiling rises without bound. Above it the ceiling tends to zero, so no fixed positive coefficient works.

[Read the argument](RESEARCH.md#03-density-estimates) · [Lean proof](03-density-estimates/Threshold.lean) · [Chapter files](03-density-estimates) · [Back to top](#overview)

<a name="04-rainbow-matchings"></a>

### 04 · Rainbow matchings

**How many edges can survive deleting a few colours?** Suppose each edge has at most d vertices and a disjoint matching of distinct colours has size at most k. One can delete at most k colours so that any finite remaining family using each vertex at most b times has at most bdk edges.

[![Rows and columns meet in a 3 by 3 grid. After either color is removed, three disjoint edges remain.](04-rainbow-matchings/figures/board.svg)](04-rainbow-matchings/figures/board.svg)

Every row meets every column. The largest rainbow matching has size one, yet removing either colour leaves three disjoint edges.

[![At ranks 1 to 8, the grid examples realize d, 2d or 3d surviving edges for capacities 1, 2 or 3.](04-rainbow-matchings/figures/capacity.svg)](04-rainbow-matchings/figures/capacity.svg)

Repeat each row and column b times on a d × d grid. The surviving direction gives exactly bd edges, attaining the bound at k = 1.

[Read the argument](RESEARCH.md#04-rainbow-matchings) · [Lean proof](04-rainbow-matchings/Cover.lean) · [Chapter files](04-rainbow-matchings) · [Back to top](#overview)

<a name="05-pandigital-ratios"></a>

### 05 · Pandigital ratios

**Does the proposed ratio give the most pairs?** Each word uses every digit once, allowing a leading zero. The proposed ratio in MathOverflow 176028 loses to doubling in base 4 and to tripling in every base from 5 onward.

[![Counts of pairs at the winning and proposed ratios for bases 3 through 10, with the winning ratio shown below each base.](05-pandigital-ratios/figures/maxima.svg)](05-pandigital-ratios/figures/maxima.svg)

Two independent searches find the winners in bases 3 to 10. In base 7, tripling beats the proposal, but the ratio 5/3 wins with 74 pairs.

[![Multiplication by three in base 14. The first five columns and three subsequent groups each finish with carry zero.](05-pandigital-ratios/figures/carries.svg)](05-pandigital-ratios/figures/carries.svg)

In this base-14 example, read from the units digit on the left. Returning to carry zero lets the construction join separate blocks.

[Read the argument](RESEARCH.md#05-pandigital-ratios) · [Lean proof](05-pandigital-ratios/Pandigital.lean) · [Chapter files](05-pandigital-ratios) · [Back to top](#overview)

<a name="06-equal-totients"></a>

### 06 · Equal totients six apart

**Can two odd numbers six apart pass the prime test and still tie?** Yes. Both 6,875,715,902,971 and 6,875,715,902,977 have Euler totient 6,825,528,195,520. Every prime factor of either input leaves remainder 2 on division by 3.

[![Counts of newly excluded multiples grouped by input and prime. The two totals differ by six.](06-equal-totients/figures/exclusions.svg)](06-equal-totients/figures/exclusions.svg)

Euler’s totient counts the integers up to each input that are coprime to it. Six more integers enter the range and six more are excluded.

[Read the argument](RESEARCH.md#06-equal-totients) · [Lean proof](06-equal-totients/TotientPair.lean#L85) · [Chapter files](06-equal-totients) · [Back to top](#overview)

<a name="07-sun-antichains"></a>

### 07 · Divisibility antichains

[Standalone project](https://github.com/Zamirk/sun-antichains-lean) · [Illustrated note (PDF)](https://github.com/Zamirk/sun-antichains-lean/blob/main/Sun-antichains.pdf) · [Collection edition](07-sun-antichains/README.md)

**How many terms are needed for a Mersenne number?** Use distinct terms, each a power of two plus a power of four. No term may divide another. For r ≥ 2 the minimum for 2ʳ − 1 is half of r rounded up. For general targets above two except four, three times the decimal logarithm suffices.

[![Exact counts through 127, with Mersenne targets marked. The upper bound rises from one to six.](07-sun-antichains/figures/minima.svg)](07-sun-antichains/figures/minima.svg)

The search gives exact minima through 127. There is no representation of 4. At 10 the minimum of three forces the constant in the logarithmic bound.

[![The ten places of 1023 pair to form 513, 258, 132, 72 and 48. Each column has a single one.](07-sun-antichains/figures/pairing.svg)](07-sun-antichains/figures/pairing.svg)

Ten places give five terms. The sum 513 + 258 + 132 + 72 + 48 = 1,023 uses each binary place exactly once.

[Read the argument](RESEARCH.md#07-sun-antichains) · [Lean proof](07-sun-antichains/Mersenne.lean) · [Chapter files](07-sun-antichains) · [Back to top](#overview)

<a name="08-gerasimov-chains"></a>

### 08 · Gerasimov’s congruence

**Which prime multipliers preserve a solution?** Fix an integer k > 1. A solution is a positive integer m dividing one more than k raised to the power m + 1. Every such m starts an infinite chain obtained by multiplying by new primes.

[![At m = 377 the order of 8 is 28. The primes 37 and 109 fail. The other four give valid extensions.](08-gerasimov-chains/figures/candidates.svg)](08-gerasimov-chains/figures/candidates.svg)

For k = 8 and m = 377, the order of 8 modulo 377 is 28. The prime 37 fails the order test, while 113 passes because 28 divides 112.

[![Counts of solutions by base and exponent of two. For base 15 all exponents from zero through four occur.](08-gerasimov-chains/figures/spectrum.svg)](08-gerasimov-chains/figures/spectrum.svg)

The table counts examples through 10,000. The proof gives infinitely many solutions for each exponent from zero to the exponent of two in k + 1.

[Read the argument](RESEARCH.md#08-gerasimov-chains) · [Lean proof](08-gerasimov-chains/Extensions.lean) · [Chapter files](08-gerasimov-chains) · [Back to top](#overview)

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. The pandigital enumeration also needs a C++17 compiler. Run these commands from the repository root.

```sh
bash prepare.sh
lake env bash verify.sh
bash reproduce.sh
```

All eight chapters use Lean 4.33.1 and the same [Mathlib revision](lakefile.toml). Each chapter has its own build directory so that identically named declarations stay separate. The [workflow](.github/workflows/verify.yml) runs 91 named axiom checks, replays 20 modules through the Lean kernel and regenerates 15 figures. The numerical experiments supplement the formal proofs.

To check just one result, open its chapter and follow the instructions there. [Sources and authorship](ATTRIBUTION.md) records earlier work, reuse terms and the original commits.
