# Equal totients six apart

[← Mathematical notes in Lean](../README.md) · Chapter 06 of 08

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026 · Assisted by OpenAI Codex**

[Lean disproof](TotientPair.lean#L85) · [Search and derivation](Search.md) · [Verification](verification/lean.txt) · [Attribution](ATTRIBUTION.md)

**Two odd integers six apart have the same Euler totient, even though every prime dividing either one is congruent to 2 modulo 3.** This pair refutes a proposed step in an approach to [OEIS A339883](https://oeis.org/A339883). The original conjecture asks about four integers and remains unresolved here.

| Input | Prime factorization | Totient |
|---:|:---|---:|
| 6,875,715,902,971 | 191 × 647 × 2,027 × 27,449 | 6,825,528,195,520 |
| 6,875,715,902,977 | 137 × 50,187,707,321 | 6,825,528,195,520 |

## Check the equality

Euler’s totient counts the integers from 1 to $n$ that are coprime to $n$. These two inputs are squarefree, so replace each prime factor by its predecessor and multiply.

$$
190\cdot646\cdot2026\cdot27448
=136\cdot50187707320
=6825528195520.
$$

The second input has six more integers to consider. It also excludes exactly six more integers. Each row of the chart removes multiples of one prime that were still counted after the previous rows for that input.

![Counts of newly excluded multiples grouped by input and prime. The two totals differ by six.](figures/exclusions.svg)

[Exact counts](figures/exclusions.csv) · [Lucas primality residues](figures/lucas.csv)

## Which claim fails?

[Step H2](https://lefttosolve.com/p/oeis-a339883.R2.H2.R1.H2) asserts that for every odd $m>1000$ with $3\nmid m$, if every prime divisor of $m$ or $m+6$ is $2\bmod3$, their totients differ. The displayed pair meets every hypothesis. The [Lean proof](TotientPair.lean) checks all prime divisors, certifies the large prime using Lucas’s criterion with base 3, and evaluates both totients.

The parent question involves $m,m+6,m+12,m+18$. Here $31$ divides $m+12$, so $3$ divides its totient. The common value for the first two numbers is $1\bmod3$. [Lean also proves the third value differs](TotientPair.lean#L72). A revised approach must use more than the restrictions in this pair assertion.

## Reproduce the result

From the collection root, run `cd 06-equal-totients` once before using the commands below.

Run the search with Python 3.10 or later. It uses only the standard library. The [derivation](Search.md) explains how four small primes determine the last two factors.

~~~sh
python3 search.py --verify
python3 search.py
python3 figures.py
git diff --exit-code -- figures/
~~~

The first command verifies the displayed witness by trial division. The second rediscovers it from the search conditions. The search makes no claim of minimality.

For Lean, install Elan and use the pinned toolchain and Mathlib revision.

~~~sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' OMAReductions/*.lean | sort -u)
lake env bash verify.sh
~~~

The [standalone statement](OMAReductions/R_oeis_a339883_R2_H2_R1.lean) extracts H2 verbatim. The [verification script](verify.sh) audits eight declarations and replays both modules in Lean’s kernel. A [separate local check](verification/upstream.txt) also tested the same disproof against the upstream reductions with the official type guard. See [the scope of each check](ATTRIBUTION.md).

[Apache 2.0](LICENSE) · [Upstream notice](NOTICE)
