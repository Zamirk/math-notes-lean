# Every prime eventually returns on schedule

[← Mathematical notes in Lean](../README.md) · Chapter 02 of 08

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026 · Assisted by OpenAI Codex**

[Theorem in Lean](EveryPrime.lean#L134) · [Proof guide](Proof.md) · [Kernel replay](verification/lean.txt) · [Prior work and attribution](ATTRIBUTION.md)

In the squarefree Two-Up sequence [A354790](https://oeis.org/A354790), write down the smallest unused positive squarefree integer coprime to the preceding $\lfloor n/2\rfloor$ terms at position $n$. The sequence starts with $1,2,3,5,7,11,6,13,\ldots$

**Fix any prime $p$. Eventually, whenever $p$ divides the term at position $r$, its next appearance is exactly at $2r+1$.** The window rule forbids any earlier return. The theorem shows that eventually the sequence never waits longer.

[Earlier work](https://github.com/lefttosolve2/open-math-agents/pull/162203) shows that each prime returns infinitely often. [Exact schedules for 2 and 3](https://github.com/lefttosolve2/open-math-agents/pull/249717) were also known. The theorem here gives an exact eventual schedule and a sufficient cutoff for **every** prime in the squarefree sequence.

For example, the first occurrences of 5 are at positions $4,14,29,59,119,239,\ldots$ Adding one gives $5,15,30,60,120,240,\ldots$ After a delay, the visible values double.

![Occurrences of the first ten primes among 10,000 terms, on a log scale of the shifted index.](figures/returns.svg)

The chart records a finite experiment. The proof gives a conservative bound for all primes. It does not locate the earliest start of the doubling pattern.

## The exact theorem

Set $T(p)=(200000+60000p)^2$. Write $a(n)$ for the term at index $n$, starting at 1. For every prime $p$, there is an index $b$ with

$$
\left\lfloor T(p)/2\right\rfloor < b \le T(p)+1
$$

such that for **every** $n\ge b$,

$$
p\mid a(n)\quad\Longleftrightarrow\quad
n+1=(b+1)2^k\ \text{ for some integer } k\ge0.
$$

This proves the eventual doubling pattern for the **squarefree** sequence. The related [A090252](https://oeis.org/A090252) allows nonsquarefree values and has a different rule.

| Lean result | Meaning |
|---|---|
| [First return](EveryPrime.lean#L114) | For $p\mid a(r)$ and $2r+1\ge T(p)$, the next occurrence is $2r+1$. |
| [Every prime](EveryPrime.lean#L134) | The shifted indices eventually form exactly one geometric progression. |
| [Composite occurrence](EveryPrime.lean#L172) | Every prime divides a nonprime term by index $T(p)+1$, establishing existence of the indices in [A355897](https://oeis.org/A355897). |
| [Separation](EveryPrime.lean#L185) | Two distinct primes cannot share an index $i$ once $2i+1$ reaches both cutoffs. |
| [Odd indices](EveryPrime.lean#L195) | All occurrences of a fixed prime at indices greater than its cutoff have odd indices. |

## Building on the earlier proof

[FahadSirafy’s proof](https://github.com/lefttosolve2/open-math-agents/pull/249717) treats 2 and 3. It supplies the shape of the terms, a finite certificate, and the estimates that make the extension possible. [EveryPrime.lean](EveryPrime.lean) gives an explicit prime-dependent bound and forces a free prime back into the sequence without assuming a previous occurrence.

The [separate submission for A355895](https://github.com/lefttosolve2/open-math-agents/pull/267507) shortens the proof about **2** by replacing 191 individual sieve derivations with [one extension lemma](TwoUp.lean#L1470). Its counted length falls from 172,101 to 137,052 characters. The general theorem is published here separately from that submission.

## More about the proof

The proof uses 191 exact counts of primes. Lean checks the counts, and a separate Python sieve reproduces them. Dividing by $x/\log x$ shows their scale. [How the counts enter the proof](Proof.md#verifying-the-prime-counts) · [Data](figures/prime-counts.csv)

![The 191 independently verified prime counts divided by x over log x, plotted against the sieve endpoints.](figures/prime-counts.svg)

## Reproduce the checks

From the collection root, run `cd 02-squarefree-two-up` once before using the commands below.

Use Elan, Git, Bash and Python 3.10 or later. The project pins Lean 4.33.1 and Mathlib.

~~~sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' TwoUp.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
~~~

The [verification script](verify.sh) builds the two modules, audits 13 declarations and replays both modules in Lean’s kernel. The [experiment](experiment.py) computes 10,000 terms directly from the rule and checks the first 300 by a second, literal search. [The graphs](graphs.py) use those returns and a separate sieve of Eratosthenes to test all 191 prime counts. None of the Python calculations is assumed in the Lean proof.

[Returns through 10,000](figures/returns.csv) · [Prime counts](figures/prime-counts.csv) · [Apache 2.0](LICENSE) · [Upstream notice](NOTICE)
