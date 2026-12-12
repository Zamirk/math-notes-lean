# What follows a run of ones?

[← Mathematical notes in Lean](../README.md) · Chapter 01 of 06

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026 · Assisted by OpenAI Codex**

[Proof guide](Proof.md) · [Lean source](GreedyBits.lean) · [Verification log](verification/lean.txt) · [Sources and AI disclosure](ATTRIBUTION.md)

Start with 1. Each time, write down the smallest unused positive integer that shares no 1-bits with the previous term. The sequence begins $1,2,4,3,8,5,\ldots$.

The value $2^n-1$ has every one of its first $n$ bits set. Its immediate successor must therefore be a multiple of $2^n$. **How large does the multiplier get?**

For example, $1023$ first appears at position $3555$. The next term is $11264 = 11\cdot 1024$. So the multiplier for $n=10$ is $11$.

## Result

Let $a$ be [A109812](https://oeis.org/A109812). For $n\ge1$, let $s$ be the unique position with $a(s)=2^n-1$ and define $p(n)=a(s+1)/2^n$, the sequence [A352921](https://oeis.org/A352921).

**The multiplier tends to infinity.** The [quantitative theorem](GreedyBits.lean#L677) gives a square-root lower bound. For every integer $H\ge 0$,

$$
n\ \ge\ (2H+2)^2+1 \quad\Longrightarrow\quad p(n)\ \ge\ H.
$$

For instance, this guarantees $p(n)\ge 10$ for every $n\ge485$. The bound is conservative. The exact values below exceed 10 much earlier.

![Exact integer quotients for one to sixteen bits, from 1 to 17.](figures/successors.svg)

The calculation illustrates the problem. The [Lean proof](GreedyBits.lean#L404) establishes divergence independently of these values. We make no claim that the quotient is monotone or grows linearly.

## Why the successor matters

For fixed $n$, start with the all-ones value. Clear one low bit at a time. Every resulting mask appears earlier in the sequence. Its immediate successor is also smaller, because the greedy rule could have chosen the later successor at the earlier position.

![Ten related masks in a ten-bit example. As the low bits clear, successor values strictly decrease from 11264 to 87.](figures/chains.svg)

The [elementary proof](Proof.md#one-chain) combines this ordering with a restriction on remainders. The [quantitative proof](Proof.md#all-subsets) uses a counting argument adapted from [JohannesDav’s earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/260273).

## Scope and credit

[PR #267238](https://github.com/lefttosolve2/open-math-agents/pull/267238) proposes the elementary proof for **one previously solved step** of the A109812 problem. The official count drops from 13,656 to 7,319 characters. JohannesDav retains first-solve credit. The quantitative result on $p(n)$ is a separate theorem in this chapter.

The full [A109812 conjecture](https://lefttosolve.com/p/oeis-a109812) includes a linear upper bound for $a(s)$. That bound remains outside this proof. The stronger conjectures about the maximum of two neighbours in [A352920](https://oeis.org/A352920) and [A352923](https://oeis.org/A352923) also remain outside it.

## Reproduce the checks

From the collection root, run `cd 01-greedy-bits` once before using the commands below.

Use Elan, Git, Bash and Python 3.10 or later. The pinned project uses Lean 4.33.1.

~~~sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' GreedyBits.lean | sort -u)
lake env bash verify.sh
python3 check.py
git diff --exit-code -- figures/
~~~

The [audit](Audit.lean) checks seven declarations and replays the module in Lean’s kernel. The [Python script](check.py) regenerates [exact quotients](figures/successors.csv), [all mask chains](figures/chains.csv) and both figures. It checks all 343,912 generated terms for eligibility and mask closure, and compares the first 2,048 terms with a direct implementation.

The Lean source is licensed under [Apache 2.0](LICENSE). See the [upstream notice](NOTICE) and [attribution](ATTRIBUTION.md).
