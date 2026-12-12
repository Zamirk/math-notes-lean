# Which pandigital ratio occurs most often?

[← Mathematical notes in Lean](../README.md) · Chapter 05 of 08

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026**

[Formal theorem](Pandigital.lean) · [Proof guide](Proof.md) · [Exact counts](Enumeration.md) · [Sources and AI disclosure](ATTRIBUTION.md)

**The ratio proposed in [MathOverflow 176028, Question 2](https://mathoverflow.net/questions/176028) fails in every base from 4 onward.** In base 4, doubling gives more pairs. In every base from 5 onward, tripling gives more pairs. Lean verifies these comparisons for all such bases.

A pandigital word in base $b$ uses each digit from $0$ to $b-1$ exactly once. A leading zero is allowed. Count the ordered pairs of words $(X,Y)$ such that $Y/X=r$, and call that count $M_b(r)$. As in the question, every rational ratio strictly between 1 and $b$ is eligible, including integers.

In base 4, for instance, $(0123)_4=27$ and $(0312)_4=54$. This is one of eight pairs at ratio 2. The proposed ratio $19/9$ has three pairs.

## The all-base theorem

The proposed ratio, written in terms of the base, is

$$
R_b=\frac{(b-2)b^b+1}{b^b-b^2+b-1}.
$$

We prove $M_b(R_b)\le b$ for $b\ge3$, while

$$
M_4(2)>4 \qquad\text{and}\qquad M_b(3)>b\quad (b\ge5).
$$

The [upper bound](Pandigital/RatioBound.lean) uses the common digit sum. The [lower bound](Proof.md) constructs families of words by fixing the carries and permuting the digits within three groups. [Small bases](Pandigital/Small.lean) use explicit witnesses checked by Lean’s kernel. The [final comparison](Pandigital.lean) checks that both ratios are eligible and proves the proposed ratio cannot maximize the count.

## Which ratios actually win?

The general maximum in Question 1 remains undetermined here. Two separate integer searches give unique winners in bases 3 through 10. **These exact maxima are computational results.** The Lean proof does not depend on either search.

![Counts of pairs at the winning and proposed ratios for bases 3 through 10, with the winning ratio shown below each base.](figures/maxima.svg)

| Base | Winning ratio | Maximum pairs | Pairs at the proposal |
|---:|---:|---:|---:|
| 3 | 7/5 | 2 | 2 |
| 4 | 2 | 8 | 3 |
| 5 | 3 | 6 | 3 |
| 6 | 2 | 144 | 5 |
| 7 | 5/3 | 74 | 3 |
| 8 | 2 | 4,608 | 7 |
| 9 | 3 | 15,552 | 5 |
| 10 | 2 | 230,400 | 7 |

In base 2 the words have values 1 and 2, so no ratio is strictly between 1 and 2. In base 7, tripling disproves the proposal even though $5/3$ beats tripling. [How the searches exclude every other ratio](Enumeration.md) · [Download the table](figures/maxima.csv)

## More about the proof

The construction for tripling fixes each carry so that many permutations work. In this base-14 example, read from the units digit on the left. Each block ends with carry zero. [How the construction works](Proof.md#2-building-many-pairs-at-ratio-three)

![Multiplication by three in base 14. The first five columns and three subsequent groups each finish with carry zero.](figures/carries.svg)

## Reproduce the checks

From the collection root, run `cd 05-pandigital-ratios` once before using the commands below.

Use Elan, Bash, Python 3.9 or newer and a C++17 compiler. The [workflow](../.github/workflows/verify.yml) runs on pushes and pull requests.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' Pandigital/*.lean | sort -u)
lake env bash verify.sh
python3 check.py
git diff --exit-code -- figures/
c++ -O3 -std=c++17 exhaustive.cpp -o .lake/exhaustive
.lake/exhaustive | diff -u verification/winners.txt -
```

[Lean log](verification/lean.txt) · [C++ output](verification/winners.txt) · [Axiom checks](Audit.lean)

OpenAI Codex developed the argument, formalization, computations and documentation under Samir Kahvedzic’s direction. [Earlier work](ATTRIBUTION.md) supplies the key upper-bound idea and counts for several special cases. No claim of priority, human peer review or platform credit is made.
