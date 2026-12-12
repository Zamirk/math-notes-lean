# Exact thresholds for a stretched exponential estimate

[← Mathematical notes in Lean](../README.md) · Chapter 03 of 08

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Which density assumptions guarantee a count greater than $N$?** A factor of two determines whether the endpoint works. This Lean proof classifies every positive exponent and coefficient in a real-variable estimate from [a reduction of Erdős 142](https://github.com/lefttosolve2/open-math-agents/pull/93345).

## The result

Fix $A,B,c,e>0$. For all sufficiently large integers $N$, consider the implication for **every real** $s\le N$,

$$
N\exp(-c(\log N)^e)<s
\quad\Longrightarrow\quad
N<N^2\exp\!\left(-A\left(\log\frac{2N}{s}\right)^B\right).
$$

[`ProgressionCutoff.admissible`](Threshold.lean) proves that the implication eventually holds exactly for the following parameters.

| Exponent | Permitted coefficients |
|---|---|
| $e<1/B$ | Every $c>0$ |
| $e=1/B$ | $0<c<A^{-1/B}$ |
| $e>1/B$ | None |

For example, at $A=4$ and $B=2$ the largest possible exponent is $1/2$. With this exponent, $c=1/4$ works eventually and $c=1/2$ fails. All logarithms are natural.

![For A of 4 and B of 2 the candidate cutoff with coefficient 1/4 crosses the exact curve at density one half. Coefficient 1/2 always gives half the required threshold.](figures/crossing.svg)

## Why equality fails

For $N>1$ and $0<s\le N$, take logarithms of the desired conclusion. Since $\log(2N/s)>0$, raising to the power $1/B$ preserves order. This gives the exact threshold

$$
s>2N\exp\!\left(-A^{-1/B}(\log N)^{1/B}\right).
$$

The proposed lower cutoff must be at least this threshold. If it is smaller, take $s$ equal to the smaller of $N$ and the exact threshold. This choice satisfies the premise and fails the conclusion.

The implication at a fixed $N$ is therefore equivalent to

$$
\log 2+c(\log N)^e\le A^{-1/B}(\log N)^{1/B}.
$$

At the endpoint exponent and coefficient the two powers match, leaving $\log 2\le0$. That is impossible. A strictly smaller coefficient leaves enough room for $\log 2$ once $N$ is large. For unequal exponents the larger power dominates.

![For exponent 1/4 the maximum coefficient grows without bound. At exponent 1/2 it tends to one half from below. At exponent 3/4 it tends to zero.](figures/coefficients.svg)

## What this proves for arithmetic progressions

The [source reduction](https://github.com/lefttosolve2/open-math-agents/blob/8e1c78702087a04e5e7a0d3742a50ef85046b76e/reductions/Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R2.H1.R1.lean) asks for coefficients that make a proposed lower bound on progressions exceed $N$. At most $N$ progressions can have common difference zero. Exceeding $N$ would force a nonconstant progression.

The estimate here supplies the analytic implication. The separate hypothesis that enough progressions exist in the first place remains outside this proof. The result does not resolve [Erdős 142](https://www.erdosproblems.com/142).

## Reproduce

From the collection root, run `cd 03-density-estimates` once before using the commands below.

[Threshold.lean](Threshold.lean) contains the crossing, the fixed-size criterion, the classification and the original existence statement. The [local log](verification/lean.txt) records six axiom checks and kernel replay. The figures illustrate the formulas with floating-point calculations. Lean verifies the arguments over real numbers.

With Elan, Git, Bash and Python 3 installed, run the following from this directory.

```sh
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. [Sources and scope](ATTRIBUTION.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE).
