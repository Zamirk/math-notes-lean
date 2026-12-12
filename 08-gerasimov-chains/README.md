# Prime extensions of Gerasimov’s congruence

[← Mathematical notes in Lean](../README.md) · Chapter 08 of 08

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Every solution starts an infinite chain. Which primes can you use?** For a fixed integer $k>1$, call $m$ a solution if

$$m \ge 1 \qquad\text{and}\qquad m \mid k^{m+1}+1.$$

For $k=8$, both $13$ and $13\cdot29=377$ work. The next prime $37$ divides $8^{378}+1$, yet $377\cdot37$ fails. The prime $113$ works. The difference is visible in the second column below.

![At m = 377 the order of 8 is 28. The primes 37 and 109 fail. The other four give valid extensions.](figures/candidates.svg)

## A test at the original exponent

Let $q$ be a prime. For **odd** $q$ with $q\nmid m$, [`step_iff`](Extensions.lean) gives

$$mq\text{ is a solution}\iff q\mid k^{m+1}+1\quad\text{and}\quad \operatorname{ord}_m(k)\mid q-1.$$

Here $\operatorname{ord}_m(k)$ is the least positive $d$ with $k^d\equiv 1\pmod m$. The first condition checks the new prime. The second keeps the congruence true modulo $m$. In the example $\operatorname{ord}_{377}(8)=28$.

The full test [`prime_step_iff`](Extensions.lean) also covers $q=2$ and $q\mid m$.

$$mq\text{ is a solution}\iff mq\mid k^{m+1}+1\quad\text{and}\quad \operatorname{ord}_m(-k)\mid q-1.$$

## A choice that always works

1. Given a solution $m$, choose a prime $q$ for which $k$ has order $2(m+1)$ modulo $q$. The proof establishes the required case of the Bang–Zsigmondy theorem using cyclotomic polynomials.
2. Then $q>2(m+1)$ and $k^{m+1}\equiv -1\pmod q$. The order of $k$ modulo $m$ divides $2(m+1)$, which divides $q-1$. Thus $mq$ passes the test.
3. Repeat from $mq$. After $r$ steps, the multiplier of the original $m$ is a product of $r$ distinct primes. Each prime is $1\bmod 2(m+1)$ and coprime to the original $m$.

Every term is congruent to the starting solution modulo $2m(m+1)$. Starting with $1$ yields squarefree solutions with any prescribed number of prime factors.

## Residues and powers of two

Write $v_2(m)$ for the exponent of $2$ in $m$. **Every value from $0$ to $v_2(k+1)$ occurs infinitely often.** No other value occurs. For each admissible $e$, the seed $2^e$ works, and every prime added by the construction is odd.

![Counts of solutions by base and exponent of two. For base 15 all exponents from zero through four occur.](figures/spectrum.svg)

Every prime dividing an odd solution is $1\bmod 4$. This gives the following complete list.

| $m\bmod 4$ | When infinitely many solutions exist |
|---|---|
| 0 | $k\equiv 3\pmod 4$ |
| 1 | Every $k>1$ |
| 2 | $k$ is odd |
| 3 | Never |

## Sources and Lean verification

Juri-Stepan Gerasimov’s infinitude question already has Lean proofs. [PR #269424](https://github.com/lefttosolve2/open-math-agents/pull/269424) proposes shorter proofs for three related OEIS entries. This chapter treats the broader extension and classification questions. [Sources and scope](ATTRIBUTION.md) credits the earlier proofs and the counterexample.

| File | Selected results |
|---|---|
| [Extensions.lean](Extensions.lean) | `prime_step_iff`, `extension`, `exists_chain`, `squarefree_extensions`, `infinite_extensions` |
| [Residues.lean](Residues.lean) | `infinite_valuation_iff`, `Solution.prime_mod_four`, `exists_mod_four_iff`, `infinite_mod_four_iff` |

With Elan, Git, Bash and Python 3 installed, first run `cd 08-gerasimov-chains` from the collection root. Run these checks in the chapter directory.

```sh
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

The [local audit](verification/lean.txt) records 24 axiom checks and two kernel replays. The figures use exact arithmetic. Their finite examples illustrate the general proofs.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. [Citation](CITATION.cff) · [Apache 2.0](LICENSE).
