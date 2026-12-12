# Mathematical notes in Lean

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

A greedy rule can leave a detectable pattern thousands of terms later. The first two notes prove such patterns. Two more isolate bounds from larger problems, and the final two give counterexamples with explicit witnesses.

## Greedy sequences

| Chapter | Result | Lean |
|---|---|---|
| [01 · Greedy binary sequence](01-greedy-bits/README.md) | The multiplier following a run of ones tends to infinity, with an explicit square-root lower bound. | [Proof](01-greedy-bits/GreedyBits.lean) |
| [02 · Squarefree Two-Up](02-squarefree-two-up/README.md) | Every prime eventually returns at exactly twice the previous position plus one. | [Proof](02-squarefree-two-up/EveryPrime.lean) |

## Steps toward Erdős problems

| Chapter | Result | Lean |
|---|---|---|
| [03 · Density estimates](03-density-estimates/README.md) | The admissible exponents and coefficients are classified for an estimate used in Erdős 142. | [Proof](03-density-estimates/Threshold.lean) |
| [04 · Rainbow matchings](04-rainbow-matchings/README.md) | A bound on rainbow matchings yields a sharp covering estimate for coloured hypergraphs, motivated by Erdős 101. | [Proof](04-rainbow-matchings/Cover.lean) |

## Counterexamples

| Chapter | Result | Lean |
|---|---|---|
| [05 · Pandigital ratios](05-pandigital-ratios/README.md) | A proposed maximum fails in every base from four onward. A separate search finds the actual maxima through base ten. | [Proof](05-pandigital-ratios/Pandigital.lean) |
| [06 · Equal totients](06-equal-totients/README.md) | Two odd integers six apart disprove a proposed intermediate claim. The four-term OEIS question remains open. | [Proof](06-equal-totients/TotientPair.lean#L85) |

**A prime that keeps coming back.** In the squarefree Two-Up sequence, the prime 5 occurs at positions 4, 14, 29, 59, 119 and 239. Starting at 14, the displayed positions follow the rule $r \mapsto 2r+1$. [Chapter 2](02-squarefree-two-up/README.md) proves eventual recurrence for every prime.

![Return positions for primes in the squarefree Two-Up sequence.](02-squarefree-two-up/figures/returns.svg)

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. The pandigital enumeration also needs a C++17 compiler. Run these commands from the repository root.

```sh
bash prepare.sh
lake env bash verify.sh
bash reproduce.sh
```

All six chapters use Lean 4.33.1 and the same [Mathlib revision](lakefile.toml). Each chapter has its own build directory so that identically named declarations stay separate. The [workflow](.github/workflows/verify.yml) runs 55 named axiom checks, replays 16 modules through the Lean kernel and regenerates 11 figures. The numerical experiments supplement the formal proofs.

To check just one result, open its chapter and follow the instructions there. [Sources and authorship](ATTRIBUTION.md) records earlier work, reuse terms and the original commits.
