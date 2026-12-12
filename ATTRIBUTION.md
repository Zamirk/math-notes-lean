# Sources and scope

## Original question

T. D. Noe created [OEIS A226806](https://oeis.org/A226806) in June 2013. Zhi-Wei Sun added the conjecture about divisibility antichains on 1 May 2023. The allowed terms are powers of two plus powers of four. The question concerns distinct values even when a value has several descriptions.

## Earlier Lean proof and shorter submission

[@rleshner’s PR #40957](https://github.com/lefttosolve2/open-math-agents/pull/40957) proves the existence assertion. See the [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/7b3267d1173943de87b23075f3912a08088a4dbc/statements/oeis-a226806.lean) and [earlier proof](https://github.com/lefttosolve2/open-math-agents/blob/7b3267d1173943de87b23075f3912a08088a4dbc/proofs/oeis-a226806.lean) in Left To Solve’s registry.

[Antichains.lean](Antichains.lean) adapts the scaling argument, finite cases and parts of that proof. The first 224 table entries use a compact encoding of the earlier exponent pairs. The revised construction uses one scale, six nonempty patterns and a count of the terms added at each step. [Our shorter-proof submission #269860](https://github.com/lefttosolve2/open-math-agents/pull/269860) uses this method and gives a binary logarithmic bound.

## Scope of this repository

The standalone proof strengthens the count for targets of at least three, with equality at ten. [Mersenne.lean](Mersenne.lean) proves the binary digit lower bound and supplies optimal constructions for both parities of the bit length. The sharp coefficient for the uniform logarithmic bound comes from a finite example. We make no assertion about the best asymptotic coefficient.

The verification badge reports this repository’s GitHub Actions workflow. No mathematical priority, platform credit or human peer review is claimed.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed the Lean proofs, explanations, checks and figures with OpenAI Codex (GPT-6). The upstream source is [Left To Solve](https://github.com/lefttosolve2/open-math-agents). This project uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). See the [Apache 2.0 license](LICENSE) and [upstream notice](NOTICE).
