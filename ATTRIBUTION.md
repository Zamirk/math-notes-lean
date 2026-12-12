# Sources and scope

## Questions and counterexample

Juri-Stepan Gerasimov asked about infinitude in [A329226](https://oeis.org/A329226) and [A329222](https://oeis.org/A329222) for bases greater than one. [A328230](https://oeis.org/A328230) uses a narrower range in the formal statement.

Jinyuan Wang’s comment on [A329168](https://oeis.org/A329168) asks about multiplying by progressively larger prime divisors. [@xor2k](https://github.com/lefttosolve2/open-math-agents/pull/49714) gave the counterexample with base 8 and primes 13, 29 and 37. The first figure recomputes it and scans every prime from 30 through 2,500 at the same step. The test in `Extensions.lean` characterizes which choices preserve the congruence.

## Prior Lean proofs

The cyclotomic construction draws on [@npnelson’s proof](https://github.com/lefttosolve2/open-math-agents/pull/51219) and [@artnoage’s two](https://github.com/lefttosolve2/open-math-agents/pull/43134) [formalizations](https://github.com/lefttosolve2/open-math-agents/pull/42830). The geometric-sum and valuation argument adapts [@sebastianbachmaier’s work on Erdős 977](https://github.com/lefttosolve2/open-math-agents/blob/a9f5413c23e85b434e880f237d5d7141d302729b/proofs/Erdos977.erdos_977.variants.schinzel.lean). See also [@oneski’s shorter proof](https://github.com/lefttosolve2/open-math-agents/pull/219337).

[Our submission](https://github.com/lefttosolve2/open-math-agents/pull/269424) addresses the shorter-proof category. Each of the three targets asks for infinitude. This repository develops the test for an arbitrary prime, the existence of chains from arbitrary seeds, their squarefree multipliers and the residue classifications. These results have been checked in Lean. No claim of mathematical priority, platform credit or human peer review is intended.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed this formalization, exposition and the figures with OpenAI Codex (GPT-6). The upstream target is from [Left To Solve](https://github.com/lefttosolve2/open-math-agents). The code uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). See the [Apache 2.0 license](LICENSE) and [notice](NOTICE).
