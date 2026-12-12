# Sources and scope

The real-size implication appears as the [second hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/8e1c78702087a04e5e7a0d3742a50ef85046b76e/reductions/Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R2.H1.R1.lean#L16-L21) of [@bennybuoy's reduction #93345](https://github.com/lefttosolve2/open-math-agents/pull/93345) for a variant of [Erdős 142](https://www.erdosproblems.com/142). In this repository `ProgressionCutoff.densityThreshold` spells out the original proposition, with $e=1/B$ and $c=A^{-1/B}/2$ as witnesses.

[@xor2k's related proof #176951](https://github.com/lefttosolve2/open-math-agents/pull/176951) addresses an integer size variable with $1+\log(N/s)$ and uses exponent $1/(2B)$. The present statement uses $\log(2N/s)$ and real $s$. These differences matter for the exact finite criterion. The argument here inverts the threshold and proves necessity and sufficiency for every positive pair $(c,e)$.

The [platform submission](https://github.com/lefttosolve2/open-math-agents/pull/269288) covers this auxiliary step. The badge reports verification of this repository. No claim of platform credit, mathematical priority or human peer review is intended.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed the formalization and figures with OpenAI Codex (GPT-6), including proof search, implementation, review and writing. The source statement is from [Left To Solve](https://github.com/lefttosolve2/open-math-agents). The code uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). See the [Apache 2.0 license](LICENSE) and [notice](NOTICE).
