# Sources and authorship

## Sequence and questions

- [A109812](https://oeis.org/A109812) records the greedy sequence, the permutation argument and Rémy Sigrist’s ordering observation for submasks. David Broadhurst described the questions about the two ratios in 2022.
- [A352920](https://oeis.org/A352920) discusses the two neighbours. [A352921](https://oeis.org/A352921) is the successor quotient. The tables here were generated from the greedy rule.
- The [Left To Solve parent](https://lefttosolve.com/p/oeis-a109812) asks for more than the excursion property. Its [step R2.H2](https://lefttosolve.com/p/oeis-a109812.R2.H2) is the statement submitted in [PR #267238](https://github.com/lefttosolve2/open-math-agents/pull/267238).

## Lean sources

The following files are pinned to the upstream revision used to check the submission.

- [Statement by @Dugongue](https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/statements/oeis-a109812.lean). This project retains the sequence definitions.
- [Reduction by @JohannesDav](https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/reductions/oeis-a109812.R2.lean). We use the prefix lemmas and H2 statement.
- [Earlier proof by @JohannesDav](https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/proofs/oeis-a109812.R2.H2.lean), merged via [PR #260273](https://github.com/lefttosolve2/open-math-agents/pull/260273). This is the first solution to the step. We retain or adapt the elementary permutation lemmas, rank obstruction, guarded masks and encoding lemmas.

## Changes and limitations

Samir Kahvedzic directed this work. OpenAI Codex developed the Lean changes, wrote the exposition, ran the checks and generated the figures. The standalone file combines the relevant material with targeted imports and omits the parent conjecture. The shorter proof uses a decreasing chain of immediate successors. The additional quantitative theorem applies the earlier counting method to successors and identifies where the maximum occurs.

The counts of 13,656 and 7,319 apply to the two platform proof files using [the platform counter](https://github.com/lefttosolve2/open-math-agents/blob/0866cc72316c183c714b078d9b94d72a63147257/tools/prooflen.py). The standalone file also includes dependencies and the quantitative bound. No claim of mathematical priority, platform credit or human peer review is made.

See the [Apache 2.0 license](LICENSE) and [upstream notice](NOTICE).
