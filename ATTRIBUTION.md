# Sources and verification

## Problem

The original questions appear in [A339883](https://oeis.org/A339883) and concern the four-term progressions from [A050498](https://oeis.org/A050498). Ordinary equal-totient pairs six apart are studied in [A179188](https://oeis.org/A179188). The prime restrictions are specific to the proposed reduction.

Sudharsan Rajendiran wrote the [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/32210f69717de44efbf5b21e57bcaf801604b723/statements/oeis-a339883.lean). The second [reduction](https://github.com/lefttosolve2/open-math-agents/blob/32210f69717de44efbf5b21e57bcaf801604b723/reductions/oeis-a339883.R2.lean) isolates a divisibility question. @josephabickel contributed [the next reduction](https://github.com/lefttosolve2/open-math-agents/blob/32210f69717de44efbf5b21e57bcaf801604b723/reductions/oeis-a339883.R2.H2.R1.lean#L134-L138) under [receipt 23268](https://lefttosolve.com/r/23268). The counterexample concerns only its hypothesis H2. The implication proved in that reduction remains logically valid.

The search builds on [KishanBagaria’s modulo-nine observation](https://github.com/lefttosolve2/open-math-agents/pull/214638). Relevant earlier work by Interne52105110 includes a [finite check](https://github.com/lefttosolve2/open-math-agents/pull/214048) and [conditions on repeated factors](https://github.com/lefttosolve2/open-math-agents/pull/222393). The [derivation](Search.md) explains why the search compares four prime factors against two.

## Checks and reproducibility

- The standalone project retains exactly the five lines defining H2 in its original namespace. Its only changes to the dependency are targeted imports, attribution and omission of unrelated declarations. No parent conjecture is assumed in the disproof.
- The [standalone log](verification/lean.txt) covers the two modules in this project. The audit requires all eight listed results to depend only on the usual Lean axioms for propositional extensionality, classical choice and quotient soundness.
- The [upstream log](verification/upstream.txt) comes from an additional local run using both complete upstream reductions and the [official guard](https://github.com/lefttosolve2/open-math-agents/blob/32210f69717de44efbf5b21e57bcaf801604b723/tools/oma_guard.lean). The original statement dependency used targeted Mathlib imports, with its definitions and declaration unchanged. The guard checked the negation of the exact H2 declaration. The kernel replay used the resulting module, Check339883. This is a local check, without a platform verdict.
- [Lucas’s criterion in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LucasPrimality.lean) certifies the large factor. All computations supporting the proof are checked in Lean. The Python search and chart are independent of the formal verification.

## Authorship and license

Samir Kahvedzic directed the work. OpenAI Codex developed the search, found the witness, constructed the Lean disproof, wrote the exposition and generated the chart. The project makes no claim to priority, minimality, human peer review or platform credit.

The source is distributed under [Apache 2.0](LICENSE). The original [Left To Solve notice](NOTICE) is included.
