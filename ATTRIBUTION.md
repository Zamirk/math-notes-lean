# Sources and scope

## Sequence and conjectures

- [A354790](https://oeis.org/A354790) defines the squarefree Two-Up sequence. Rémy Sigrist’s [table](https://oeis.org/A354790/b354790.txt) agrees with all 10,000 terms generated locally. Michael De Vlieger’s plots on that entry suggest an analogue of [A090252, Conjecture 3](https://oeis.org/A090252). The present proof addresses the squarefree variant only.
- [Thomas Scheuerle’s note](https://oeis.org/A354790/a354790_7.txt) discusses the number of prime factors. [The Binary Two-Up Sequence](https://arxiv.org/abs/2209.04108) concerns a different sequence.
- [A355895](https://oeis.org/A355895) and [A355896](https://oeis.org/A355896) concern multiples of 2 and 3. [A355897](https://oeis.org/A355897) records the first nonprime multiple of each prime. The composite occurrence theorem guarantees existence, without identifying every first index.

## Earlier formal work

[Sudharsan Rajendiran’s statement](https://github.com/lefttosolve2/open-math-agents/blob/656263605fe74a6d743dcf89f5654c6294e3f898/statements/oeis-a355895.lean) encodes the greedy rule and the positions of even terms.

[PR #162203 by @jh005479-sudo](https://github.com/lefttosolve2/open-math-agents/pull/162203) gives a separate argument that **every prime divides infinitely many terms**. Since the terms are distinct, this also implies that every prime has a composite multiple in the sequence. That qualitative existence claim already has a proof in the earlier submission. Our comparison concerns the exact eventual return time and an explicit upper bound on the waiting time.

[FahadSirafy’s PR #249717](https://github.com/lefttosolve2/open-math-agents/pull/249717) supplies the central proof for 2 and 3. In the [earlier forced step](https://github.com/lefttosolve2/open-math-agents/blob/656263605fe74a6d743dcf89f5654c6294e3f898/proofs/oeis-a355895.lean#L1045-L1070), the returning prime is at most 3. [PR #259938 by deetilya](https://github.com/lefttosolve2/open-math-agents/pull/259938) brought the A355895 proof into the registry. The [pinned source](https://github.com/lefttosolve2/open-math-agents/blob/656263605fe74a6d743dcf89f5654c6294e3f898/proofs/oeis-a355895.lean) includes the data structures, kernel-checked numerical certificates, induction on the number of factors, prime supply estimates and the lifting argument. Most of the code in TwoUp.lean is from that file. The original source notices, including the attribution for Mathlib’s Chebyshev estimates, are retained.

## Changes

[TwoUp.lean](TwoUp.lean) extracts the sequence definitions, uses targeted imports, exposes five helper lemmas to the extension, and states the original target explicitly. It replaces 191 lifted sieve computations with a common extension theorem. [PR #267507](https://github.com/lefttosolve2/open-math-agents/pull/267507) proposes just the shorter proof of the existing A355895 target. The two length figures in the README use the platform counter on the original and submitted files. First-solve attribution remains with the earlier contributors.

[EveryPrime.lean](EveryPrime.lean) extends the argument with a prime-dependent cutoff. It uses the earlier supply, shape and spacing results to force any eligible prime below the scale bound, obtains an occurrence window, and proves the precise eventual pattern and corollaries. The displayed constants are sufficient bounds. The experimental plots use freshly calculated terms.

Samir Kahvedzic directed this work. OpenAI Codex developed the extension and the shorter argument, produced the exposition and code, and ran the verification. An additional AI review compared the theorem with the prior code and checked the numerical data. No claim is made to mathematical priority, human peer review or platform credit.

The Lean and Python sources use [Apache 2.0](LICENSE). See the [upstream notice](NOTICE).
