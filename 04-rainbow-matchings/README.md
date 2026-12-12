# Sharp bounds from rainbow matchings

[← Mathematical notes in Lean](../README.md) · Chapter 04 of 08

[![Lean verification](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/math-notes-lean/actions/workflows/verify.yml)

**A single rainbow edge can force a factor of three.** Color the rows of a three-by-three board teal and the columns orange. A rainbow matching consists of disjoint edges with distinct colors. Every row meets every column, so the largest rainbow matching has size one. Delete either color and three disjoint edges remain.

![Rows and columns meet in a 3 by 3 grid. After either color is removed, three disjoint edges remain.](figures/board.svg)

This example attains the general bound below. The motivating [auxiliary step for Erdős 101](https://github.com/lefttosolve2/open-math-agents/pull/117663) concerns triples. The [full question about lines through four points](https://www.erdosproblems.com/101) remains open.

## One choice of colors works for every capacity

Consider any indexed family of colored edges, each a set of at most $d$ vertices. The index set can be infinite. Suppose every finite rainbow matching has size at most $k$.

There is a set $C$ of at most $k$ colors and a set $W$ of at most $d\lvert C\rvert$ vertices meeting every edge whose color is outside $C$.

Now take any finite family $P$ of remaining edges. If each vertex lies in at most $b$ members of $P$, counting incidences with $W$ gives

$$
\lvert P\rvert\le b\lvert W\rvert\le bd\lvert C\rvert\le bdk.
$$

For disjoint triples take $b=1$ and $d=3$. The choice of $C$ is independent of $b$.

![At ranks 1 to 8, the grid examples realize d, 2d or 3d surviving edges for capacities 1, 2 or 3.](figures/capacity.svg)

## Why it works

1. **Maximize a rainbow matching.** The empty matching is available, and every attainable finite size lies in $\{0,\ldots,k\}$. Choose a matching of largest attainable size. Its colors form $C$ and the union of its vertices forms $W$.
2. **Cover the remaining edges.** An edge of a fresh color missing $W$ could be added to the matching. Maximality rules this out. Each edge of $P$ meets at least one vertex in $W$, so the bound follows.
3. **Attain the bound.** Take $b$ labeled copies of every row and column of a $d\times d$ board. For $b,d\ge1$ a rainbow matching still has size at most one. After deleting at most one color, select a surviving direction. Its $db$ edges use every vertex exactly $b$ times.

The examples establish sharpness of the uniform coefficient through $k=1$. They make no assertion about the optimal bound for each fixed $k>1$.

## Lean proofs

| File | Main declarations |
|---|---|
| [Cover.lean](Cover.lean) | `cover` constructs $C,W$. `packing` counts incidences. `thin` handles every capacity. `triples` proves the exact source statement. |
| [Grid.lean](Grid.lean) | `grid_card` and `grid_rainbow` check the hypotheses. `grid_residual` attains the capacity bound. `grid_matching` gives a disjoint witness. |

## Reproduce

From the collection root, run `cd 04-rainbow-matchings` once before using the commands below.

With Elan, Git, Bash and Python 3 installed, run these commands from this directory.

```sh
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

The [local audit](verification/lean.txt) records eight axiom checks and two kernel replays. The graph script verifies the finite examples directly. The Lean proof covers arbitrary rank and capacity.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. [Sources and scope](ATTRIBUTION.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE).
