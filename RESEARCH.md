# Mathematical notes · Research notes

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

[Overview](README.md) · [Illustrated PDF](Mathematical-notes.pdf) · [Reproduce the results](#reproduce-the-results) · [Sources and authorship](ATTRIBUTION.md)

What follows a block of ones? When must a prime reappear? Two greedy rules lead to the first questions. The later chapters ask where bounds are sharp and where a proposed rule fails.

Chapters 3 and 4 prove auxiliary estimates. Chapters 5 and 6 give counterexamples with carefully limited scope. The final pair studies representations by sums and extensions by prime factors.

## Contents

| Chapter | Question | Lean |
|---|---|---|
| [01 · After a run of ones](#01-greedy-bits) | How large is the multiplier after an all-ones term? | [Proof](01-greedy-bits/GreedyBits.lean) |
| [02 · Squarefree Two-Up](#02-squarefree-two-up) | When must a prime appear again? | [Proof](02-squarefree-two-up/EveryPrime.lean) |
| [03 · Density thresholds](#03-density-estimates) | Which coefficient works at the limiting exponent? | [Proof](03-density-estimates/Threshold.lean) |
| [04 · Rainbow matchings](#04-rainbow-matchings) | How many edges can survive deleting a few colours? | [Proof](04-rainbow-matchings/Cover.lean) |
| [05 · Pandigital ratios](#05-pandigital-ratios) | Does the proposed ratio give the most pairs? | [Proof](05-pandigital-ratios/Pandigital.lean) |
| [06 · Equal totients six apart](#06-equal-totients) | Can two odd numbers six apart pass the prime test and still tie? | [Proof](06-equal-totients/TotientPair.lean#L85) |
| [07 · Divisibility antichains](#07-sun-antichains) | How many terms are needed for a Mersenne number? | [Proof](07-sun-antichains/Mersenne.lean) |
| [08 · Gerasimov’s congruence](#08-gerasimov-chains) | Which prime multipliers preserve a solution? | [Proof](08-gerasimov-chains/Extensions.lean) |

Each chapter links to its Lean statement, verification log and sources. The plots illustrate the arguments. The Lean proofs establish the stated theorems. Formal verification alone establishes neither priority nor human peer review.

<a name="01-greedy-bits"></a>

## 01 · After a run of ones

[Chapter](01-greedy-bits/README.md) · [Lean proof](01-greedy-bits/GreedyBits.lean) · [Data and figures](01-greedy-bits/figures) · [Verification log](01-greedy-bits/verification/lean.txt) · [Sources](01-greedy-bits/ATTRIBUTION.md)

Start with 1. Each time, write down the smallest unused positive integer that shares no 1-bits with the previous term. The sequence begins $1,2,4,3,8,5,\ldots$.

The value $2^n-1$ has every one of its first $n$ bits set. Its immediate successor must therefore be a multiple of $2^n$. **How large does the multiplier get?**

For example, $1023$ first appears at position $3555$. The next term is $11264 = 11\cdot 1024$. So the multiplier for $n=10$ is $11$.

### Result

Let $a$ be [A109812](https://oeis.org/A109812). For $n\ge1$, let $s$ be the unique position with $a(s)=2^n-1$ and define $p(n)=a(s+1)/2^n$, the sequence [A352921](https://oeis.org/A352921).

**The multiplier tends to infinity.** The [quantitative theorem](01-greedy-bits/GreedyBits.lean#L677) gives a square-root lower bound. For every integer $H\ge 0$,

$$
n\ \ge\ (2H+2)^2+1 \quad\Longrightarrow\quad p(n)\ \ge\ H.
$$

For instance, this guarantees $p(n)\ge 10$ for every $n\ge485$. The bound is conservative. The exact values below exceed 10 much earlier.

![Exact integer quotients for one to sixteen bits, from 1 to 17.](01-greedy-bits/figures/successors.svg)

The calculation illustrates the problem. The [Lean proof](01-greedy-bits/GreedyBits.lean#L404) establishes divergence independently of these values. We make no claim that the quotient is monotone or grows linearly.

### Why the successor matters

For fixed $n$, start with the all-ones value. Clear one low bit at a time. Every resulting mask appears earlier in the sequence. Its immediate successor is also smaller, because the greedy rule could have chosen the later successor at the earlier position.

![Ten related masks in a ten-bit example. As the low bits clear, successor values strictly decrease from 11264 to 87.](01-greedy-bits/figures/chains.svg)

The [elementary proof](01-greedy-bits/Proof.md#one-chain) combines this ordering with a restriction on remainders. The [quantitative proof](01-greedy-bits/Proof.md#all-subsets) uses a counting argument adapted from [JohannesDav’s earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/260273).

### Scope and credit

[PR #267238](https://github.com/lefttosolve2/open-math-agents/pull/267238) proposes the elementary proof for **one previously solved step** of the A109812 problem. The official count drops from 13,656 to 7,319 characters. JohannesDav retains first-solve credit. The quantitative result on $p(n)$ is a separate theorem in this chapter.

The full [A109812 conjecture](https://lefttosolve.com/p/oeis-a109812) includes a linear upper bound for $a(s)$. That bound remains outside this proof. The stronger conjectures about the maximum of two neighbours in [A352920](https://oeis.org/A352920) and [A352923](https://oeis.org/A352923) also remain outside it.

### Two bounds from the same ordering

Write $F(x)$ for the value immediately after $x$ in A109812. A **submask** of $x$ has its 1-bits among those of $x$. For example, $1010_2$ is a submask of $1110_2$.

#### Order

Every positive integer occurs exactly once. To see existence, first note that until a power of two appears, all visited terms are smaller. That power stays eligible while this is true. Distinctness therefore forces it to appear. Once all positive integers below $x$ have appeared, wait for a fresh power of two above $x$. If $x$ is still missing, it must come next. This is the induction in [visits_every_positive](01-greedy-bits/GreedyBits.lean#L220).

If $x$ is a proper positive submask of $z$, then $x$ occurs before $z$. Otherwise, at the time $z$ was chosen, the smaller $x$ would have been eligible. They cannot be adjacent since they share a bit.

The crucial second observation is

$$
F(x)<F(z).
$$

At the position of $x$, the future value $F(z)$ is unused. It is disjoint from $z$, hence disjoint from $x$. The greedy choice gives $F(x)\le F(z)$ and distinctness makes this strict. Lean proves both assertions in [ordered](01-greedy-bits/GreedyBits.lean#L262).

#### One chain

Fix $M=2^n$. For $0\le r<n$ define

$$
X_r=M-2^r,\qquad Y_r=F(X_r).
$$

The masks lose one bit at each step. The successors therefore decrease strictly. Only the lowest $r$ bits of $Y_r$ can be set below bit $n$, giving

$$
Y_r\bmod M<2^r.
$$

Put $d=2^r$. Whenever $r+d<n$, the next $d$ decreases cost at least $d$ units. Writing $Y_r=qM+b$, with $0\le b<d$, we obtain

$$
Y_{r+d}\le Y_r-d<qM.
$$

Each move $r\mapsto r+2^r$ decreases the quotient by at least one. After $H$ moves, the final quotient is still nonnegative. Thus the initial quotient is at least $H$ whenever $n$ exceeds the final index. [Growth](01-greedy-bits/GreedyBits.lean#L358) formalizes this induction.

- Starting at $r=0$ gives divergence of $p(n)$.
- Starting at $r=1$ gives a large term strictly **before** $2^n-1$. Indeed the mask $M-2$ appears earlier and cannot be adjacent to $M-1$. This proves [step R2.H2](01-greedy-bits/GreedyBits.lean#L381).

The threshold for the first argument increases quickly. From $0$ the successive indices are $1,3,11,2059,\ldots$.

#### All subsets

This argument adapts [JohannesDav’s rank estimate](https://github.com/lefttosolve2/open-math-agents/pull/260273). The earlier application encoded predecessors of masks. Here we encode successors and use their strict ordering to locate a large value at a specified position.

Set $n=k+1$. Leave the top bit $k$ set, and remove any subset $S$ of the other $k$ bits from the all-ones value. Write $w(S)$ for the immediate successor. Then

1. $S\subsetneq T$ implies $w(T)<w(S)$. In particular $w(\varnothing)$ is largest.
2. Bit $k$ of $w(S)$ is zero. Its set $L(S)$ of lower 1-bits is contained in $S$.
3. The pair $(c(S),L(S))$, with $c(S)=\lfloor w(S)/2^{k+1}\rfloor$, uniquely determines $w(S)$ and hence $S$.

Suppose $p(k+1)<H$. The first property restricts all quotients to $H$ possible values. For each fixed quotient, sets with $L(S)=S$ form an antichain. Indeed, strict inclusion would increase the encoded integer while decreasing the successor.

Assume $k\ge(2H+2)^2$. At rank $r\le 2H$, the number of sets with $L(S)\ne S$ is at most

$$
H\sum_{j<r}\binom{k}{j}\le \frac12\binom{k}{r}.
$$

The first inequality uses injectivity of the encoding. The second follows by induction from $\binom{k}{j+1}\ge (2H+1)\binom{k}{j}$ for $j<2H$. Consequently the $H$ antichains cover at least half of each of the first $2H+1$ ranks. Their total normalized weight is at least $(2H+1)/2>H$, contradicting the Lubell–Yamamoto–Meshalkin inequality, which bounds each antichain’s weight by one.

The [rank obstruction](01-greedy-bits/GreedyBits.lean#L527) and [its application to successors](01-greedy-bits/GreedyBits.lean#L677) give $p(k+1)\ge H$.

#### What the computation checks

The visited values together with zero are closed under taking submasks. To find the least eligible integer, decide each bit from high to low. Try clearing it and filling every permitted lower bit. If that largest completion has already appeared, every other completion with the same prefix has appeared too. Otherwise the branch contains an unused candidate. The next unseen power of two supplies a finite initial range.

The Python code checks this closure after each insertion. A separate direct scan checks the initial segment. Neither algorithm is used by Lean.

**Lean files** · [Audit.lean](01-greedy-bits/Audit.lean) · [GreedyBits.lean](01-greedy-bits/GreedyBits.lean)

**Reproduce the figures** · [check.py](01-greedy-bits/check.py) · [Instructions](01-greedy-bits/README.md) · [Back to contents](#contents)

<a name="02-squarefree-two-up"></a>

## 02 · Squarefree Two-Up

[Chapter](02-squarefree-two-up/README.md) · [Lean proof](02-squarefree-two-up/EveryPrime.lean) · [Data and figures](02-squarefree-two-up/figures) · [Verification log](02-squarefree-two-up/verification/lean.txt) · [Sources](02-squarefree-two-up/ATTRIBUTION.md)

In the squarefree Two-Up sequence [A354790](https://oeis.org/A354790), write down the smallest unused positive squarefree integer coprime to the preceding $\lfloor n/2\rfloor$ terms at position $n$. The sequence starts with $1,2,3,5,7,11,6,13,\ldots$

**Fix any prime $p$. Eventually, whenever $p$ divides the term at position $r$, its next appearance is exactly at $2r+1$.** The window rule forbids any earlier return. The theorem shows that eventually the sequence never waits longer.

[Earlier work](https://github.com/lefttosolve2/open-math-agents/pull/162203) shows that each prime returns infinitely often. [Exact schedules for 2 and 3](https://github.com/lefttosolve2/open-math-agents/pull/249717) were also known. The theorem here gives an exact eventual schedule and a sufficient cutoff for **every** prime in the squarefree sequence.

For example, the first occurrences of 5 are at positions $4,14,29,59,119,239,\ldots$ Adding one gives $5,15,30,60,120,240,\ldots$ After a delay, the visible values double.

![Occurrences of the first ten primes among 10,000 terms, on a log scale of the shifted index.](02-squarefree-two-up/figures/returns.svg)

The chart records a finite experiment. The proof gives a conservative bound for all primes. It does not locate the earliest start of the doubling pattern.

### The exact theorem

Set $T(p)=(200000+60000p)^2$. Write $a(n)$ for the term at index $n$, starting at 1. For every prime $p$, there is an index $b$ with

$$
\left\lfloor T(p)/2\right\rfloor < b \le T(p)+1
$$

such that for **every** $n\ge b$,

$$
p\mid a(n)\quad\Longleftrightarrow\quad
n+1=(b+1)2^k\ \text{ for some integer } k\ge0.
$$

This proves the eventual doubling pattern for the **squarefree** sequence. The related [A090252](https://oeis.org/A090252) allows nonsquarefree values and has a different rule.

| Lean result | Meaning |
|---|---|
| [First return](02-squarefree-two-up/EveryPrime.lean#L114) | For $p\mid a(r)$ and $2r+1\ge T(p)$, the next occurrence is $2r+1$. |
| [Every prime](02-squarefree-two-up/EveryPrime.lean#L134) | The shifted indices eventually form exactly one geometric progression. |
| [Composite occurrence](02-squarefree-two-up/EveryPrime.lean#L172) | Every prime divides a nonprime term by index $T(p)+1$, establishing existence of the indices in [A355897](https://oeis.org/A355897). |
| [Separation](02-squarefree-two-up/EveryPrime.lean#L185) | Two distinct primes cannot share an index $i$ once $2i+1$ reaches both cutoffs. |
| [Odd indices](02-squarefree-two-up/EveryPrime.lean#L195) | All occurrences of a fixed prime at indices greater than its cutoff have odd indices. |

### Building on the earlier proof

[FahadSirafy’s proof](https://github.com/lefttosolve2/open-math-agents/pull/249717) treats 2 and 3. It supplies the shape of the terms, a finite certificate, and the estimates that make the extension possible. [EveryPrime.lean](02-squarefree-two-up/EveryPrime.lean) gives an explicit prime-dependent bound and forces a free prime back into the sequence without assuming a previous occurrence.

The [separate submission for A355895](https://github.com/lefttosolve2/open-math-agents/pull/267507) shortens the proof about **2** by replacing 191 individual sieve derivations with [one extension lemma](02-squarefree-two-up/TwoUp.lean#L1470). Its counted length falls from 172,101 to 137,052 characters. The general theorem is published here separately from that submission.

### Why each prime must return

Let $a(n)$ be the squarefree Two-Up sequence. Each term is new, squarefree and coprime to the last $\lfloor n/2\rfloor$ terms. The least eligible positive integer is selected.

#### The earliest possible return

Suppose $p$ divides $a(r)$. At any position $j$ with $r<j\le 2r$, the exclusion window still contains position $r$. So $p$ cannot occur again until $2r+1$. The question is whether it can be delayed beyond that point.

Write $n=2r+1$. Call a prime **free** at $n$ if it divides none of $a(r+1),\ldots,a(2r)$. Our main lemma [take_free](02-squarefree-two-up/EveryPrime.lean#L45) says that for

$$
n\ \ge\ T(p)=(200000+60000p)^2,
$$

every free $p$ must divide $a(n)$. This also forces a return if we have no information about the term at $r$.

#### Ingredients from the earlier proof

[The earlier argument](https://github.com/lefttosolve2/open-math-agents/pull/249717) proves that each term is 1, a prime or a product of two primes. This rests on an explicit calculation through 100,000 followed by induction. [shape_all](02-squarefree-two-up/EveryPrime.lean#L21) makes this fact available for every position.

For a sufficiently large $n$, choose $X$ with $\pi(X)=n$ and set

$$
U=\lfloor\sqrt{X}\rfloor+1,\qquad C=\lfloor X/13\rfloor,\qquad H=7U .
$$

Since $n\le X+1\le U^2$, the assumed cutoff gives $U\ge200000+60000p$. The existing [bounds on the scales](02-squarefree-two-up/TwoUp.lean#L2024) give $76U^2\le1000C$. The [prime estimates](02-squarefree-two-up/TwoUp.lean#L2053) and [supply bound](02-squarefree-two-up/TwoUp.lean#L2107) allow three conclusions.

1. For a free prime $p$, there is a second prime $q\le H$ making $pq$ eligible. Thus $a(n)\le pH$. The [supply lemma](02-squarefree-two-up/TwoUp.lean#L899) counts available partners, and [cheap](02-squarefree-two-up/TwoUp.lean#L989) applies greediness.
2. At most one free prime $q$ satisfies $qH\le C$. The [uniqueness lemma](02-squarefree-two-up/TwoUp.lean#L1012) shows how two such primes would force a repeated semiprime at earlier positions.
3. If the selected term is prime, it exceeds $C$. This follows from [prime_term_large](02-squarefree-two-up/TwoUp.lean#L695) and the upper bound on $\pi(C)$.

These are the main inputs inherited from the earlier work. The next comparison allows the prime $p$ to vary.

#### A uniform comparison

From $60000p\le U$ and $H=7U$ we have

$$
pH\le\frac7{60000}U^2 < C,\qquad
pH^3\le\frac{343}{60000}U^4
<\left(\frac{76}{1000}\right)^2U^4\le C^2 .
$$

Lean proves the needed inequalities in [costs](02-squarefree-two-up/EveryPrime.lean#L33). Suppose the chosen value misses $p$.

- It cannot be 1, which has already appeared.
- A prime would exceed $C$, contradicting $a(n)\le pH\le C$.
- If $a(n)=xy$ with two prime factors, both are free and neither is $p$. Uniqueness forces $xH>C$ and $yH>C$. Consequently $xyH^2>C^2>pH^3$, again contradicting $a(n)\le pH$.

This proves that every free prime within the bound must occur.

#### From forced returns to a full description

Take $r=\lfloor T(p)/2\rfloor$. Either $p$ already occurs in the interval $(r,2r]$, or it is free and occurs at $2r+1$. We therefore have an index $b$ with $r<b\le T(p)+1$.

Starting at $b$, spacing rules out every return through $2b$. At $2b+1$, the prime is free, so it must return. Iteration gives all indices

$$
(b+1)2^k-1,\qquad k=0,1,2,\ldots
$$

after and including $b$. Spacing excludes any intermediate occurrence. [every_prime](02-squarefree-two-up/EveryPrime.lean#L134) proves both directions.

##### Further consequences

- The term at such a $b$ must be composite. If it were prime it would equal $p$, whereas the prime lower bound at this position already exceeds $p$.
- If two different primes occur together once both return estimates apply, each must return at the same next index. Both terms would have to be their product, violating distinctness.
- A hit at an even index $n>T(p)$ would make $p$ free at the preceding odd index $n-1$. Its forced appearance there contradicts spacing.

#### Verifying the prime counts

The proof of the earlier finite estimates uses 191 exact counts. A [single lemma](02-squarefree-two-up/TwoUp.lean#L1470) now extends a count at $u$ to the next endpoint $v$. It checks the interval size, the validity of the sieving primes and the number of surviving values in $(u,v]$. Lean checks all block computations in the kernel.

![The 191 independently verified prime counts divided by x over log x, plotted against the sieve endpoints.](02-squarefree-two-up/figures/prime-counts.svg)

The chart uses [exact counts](02-squarefree-two-up/figures/prime-counts.csv) computed again with an independent Python sieve. The comparison with $x/\log x$ illustrates the scale of the data. The proof uses the counts themselves.

**Lean files** · [Audit.lean](02-squarefree-two-up/Audit.lean) · [EveryPrime.lean](02-squarefree-two-up/EveryPrime.lean) · [TwoUp.lean](02-squarefree-two-up/TwoUp.lean)

**Reproduce the figures** · [experiment.py](02-squarefree-two-up/experiment.py) · [graphs.py](02-squarefree-two-up/graphs.py) · [Instructions](02-squarefree-two-up/README.md) · [Back to contents](#contents)

<a name="03-density-estimates"></a>

## 03 · Density thresholds

[Chapter](03-density-estimates/README.md) · [Lean proof](03-density-estimates/Threshold.lean) · [Data and figures](03-density-estimates/figures) · [Verification log](03-density-estimates/verification/lean.txt) · [Sources](03-density-estimates/ATTRIBUTION.md)

**Which density assumptions guarantee a count greater than $N$?** A factor of two determines whether the endpoint works. This Lean proof classifies every positive exponent and coefficient in a real-variable estimate from [a reduction of Erdős 142](https://github.com/lefttosolve2/open-math-agents/pull/93345).

### The result

Fix $A,B,c,e>0$. For all sufficiently large integers $N$, consider the implication for **every real** $s\le N$,

$$
N\exp(-c(\log N)^e)<s
\quad\Longrightarrow\quad
N<N^2\exp\!\left(-A\left(\log\frac{2N}{s}\right)^B\right).
$$

[`ProgressionCutoff.admissible`](03-density-estimates/Threshold.lean) proves that the implication eventually holds exactly for the following parameters.

| Exponent | Permitted coefficients |
|---|---|
| $e<1/B$ | Every $c>0$ |
| $e=1/B$ | $0<c<A^{-1/B}$ |
| $e>1/B$ | None |

For example, at $A=4$ and $B=2$ the largest possible exponent is $1/2$. With this exponent, $c=1/4$ works eventually and $c=1/2$ fails. All logarithms are natural.

![For A of 4 and B of 2 the candidate cutoff with coefficient 1/4 crosses the exact curve at density one half. Coefficient 1/2 always gives half the required threshold.](03-density-estimates/figures/crossing.svg)

### Why equality fails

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

![For exponent 1/4 the maximum coefficient grows without bound. At exponent 1/2 it tends to one half from below. At exponent 3/4 it tends to zero.](03-density-estimates/figures/coefficients.svg)

### What this proves for arithmetic progressions

The [source reduction](https://github.com/lefttosolve2/open-math-agents/blob/8e1c78702087a04e5e7a0d3742a50ef85046b76e/reductions/Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R2.H1.R1.lean) asks for coefficients that make a proposed lower bound on progressions exceed $N$. At most $N$ progressions can have common difference zero. Exceeding $N$ would force a nonconstant progression.

The estimate here supplies the analytic implication. The separate hypothesis that enough progressions exist in the first place remains outside this proof. The result does not resolve [Erdős 142](https://www.erdosproblems.com/142).

**Lean files** · [Audit.lean](03-density-estimates/Audit.lean) · [Threshold.lean](03-density-estimates/Threshold.lean)

**Reproduce the figures** · [graphs.py](03-density-estimates/graphs.py) · [Instructions](03-density-estimates/README.md) · [Back to contents](#contents)

<a name="04-rainbow-matchings"></a>

## 04 · Rainbow matchings

[Chapter](04-rainbow-matchings/README.md) · [Lean proof](04-rainbow-matchings/Cover.lean) · [Data and figures](04-rainbow-matchings/figures) · [Verification log](04-rainbow-matchings/verification/lean.txt) · [Sources](04-rainbow-matchings/ATTRIBUTION.md)

**A single rainbow edge can force a factor of three.** Color the rows of a three-by-three board teal and the columns orange. A rainbow matching consists of disjoint edges with distinct colors. Every row meets every column, so the largest rainbow matching has size one. Delete either color and three disjoint edges remain.

![Rows and columns meet in a 3 by 3 grid. After either color is removed, three disjoint edges remain.](04-rainbow-matchings/figures/board.svg)

This example attains the general bound below. The motivating [auxiliary step for Erdős 101](https://github.com/lefttosolve2/open-math-agents/pull/117663) concerns triples. The [full question about lines through four points](https://www.erdosproblems.com/101) remains open.

### One choice of colors works for every capacity

Consider any indexed family of colored edges, each a set of at most $d$ vertices. The index set can be infinite. Suppose every finite rainbow matching has size at most $k$.

There is a set $C$ of at most $k$ colors and a set $W$ of at most $d\lvert C\rvert$ vertices meeting every edge whose color is outside $C$.

Now take any finite family $P$ of remaining edges. If each vertex lies in at most $b$ members of $P$, counting incidences with $W$ gives

$$
\lvert P\rvert\le b\lvert W\rvert\le bd\lvert C\rvert\le bdk.
$$

For disjoint triples take $b=1$ and $d=3$. The choice of $C$ is independent of $b$.

![At ranks 1 to 8, the grid examples realize d, 2d or 3d surviving edges for capacities 1, 2 or 3.](04-rainbow-matchings/figures/capacity.svg)

### Why it works

1. **Maximize a rainbow matching.** The empty matching is available, and every attainable finite size lies in $\{0,\ldots,k\}$. Choose a matching of largest attainable size. Its colors form $C$ and the union of its vertices forms $W$.
2. **Cover the remaining edges.** An edge of a fresh color missing $W$ could be added to the matching. Maximality rules this out. Each edge of $P$ meets at least one vertex in $W$, so the bound follows.
3. **Attain the bound.** Take $b$ labeled copies of every row and column of a $d\times d$ board. For $b,d\ge1$ a rainbow matching still has size at most one. After deleting at most one color, select a surviving direction. Its $db$ edges use every vertex exactly $b$ times.

The examples establish sharpness of the uniform coefficient through $k=1$. They make no assertion about the optimal bound for each fixed $k>1$.

### Lean proofs

| File | Main declarations |
|---|---|
| [Cover.lean](04-rainbow-matchings/Cover.lean) | `cover` constructs $C,W$. `packing` counts incidences. `thin` handles every capacity. `triples` proves the exact source statement. |
| [Grid.lean](04-rainbow-matchings/Grid.lean) | `grid_card` and `grid_rainbow` check the hypotheses. `grid_residual` attains the capacity bound. `grid_matching` gives a disjoint witness. |

**Lean files** · [Audit.lean](04-rainbow-matchings/Audit.lean) · [Cover.lean](04-rainbow-matchings/Cover.lean) · [Grid.lean](04-rainbow-matchings/Grid.lean)

**Reproduce the figures** · [graphs.py](04-rainbow-matchings/graphs.py) · [Instructions](04-rainbow-matchings/README.md) · [Back to contents](#contents)

<a name="05-pandigital-ratios"></a>

## 05 · Pandigital ratios

[Chapter](05-pandigital-ratios/README.md) · [Lean proof](05-pandigital-ratios/Pandigital.lean) · [Data and figures](05-pandigital-ratios/figures) · [Verification log](05-pandigital-ratios/verification/lean.txt) · [Sources](05-pandigital-ratios/ATTRIBUTION.md)

**The ratio proposed in [MathOverflow 176028, Question 2](https://mathoverflow.net/questions/176028) fails in every base from 4 onward.** In base 4, doubling gives more pairs. In every base from 5 onward, tripling gives more pairs. Lean verifies these comparisons for all such bases.

A pandigital word in base $b$ uses each digit from $0$ to $b-1$ exactly once. A leading zero is allowed. Count the ordered pairs of words $(X,Y)$ such that $Y/X=r$, and call that count $M_b(r)$. As in the question, every rational ratio strictly between 1 and $b$ is eligible, including integers.

In base 4, for instance, $(0123)_4=27$ and $(0312)_4=54$. This is one of eight pairs at ratio 2. The proposed ratio $19/9$ has three pairs.

### The all-base theorem

The proposed ratio, written in terms of the base, is

$$
R_b=\frac{(b-2)b^b+1}{b^b-b^2+b-1}.
$$

We prove $M_b(R_b)\le b$ for $b\ge3$, while

$$
M_4(2)>4 \qquad\text{and}\qquad M_b(3)>b\quad (b\ge5).
$$

The [upper bound](05-pandigital-ratios/Pandigital/RatioBound.lean) uses the common digit sum. The [lower bound](05-pandigital-ratios/Proof.md) constructs families of words by fixing the carries and permuting the digits within three groups. [Small bases](05-pandigital-ratios/Pandigital/Small.lean) use explicit witnesses checked by Lean’s kernel. The [final comparison](05-pandigital-ratios/Pandigital.lean) checks that both ratios are eligible and proves the proposed ratio cannot maximize the count.

### Which ratios actually win?

The general maximum in Question 1 remains undetermined here. Two separate integer searches give unique winners in bases 3 through 10. **These exact maxima are computational results.** The Lean proof does not depend on either search.

![Counts of pairs at the winning and proposed ratios for bases 3 through 10, with the winning ratio shown below each base.](05-pandigital-ratios/figures/maxima.svg)

| Base | Winning ratio | Maximum pairs | Pairs at the proposal |
|---:|---:|---:|---:|
| 3 | 7/5 | 2 | 2 |
| 4 | 2 | 8 | 3 |
| 5 | 3 | 6 | 3 |
| 6 | 2 | 144 | 5 |
| 7 | 5/3 | 74 | 3 |
| 8 | 2 | 4,608 | 7 |
| 9 | 3 | 15,552 | 5 |
| 10 | 2 | 230,400 | 7 |

In base 2 the words have values 1 and 2, so no ratio is strictly between 1 and 2. In base 7, tripling disproves the proposal even though $5/3$ beats tripling. [How the searches exclude every other ratio](05-pandigital-ratios/Enumeration.md) · [Download the table](05-pandigital-ratios/figures/maxima.csv)

### Fixing the carries

[The question](05-pandigital-ratios/README.md) · [Lean comparison](05-pandigital-ratios/Pandigital.lean) · [Source history](05-pandigital-ratios/ATTRIBUTION.md)

We need one ratio with more pairs than the proposal. This lets us avoid finding the maximum.

#### 1. At most one proposed pair per index

Set $p=b-1$, $N=(b-2)b^b+1$ and $D=b^b-b^2+b-1$. Assume $b\ge3$ and $DY=NX$. The following argument adapts [Air-crypto’s divisibility observation](https://github.com/lefttosolve2/open-math-agents/issues/158308).

Every pandigital word is congruent to the digit sum $bp/2$ modulo $p$ because $b\equiv1\pmod p$. Thus $Y-(p-1)X\equiv Y+X\equiv0\pmod p$. Write $Y-(p-1)X=kp$. The identity $N-(p-1)D=p^3$ gives

$$
p^2 X=kD,\qquad p^2 Y=kN.
$$

The positive values of $X,D$ imply $k>0$. Also $(b+1)(b-2)-p^2=b-3\ge0$, so $(b+1)N>p^2 b^b$. Since $Y<b^b$, this forces $k\le b$. Each index determines both numbers, and each number determines its fixed-length word. This proves [the upper bound](05-pandigital-ratios/Pandigital/RatioBound.lean).

#### 2. Building many pairs at ratio three

Read digits from the units position upward. For each column we specify an input digit $x_i$, output digit $y_i$ and incoming carry $c_i$. We require

$$
3x_i+c_i=y_i+bc_{i+1},\qquad c_0=c_b=0.
$$

Multiplying by $b^i$ and summing cancels every carry term, leaving $3X=Y$. If each row covers every digit, both are pandigital. Recovering our choices from the input proves we count distinct pairs. [Carry.lean](05-pandigital-ratios/Pandigital/Carry.lean) proves this counting principle.

![Multiplication by three in base 14. The first five columns and three subsequent groups each finish with carry zero.](05-pandigital-ratios/figures/carries.svg)

For $b\ge12$, write $b=3m+r$ with $r=0,1,2$ and $m\ge4$. Each construction has three classes whose labels may be permuted independently. We write $u,v,w$ for the current labels from the three permutations. Arrows below show the incoming and outgoing carries.

##### Base 3m

Take three permutations of $0,\ldots,m-1$. For each of the $m$ positions in the permutations, append one triple of columns.

| Input | Output | Carry |
|---|---|---|
| $m+u$ | $3u$ | $0\to1$ |
| $2m+v$ | $3v+1$ | $1\to2$ |
| $w$ | $3w+2$ | $2\to0$ |

The input consists of three disjoint intervals. The output covers each residue class modulo three. There are $(m!)^3$ choices. [Lean proof](05-pandigital-ratios/Pandigital/Zero.lean)

##### Base 3m + 1

Take three permutations of $0,\ldots,m-2$. The three classes of ordinary columns are

| Class | Input | Output | Carry |
|---|---|---|---|
| A | $1+u$ | $4+3u$ | $1\to0$ |
| B | $m+2+v$ | $5+3v$ | $0\to1$ |
| C | $2m+2+w$ | $6+3w$ | $2\to2$ |

Use the following order.

1. Input $2m+1$ gives output 1 and carry 2. Place all the C columns here.
2. Input 0 gives output 2 and returns the carry to 0.
3. Place the first B column. While the carry is 1, use inputs $m+1,m$ with outputs $3,0$. Place the first A column.
4. Alternate the remaining B and A columns. The final carry is 0.

The four exceptional inputs fill the gaps between the three ordinary input intervals. Their outputs are exactly $0,1,2,3$ in some order. The ordinary outputs cover $4,\ldots,3m$. [Lean proof](05-pandigital-ratios/Pandigital/One.lean)

##### Base 3m + 2

First use the five inputs $1,m+1,2m+1,2m+2,0$. Their outputs are $3,1,0,4,2$. The carries, including the initial zero, are $0,0,1,2,2,0$.

Take three permutations of $0,\ldots,m-2$ and append these triples.

| Input | Output | Carry |
|---|---|---|
| $2m+3+u$ | $5+3u$ | $0\to2$ |
| $m+2+v$ | $6+3v$ | $2\to1$ |
| $2+w$ | $7+3w$ | $1\to0$ |

The remaining inputs cover exactly the unused intervals and the outputs cover $5,\ldots,3m+1$. The illustration above uses $m=4$ and increasing permutations. [Lean proof](05-pandigital-ratios/Pandigital/Two.lean)

#### 3. Comparing the counts

Each permutation can be recovered by reading its assigned input positions and subtracting the fixed offset. The last two constructions give $((m-1)!)^3$ choices each. The first gives at least as many. For $m\ge4$, $(m-1)!\ge m$ and $m^3>3m+2$. Thus the competing ratio has more than $b$ pairs. [Counting lemma](05-pandigital-ratios/Pandigital/Families.lean)

For $4\le b\le11$, [Small.lean](05-pandigital-ratios/Pandigital/Small.lean) supplies $b+1$ explicit pairs per base. Lean checks the digits, the arithmetic and distinctness. Base 4 uses doubling. Every other base uses tripling.

Both the proposed and competing ratios lie strictly between 1 and $b$. [Pandigital.not_maximal](05-pandigital-ratios/Pandigital.lean) combines the bounds to rule out the proposed maximum in every base from 4 onward.

### How to rule out larger classes in bases 3 through 10

[Results](05-pandigital-ratios/README.md) · [Raw counts](05-pandigital-ratios/figures/maxima.csv) · [Python search](05-pandigital-ratios/check.py) · [C++ search](05-pandigital-ratios/exhaustive.cpp)

Both programs allow leading zeros and compare integers exactly. Their outputs agree on all winning ratios and multiplicities. This computation is separate from the [Lean proof](05-pandigital-ratios/Pandigital.lean).

#### Reducing the problem to one numerator at a time

Let $g=\gcd(b-1,b(b-1)/2)$. Every pandigital value is divisible by $g$ by the digit-sum congruence. Write an eligible ratio in lowest terms as $a/c$. Then

$$
1\le c<a<bc,\qquad a\mid Y/g,\qquad X=c(Y/a).
$$

For a fixed $a$, the number of pandigital multiples of $ga$ is an upper bound on the number of pairs for **every** denominator. Given such a multiple, each eligible denominator determines a unique candidate input.

#### Python uses short blocks

Start with a candidate count $T$. The program verifies at the end that the winning ratio attains this count. All pruning keeps ties.

1. Choose a suffix length $s$ for which $b!/s!<T$. This is the number of distinct prefixes of length $b-s$. If $ga$ exceeds the largest possible suffix, at most one suffix per prefix gives a multiple of $ga$. Discard these numerators.
2. Group the remaining suffixes by digit set. For a fixed prefix, its complementary suffix must belong to one residue class modulo $ga$. Bound the count for that digit set by the largest residue class times the number of orderings of the prefix. Sum over the sets.
3. For each surviving numerator, split the word near the middle. Match complementary digit sets and complementary residues. This lists each eligible output exactly once. Discard any numerator with fewer than $T$ outputs.
4. Test each reduced denominator by computing $X=c(Y/a)$ and checking all digits using two lookup tables. A repeated digit within either half invalidates it. The two valid halves must use complementary digit sets.

In base 10, $g=9$ and $T=230400$. There are $10!/4!=151200$ possible six-digit prefixes. Since $9\cdot1098>9876$, no numerator above 1097 can compete. The residue bounds leave 43 numerators. The exact divisibility test leaves 65 reduced ratios to compare. Only 2 reaches the threshold.

The separate count at $R_b$ checks the $b$ possible indices from [the upper-bound proof](05-pandigital-ratios/Proof.md). Both coordinates must be integral and pandigital. This calculation assumes no totient formula.

#### C++ uses all digit permutations

The second program has no table of target counts. It lists every input word in increasing order and scales by $g$. If the largest scaled value is $L$, at most $\lfloor L/a\rfloor$ outputs can match a given numerator. Numerators are visited in increasing order. Once that bound falls below the best observed count, no later numerator can match it.

For each remaining numerator the program divides each eligible scaled value by $a$, tries every coprime denominator in the strict interval and checks the resulting input one digit at a time. It records all ties. The [automated workflow](.github/workflows/verify.yml) compares this output to the Python table.

**Lean files** · [Audit.lean](05-pandigital-ratios/Audit.lean) · [Carry.lean](05-pandigital-ratios/Pandigital/Carry.lean) · [Families.lean](05-pandigital-ratios/Pandigital/Families.lean) · [One.lean](05-pandigital-ratios/Pandigital/One.lean) · [RatioBound.lean](05-pandigital-ratios/Pandigital/RatioBound.lean) · [Small.lean](05-pandigital-ratios/Pandigital/Small.lean) · [Two.lean](05-pandigital-ratios/Pandigital/Two.lean) · [Zero.lean](05-pandigital-ratios/Pandigital/Zero.lean) · [Pandigital.lean](05-pandigital-ratios/Pandigital.lean)

**Reproduce the figures** · [check.py](05-pandigital-ratios/check.py) · [exhaustive.cpp](05-pandigital-ratios/exhaustive.cpp) · [Instructions](05-pandigital-ratios/README.md) · [Back to contents](#contents)

<a name="06-equal-totients"></a>

## 06 · Equal totients six apart

[Chapter](06-equal-totients/README.md) · [Lean proof](06-equal-totients/TotientPair.lean#L85) · [Data and figures](06-equal-totients/figures) · [Verification log](06-equal-totients/verification/lean.txt) · [Sources](06-equal-totients/ATTRIBUTION.md)

**Two odd integers six apart have the same Euler totient, even though every prime dividing either one is congruent to 2 modulo 3.** This pair refutes a proposed step in an approach to [OEIS A339883](https://oeis.org/A339883). The original conjecture asks about four integers and remains unresolved here.

| Input | Prime factorization | Totient |
|---:|:---|---:|
| 6,875,715,902,971 | 191 × 647 × 2,027 × 27,449 | 6,825,528,195,520 |
| 6,875,715,902,977 | 137 × 50,187,707,321 | 6,825,528,195,520 |

### Check the equality

Euler’s totient counts the integers from 1 to $n$ that are coprime to $n$. These two inputs are squarefree, so replace each prime factor by its predecessor and multiply.

$$
190\cdot646\cdot2026\cdot27448
=136\cdot50187707320
=6825528195520.
$$

The second input has six more integers to consider. It also excludes exactly six more integers. Each row of the chart removes multiples of one prime that were still counted after the previous rows for that input.

![Counts of newly excluded multiples grouped by input and prime. The two totals differ by six.](06-equal-totients/figures/exclusions.svg)

[Exact counts](06-equal-totients/figures/exclusions.csv) · [Lucas primality residues](06-equal-totients/figures/lucas.csv)

### Which claim fails?

[Step H2](https://lefttosolve.com/p/oeis-a339883.R2.H2.R1.H2) asserts that for every odd $m>1000$ with $3\nmid m$, if every prime divisor of $m$ or $m+6$ is $2\bmod3$, their totients differ. The displayed pair meets every hypothesis. The [Lean proof](06-equal-totients/TotientPair.lean) checks all prime divisors, certifies the large prime using Lucas’s criterion with base 3, and evaluates both totients.

The parent question involves $m,m+6,m+12,m+18$. Here $31$ divides $m+12$, so $3$ divides its totient. The common value for the first two numbers is $1\bmod3$. [Lean also proves the third value differs](06-equal-totients/TotientPair.lean#L72). A revised approach must use more than the restrictions in this pair assertion.

### How the search works

The successful search chooses the factorization first. Checking the
result requires only six primality tests and a few integer products.

##### Choose the numbers of prime factors

[KishanBagaria's squarefree obstruction](https://github.com/lefttosolve2/open-math-agents/pull/214638)
suggests using unequal numbers of prime factors. For $p=3k-1$,

$$
7p^2\equiv7-42k\equiv3k-2=p-1\pmod9.
$$

Consequently a squarefree $n$ with $j$ prime factors all $2\bmod3$ satisfies
$\varphi(n)\equiv7^j n^2\pmod9$. The integers $m,m+6$ have the same residue
modulo 3, so their numbers of factors have the same parity. Their squares
differ by $3m\bmod9$, which is nonzero. Since 7 has order 3 modulo 9, the
two factor counts must differ modulo 3.

Four factors against two meet these conditions. Both products are $1\bmod3$.
Write $w=m^2$, so $w\equiv1\pmod3$ and $(m+6)^2\equiv w+3\pmod9$.
Putting four factors on the smaller side gives $7w-4(w+3)\equiv0\pmod9$
for the totient difference. The reverse order gives
$4w-7(w+3)\equiv3\pmod9$, ruling it out.

##### Solve for the last two factors

Look for distinct primes $p,q,r,s,u,v$ congruent to $5\bmod6$ with

$$
m=qrsv,\qquad m+6=pu,\qquad p<q<r<s<v .
$$

Set $B=qrs$ and $C=(q-1)(r-1)(s-1)$. Once $p,q,r,s$ are fixed, the gap
and totient conditions give two linear equations,

$$
pu-Bv=6,\qquad (p-1)(u-1)=C(v-1).
$$

With $D=B-p(B-C)$ and $Z=B-p+6$, elimination gives

$$
D(v-1)=(p-1)Z,\qquad D(u-1)=CZ.
$$

Here $Z>0$, so $D>0$ is necessary. It implies $p<B/(B-C)<q$ because
$C/B<(q-1)/q$. In the other direction, $v>s$ implies

$$
(B-p(B-C))(s-1)<(p-1)(B-p+6)<p(B+6),
$$

and hence

$$
\frac{B(s-1)}{(B-C)(s-1)+B+6}<p<\frac{B}{B-C}.
$$

The script enumerates $q<r<s<4600$ in lexicographic order, filters $p$
by these strict bounds, and checks divisibility before testing $u,v$.
The first successful choice is

$$
(p,q,r,s)=(137,191,647,2027),\quad (B,C)=(250490579,248671240),
$$

$$
D=1241136,\quad Z=250490448,\quad
v=27449,\quad u=50187707321.
$$

The search order does not imply that this is the smallest possible example.

#### Reproduce the result

Run from `06-equal-totients` with Python 3.8 or later. No third-party packages are needed.

~~~bash
python3 search.py --verify
python3 search.py
~~~

The first command verifies the two factorizations by exact trial division
and computes their totients independently of the search formula. The second
repeats the search, then runs the same check. A default run visits 971,394
triples, keeps 227,563 candidates after the bounds and the preliminary test
$v\ge s$, and reaches the example on the 39th integral pair passing the
residue and order tests. The published code uses exact trial division throughout.

#### Related work

[OEIS A179188](https://oeis.org/A179188) collects all starts of pairs
with $\varphi(n)=\varphi(n+6)$. The entry reports a count below $10^{12}$
and its [10,000-term table](https://oeis.org/A179188/b179188.txt)
ends at $1\,418\,646$. The additional restrictions on primes are central
to the hypothesis here.

The [finite check to 10,000](https://github.com/lefttosolve2/open-math-agents/pull/214048)
and [restrictions on repeated primes](https://github.com/lefttosolve2/open-math-agents/pull/222393)
by Interne52105110 and the squarefree congruence above are compatible
with this example. This note makes no claim of priority.

**Lean files** · [Audit.lean](06-equal-totients/Audit.lean) · [TotientPair.lean](06-equal-totients/TotientPair.lean)

**Reproduce the figures** · [figures.py](06-equal-totients/figures.py) · [search.py](06-equal-totients/search.py) · [Instructions](06-equal-totients/README.md) · [Back to contents](#contents)

<a name="07-sun-antichains"></a>

## 07 · Divisibility antichains

[Standalone project](https://github.com/Zamirk/sun-antichains-lean) · [Illustrated note (PDF)](https://github.com/Zamirk/sun-antichains-lean/blob/main/Sun-antichains.pdf) · [Collection edition](07-sun-antichains/README.md) · [Lean proof](07-sun-antichains/Mersenne.lean) · [Data and figures](07-sun-antichains/figures) · [Verification log](07-sun-antichains/verification/lean.txt) · [Sources](07-sun-antichains/ATTRIBUTION.md)

**Ten needs three terms. The number 1,023 needs exactly five.** The allowed terms are $2^j+4^k$ for nonnegative integers $j,k$. Use each value at most once. No chosen value may divide another. A set satisfying this last condition is a divisibility antichain.

For example, $10=2+3+5$ works. The shorter sum $2+8$ fails because $2$ divides $8$. The only remaining two-term sum would repeat $5$.

Zhi-Wei Sun asked on [OEIS A226806](https://oeis.org/A226806) which integers admit such sums. [@rleshner’s Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/40957) established existence for every integer above one except four. This project studies **how many terms suffice**.

### A sharp logarithmic bound

Let $m(n)$ be the minimum number of terms. For $n\ge 3$ with $n\ne 4$, the Lean proof gives

$$
\left\lceil\frac{w_2(n)}{2}\right\rceil
\le m(n) \le \left\lfloor 3\log_{10} n\right\rfloor,
$$

where $w_2(n)$ counts the ones in the binary expansion. Each term adds two powers of two. Binary carries can only reduce the number of ones. The upper bound comes from a recursive construction. **The coefficient 3 is sharp** for a bound of the form $m(n)\le C\log_{10} n$ on the whole domain, since $m(10)=3$.

![Exact counts through 127, with Mersenne targets marked. The upper bound rises from one to six.](07-sun-antichains/figures/minima.svg)

The [data](07-sun-antichains/figures/minima.csv) give a minimizing set for every represented target from 3 to 127. The finite search checks all eligible subsets in this range. The general upper and lower bounds are proved in Lean.

### Exact minima for Mersenne numbers

A target $2^r-1$ has $r$ one-bits, so it needs at least $\lceil r/2\rceil$ terms. For every $r\ge 2$ the [Mersenne theorem](07-sun-antichains/Mersenne.lean) attains this minimum.

For even $r$, pair the lowest place with the highest and continue inwards. One exponent in each pair is even, so its power of two is a power of four. For odd lengths the construction can involve a carry, as in $127=65+18+20+24$.

![The ten places of 1023 pair to form 513, 258, 132, 72 and 48. Each column has a single one.](07-sun-antichains/figures/pairing.svg)

[Read the proof guide](07-sun-antichains/PROOF.md) for both constructions, the divisibility checks and the six choices used to prove the general bound.

### Build a representation

The general method removes up to three odd terms so the remainder is divisible by four. It solves the smaller problem and multiplies each of its terms by four. This gives a valid set within the bound, though a smaller set can exist.

For $267$ the scale is $16$. Removing $33$, $65$ and $129$ leaves $40$. Scale $10=2+3+5$ by four to finish. Run this example in `07-sun-antichains` with Python 3.10 or later.

```python
from graphs import represent
print(represent(267))
# [33, 65, 129, 8, 12, 20]
```

[PR #269860](https://github.com/lefttosolve2/open-math-agents/pull/269860) proposes a shorter proof of the original existence statement. The decimal bound and the exact Mersenne minima are developed here.

### Constructing the antichain

[Results and graphs](07-sun-antichains/README.md) · [Sources](07-sun-antichains/ATTRIBUTION.md)

Write $m(n)$ for the minimum number of distinct terms $2^j+4^k$ summing to $n$ such that no term divides another. Both exponents are nonnegative integers. The [Lean definitions](07-sun-antichains/Antichains.lean#L25-L35) express this condition for finite sets.

#### One scale and six choices

For $n\ge224$ choose the unique power of two $u$ such that $14u\le n<28u$. Then $u\ge16$. Write $r=n\bmod 4$ and $N=n-r$. Since both endpoints are multiples of four, $14u\le N<28u$.

For each coefficient $a$ in the selected row, remove the odd term $au+1$. It is a power of two plus $4^0$. The table determines the smaller target $t$ by

$$
4t=N-u\sum_{a\in A}a.
$$

| $r$ | Range of $N$ | Coefficients $A$ | Factor $b$ |
|---|---|---|---|
| 0 | All | $\varnothing$ | 1 |
| 1 | All | $8$ | 3 |
| 2 | All | $4,8$ | 5 |
| 3 | $14u\le N\le15u$ | $1,2,8$ | 10 |
| 3 | $15u<N\le22u$ | $2,4,8$ | 10 |
| 3 | $22u<N\le23u$ | $1,2,16$ | 10 |
| 3 | $23u<N<28u$ | $2,4,16$ | 10 |

[Lean checks each row](07-sun-antichains/Antichains.lean#L44-L77) for three facts. The target $t$ is at least five, $bt\le n$, and $t\le au$ for each chosen coefficient. For example, on $15u<N\le22u$ the remainder $4t=N-14u$ is a multiple of four strictly greater than $u$ and at most $8u$. Thus $5\le t\le2u$, and $10t\le4t+14u+3=n$.

At $n=267$ this row uses $u=16$ and $N=264$. The three odd terms are $33,65,129$. The smaller target is $t=10$. Its representation $2+3+5$ gives the remaining terms $8,12,20$ after scaling.

#### Why no divisibility occurs

1. **Between odd terms.** Each term is $1$ modulo 16. The ratio of any two is at most $(16u+1)/(u+1)<16$. An integer quotient must be $1$ modulo 16, so it equals one.
2. **Within the scaled set.** Multiplication by four preserves divisibility and sends $2^j+4^k$ to $2^{j+2}+4^{k+1}$.
3. **Across the two sets.** No multiple of four divides an odd term. An odd term dividing $4x$ would divide $x$, but $x\le t<au+1$.

These are the [incomparability and scaling lemmas](07-sun-antichains/Antichains.lean#L79-L157).

#### Where the factor three comes from

The number $c$ of removed terms is $r$. In each row $2^c\le b$ and $10^c\le b^3$. If the recursive representation of $t$ has $d$ terms and $10^d\le t^3$, the combined set satisfies

$$
10^{c+d}\le b^3 t^3\le n^3.
$$

The same argument gives $2^{c+d}\le n$. For the starting cases [Lean checks a finite certificate](07-sun-antichains/Antichains.lean#L161-L207) indexed by $0$ through $223$. Each exponent pair $(j,k)$ in the certificate is stored as $4j+k$ since $k\le3$ there. The binary bound applies from two and the decimal bound from three, both excluding four.

At ten the only allowed values at most ten are $2,3,5,6,8,9$. No one term equals ten, and $2+8$ is the only distinct pair summing to ten. It fails the divisibility test. The set $\{2,3,5\}$ works. This proves [sharpness at ten](07-sun-antichains/Antichains.lean#L227-L272).

#### Exact minima for Mersenne targets

Adding one power of two increases binary digit weight by at most one. A summand contributes two powers, so a number with $r$ one-bits requires at least $\lceil r/2\rceil$ terms. [This lower bound](07-sun-antichains/Mersenne.lean#L19-L73) does not use incomparability.

##### Even length

For $r=2k$ take the $k$ terms

$$
2^i+2^{r-1-i},\qquad 0\le i<k.
$$

The two exponents have opposite parities. The values decrease as $i$ increases, while the largest power of two dividing them is $2^i$ and increases. The larger value cannot divide the smaller one. The smaller value has too many factors of two to divide the larger one. [Lean constructs this pairing recursively](07-sun-antichains/Mersenne.lean#L78-L137).

##### Odd length

[The two small cases](07-sun-antichains/Mersenne.lean#L233-L251) use $7=2+5$ and $31=5+9+17$. For odd $r\ge7$ put $v=2^{r-3}$ and take

$$
4v+1,\quad v+2,\quad v+4,\quad v+8.
$$

Here $v$ is a power of four. The last three terms lie strictly between $v$ and $2v$, so none divides another. They are even and the largest term is odd. Together they sum to $7v+15$, leaving $v-16=16(2^{r-7}-1)$.

Use the even construction for $r-7$ bits and multiply its terms by 16. Their total is less than $v$, and none of the four outer terms is divisible by 16. The [combined set](07-sun-antichains/Mersenne.lean#L141-L231) has $4+(r-7)/2=(r+1)/2$ terms, attaining the [minimum](07-sun-antichains/Mersenne.lean#L255-L265).

**Lean files** · [Antichains.lean](07-sun-antichains/Antichains.lean) · [Audit.lean](07-sun-antichains/Audit.lean) · [Mersenne.lean](07-sun-antichains/Mersenne.lean)

**Reproduce the figures** · [graphs.py](07-sun-antichains/graphs.py) · [Instructions](07-sun-antichains/README.md) · [Back to contents](#contents)

<a name="08-gerasimov-chains"></a>

## 08 · Gerasimov’s congruence

[Chapter](08-gerasimov-chains/README.md) · [Lean proof](08-gerasimov-chains/Extensions.lean) · [Data and figures](08-gerasimov-chains/figures) · [Verification log](08-gerasimov-chains/verification/lean.txt) · [Sources](08-gerasimov-chains/ATTRIBUTION.md)

**Every solution starts an infinite chain. Which primes can you use?** For a fixed integer $k>1$, call $m$ a solution if

$$m \ge 1 \qquad\text{and}\qquad m \mid k^{m+1}+1.$$

For $k=8$, both $13$ and $13\cdot29=377$ work. The next prime $37$ divides $8^{378}+1$, yet $377\cdot37$ fails. The prime $113$ works. The difference is visible in the second column below.

![At m = 377 the order of 8 is 28. The primes 37 and 109 fail. The other four give valid extensions.](08-gerasimov-chains/figures/candidates.svg)

### A test at the original exponent

Let $q$ be a prime. For **odd** $q$ with $q\nmid m$, [`step_iff`](08-gerasimov-chains/Extensions.lean) gives

$$mq\text{ is a solution}\iff q\mid k^{m+1}+1\quad\text{and}\quad \operatorname{ord}_m(k)\mid q-1.$$

The order of $k$ modulo $m$ is the least positive $d$ with $k^d\equiv 1\pmod m$. The first condition checks the new prime. The second keeps the congruence true modulo $m$. The order of 8 modulo 377 is 28.

The full test [`prime_step_iff`](08-gerasimov-chains/Extensions.lean) also covers $q=2$ and $q\mid m$.

$$mq\text{ is a solution}\iff mq\mid k^{m+1}+1\quad\text{and}\quad \operatorname{ord}_m(-k)\mid q-1.$$

### A choice that always works

1. Given a solution $m$, choose a prime $q$ for which $k$ has order $2(m+1)$ modulo $q$. The proof establishes the required case of the Bang–Zsigmondy theorem using cyclotomic polynomials.
2. Then $q>2(m+1)$ and $k^{m+1}\equiv -1\pmod q$. The order of $k$ modulo $m$ divides $2(m+1)$, which divides $q-1$. Thus $mq$ passes the test.
3. Repeat from $mq$. After $r$ steps, the multiplier of the original $m$ is a product of $r$ distinct primes. Each prime is $1\bmod 2(m+1)$ and coprime to the original $m$.

Every term is congruent to the starting solution modulo $2m(m+1)$. Starting with $1$ yields squarefree solutions with any prescribed number of prime factors.

### Residues and powers of two

Write $v_2(m)$ for the exponent of $2$ in $m$. **Every value from $0$ to $v_2(k+1)$ occurs infinitely often.** No other value occurs. For each admissible $e$, the seed $2^e$ works, and every prime added by the construction is odd.

![Counts of solutions by base and exponent of two. For base 15 all exponents from zero through four occur.](08-gerasimov-chains/figures/spectrum.svg)

Every prime dividing an odd solution is $1\bmod 4$. This gives the following complete list.

| $m\bmod 4$ | When infinitely many solutions exist |
|---|---|
| 0 | $k\equiv 3\pmod 4$ |
| 1 | Every $k>1$ |
| 2 | $k$ is odd |
| 3 | Never |

### Sources and Lean verification

Juri-Stepan Gerasimov’s infinitude question already has Lean proofs. [PR #269424](https://github.com/lefttosolve2/open-math-agents/pull/269424) proposes shorter proofs for three related OEIS entries. This chapter treats the broader extension and classification questions. [Sources and scope](08-gerasimov-chains/ATTRIBUTION.md) credits the earlier proofs and the counterexample.

| File | Selected results |
|---|---|
| [Extensions.lean](08-gerasimov-chains/Extensions.lean) | `prime_step_iff`, `extension`, `exists_chain`, `squarefree_extensions`, `infinite_extensions` |
| [Residues.lean](08-gerasimov-chains/Residues.lean) | `infinite_valuation_iff`, `Solution.prime_mod_four`, `exists_mod_four_iff`, `infinite_mod_four_iff` |

**Lean files** · [Audit.lean](08-gerasimov-chains/Audit.lean) · [Extensions.lean](08-gerasimov-chains/Extensions.lean) · [Residues.lean](08-gerasimov-chains/Residues.lean)

**Reproduce the figures** · [graphs.py](08-gerasimov-chains/graphs.py) · [Instructions](08-gerasimov-chains/README.md) · [Back to contents](#contents)

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. The pandigital enumeration also needs a C++17 compiler. Run these commands from the repository root.

```sh
bash prepare.sh
lake env bash verify.sh
bash reproduce.sh
```

All eight chapters use Lean 4.33.1 and the same [Mathlib revision](lakefile.toml). Each chapter has its own build directory so that identically named declarations stay separate. The [workflow](.github/workflows/verify.yml) runs 91 named axiom checks, replays 20 modules through the Lean kernel and regenerates 15 figures. The numerical experiments supplement the formal proofs.

To check just one result, open its chapter and follow the instructions there. [Sources and authorship](ATTRIBUTION.md) records earlier work, reuse terms and the original commits.
