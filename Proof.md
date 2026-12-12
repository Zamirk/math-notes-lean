# Why each prime must return

Let $a(n)$ be the squarefree Two-Up sequence. Each term is new, squarefree and coprime to the last $\lfloor n/2\rfloor$ terms. The least eligible positive integer is selected.

## The earliest possible return

Suppose $p$ divides $a(r)$. At any position $j$ with $r<j\le 2r$, the exclusion window still contains position $r$. So $p$ cannot occur again until $2r+1$. The question is whether it can be delayed beyond that point.

Write $n=2r+1$. Call a prime **free** at $n$ if it divides none of $a(r+1),\ldots,a(2r)$. Our main lemma [take_free](EveryPrime.lean#L45) says that for

$$
n\ \ge\ T(p)=(200000+60000p)^2,
$$

every free $p$ must divide $a(n)$. This also forces a return if we have no information about the term at $r$.

## Ingredients from the earlier proof

[The earlier argument](https://github.com/lefttosolve2/open-math-agents/pull/249717) proves that each term is 1, a prime or a product of two primes. This rests on an explicit calculation through 100,000 followed by induction. [shape_all](EveryPrime.lean#L21) makes this fact available for every position.

For a sufficiently large $n$, choose $X$ with $\pi(X)=n$ and set

$$
U=\lfloor\sqrt{X}\rfloor+1,\qquad C=\lfloor X/13\rfloor,\qquad H=7U .
$$

Since $n\le X+1\le U^2$, the assumed cutoff gives $U\ge200000+60000p$. The existing [bounds on the scales](TwoUp.lean#L2024) give $76U^2\le1000C$. The [prime estimates](TwoUp.lean#L2053) and [supply bound](TwoUp.lean#L2107) allow three conclusions.

1. For a free prime $p$, there is a second prime $q\le H$ making $pq$ eligible. Thus $a(n)\le pH$. The [supply lemma](TwoUp.lean#L899) counts available partners, and [cheap](TwoUp.lean#L989) applies greediness.
2. At most one free prime $q$ satisfies $qH\le C$. The [uniqueness lemma](TwoUp.lean#L1012) shows how two such primes would force a repeated semiprime at earlier positions.
3. If the selected term is prime, it exceeds $C$. This follows from [prime_term_large](TwoUp.lean#L695) and the upper bound on $\pi(C)$.

These are the main inputs inherited from the earlier work. The next comparison allows the prime $p$ to vary.

## A uniform comparison

From $60000p\le U$ and $H=7U$ we have

$$
pH\le\frac7{60000}U^2 < C,\qquad
pH^3\le\frac{343}{60000}U^4
<\left(\frac{76}{1000}\right)^2U^4\le C^2 .
$$

Lean proves the needed inequalities in [costs](EveryPrime.lean#L33). Suppose the chosen value misses $p$.

- It cannot be 1, which has already appeared.
- A prime would exceed $C$, contradicting $a(n)\le pH\le C$.
- If $a(n)=xy$ with two prime factors, both are free and neither is $p$. Uniqueness forces $xH>C$ and $yH>C$. Consequently $xyH^2>C^2>pH^3$, again contradicting $a(n)\le pH$.

This proves that every free prime within the bound must occur.

## From forced returns to a full description

Take $r=\lfloor T(p)/2\rfloor$. Either $p$ already occurs in the interval $(r,2r]$, or it is free and occurs at $2r+1$. We therefore have an index $b$ with $r<b\le T(p)+1$.

Starting at $b$, spacing rules out every return through $2b$. At $2b+1$, the prime is free, so it must return. Iteration gives all indices

$$
(b+1)2^k-1,\qquad k=0,1,2,\ldots
$$

after and including $b$. Spacing excludes any intermediate occurrence. [every_prime](EveryPrime.lean#L134) proves both directions.

### Further consequences

- The term at such a $b$ must be composite. If it were prime it would equal $p$, whereas the prime lower bound at this position already exceeds $p$.
- If two different primes occur together once both return estimates apply, each must return at the same next index. Both terms would have to be their product, violating distinctness.
- A hit at an even index $n>T(p)$ would make $p$ free at the preceding odd index $n-1$. Its forced appearance there contradicts spacing.

## Verifying the prime counts

The proof of the earlier finite estimates uses 191 exact counts. A [single lemma](TwoUp.lean#L1470) now extends a count at $u$ to the next endpoint $v$. It checks the interval size, the validity of the sieving primes and the number of surviving values in $(u,v]$. Lean checks all block computations in the kernel.

![The 191 independently verified prime counts divided by x over log x, plotted against the sieve endpoints.](figures/prime-counts.svg)

The chart uses [exact counts](figures/prime-counts.csv) computed again with an independent Python sieve. The comparison with $x/\log x$ illustrates the scale of the data. The proof uses the counts themselves.
