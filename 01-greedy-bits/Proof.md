# Two bounds from the same ordering

Write $F(x)$ for the value immediately after $x$ in A109812. A **submask** of $x$ has its 1-bits among those of $x$. For example, $1010_2$ is a submask of $1110_2$.

## Order

Every positive integer occurs exactly once. To see existence, first note that until a power of two appears, all visited terms are smaller. That power stays eligible while this is true. Distinctness therefore forces it to appear. Once all positive integers below $x$ have appeared, wait for a fresh power of two above $x$. If $x$ is still missing, it must come next. This is the induction in [visits_every_positive](GreedyBits.lean#L220).

If $x$ is a proper positive submask of $z$, then $x$ occurs before $z$. Otherwise, at the time $z$ was chosen, the smaller $x$ would have been eligible. They cannot be adjacent since they share a bit.

The crucial second observation is

$$
F(x)<F(z).
$$

At the position of $x$, the future value $F(z)$ is unused. It is disjoint from $z$, hence disjoint from $x$. The greedy choice gives $F(x)\le F(z)$ and distinctness makes this strict. Lean proves both assertions in [ordered](GreedyBits.lean#L262).

## One chain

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

Each move $r\mapsto r+2^r$ decreases the quotient by at least one. After $H$ moves, the final quotient is still nonnegative. Thus the initial quotient is at least $H$ whenever $n$ exceeds the final index. [Growth](GreedyBits.lean#L358) formalizes this induction.

- Starting at $r=0$ gives divergence of $p(n)$.
- Starting at $r=1$ gives a large term strictly **before** $2^n-1$. Indeed the mask $M-2$ appears earlier and cannot be adjacent to $M-1$. This proves [step R2.H2](GreedyBits.lean#L381).

The threshold for the first argument increases quickly. From $0$ the successive indices are $1,3,11,2059,\ldots$.

## All subsets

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

The [rank obstruction](GreedyBits.lean#L527) and [its application to successors](GreedyBits.lean#L677) give $p(k+1)\ge H$.

## What the computation checks

The visited values together with zero are closed under taking submasks. To find the least eligible integer, decide each bit from high to low. Try clearing it and filling every permitted lower bit. If that largest completion has already appeared, every other completion with the same prefix has appeared too. Otherwise the branch contains an unused candidate. The next unseen power of two supplies a finite initial range.

The Python code checks this closure after each insertion. A separate direct scan checks the initial segment. Neither algorithm is used by Lean.
