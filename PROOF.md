# Proof guide

[Results and graphs](README.md) · [Sources](ATTRIBUTION.md)

Write $m(n)$ for the minimum number of distinct terms $2^j+4^k$ summing to $n$ such that no term divides another. Both exponents are nonnegative integers. The [Lean definitions](Antichains.lean#L25-L35) express this condition for finite sets.

## One scale and six choices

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

[Lean checks each row](Antichains.lean#L44-L77) for three facts. The target $t$ is at least five, $bt\le n$, and $t\le au$ for each chosen coefficient. For example, on $15u<N\le22u$ the remainder $4t=N-14u$ is a multiple of four strictly greater than $u$ and at most $8u$. Thus $5\le t\le2u$, and $10t\le4t+14u+3=n$.

At $n=267$ this row uses $u=16$ and $N=264$. The three odd terms are $33,65,129$. The smaller target is $t=10$. Its representation $2+3+5$ gives the remaining terms $8,12,20$ after scaling.

## Why no divisibility occurs

1. **Between odd terms.** Each term is $1$ modulo 16. The ratio of any two is at most $(16u+1)/(u+1)<16$. An integer quotient must be $1$ modulo 16, so it equals one.
2. **Within the scaled set.** Multiplication by four preserves divisibility and sends $2^j+4^k$ to $2^{j+2}+4^{k+1}$.
3. **Across the two sets.** No multiple of four divides an odd term. An odd term dividing $4x$ would divide $x$, but $x\le t<au+1$.

These are the [incomparability and scaling lemmas](Antichains.lean#L79-L157).

## Where the factor three comes from

The number $c$ of removed terms is $r$. In each row $2^c\le b$ and $10^c\le b^3$. If the recursive representation of $t$ has $d$ terms and $10^d\le t^3$, the combined set satisfies

$$
10^{c+d}\le b^3 t^3\le n^3.
$$

The same argument gives $2^{c+d}\le n$. For the starting cases [Lean checks a finite certificate](Antichains.lean#L161-L207) indexed by $0$ through $223$. Each exponent pair $(j,k)$ in the certificate is stored as $4j+k$ since $k\le3$ there. The binary bound applies from two and the decimal bound from three, both excluding four.

At ten the only allowed values at most ten are $2,3,5,6,8,9$. No one term equals ten, and $2+8$ is the only distinct pair summing to ten. It fails the divisibility test. The set $\{2,3,5\}$ works. This proves [sharpness at ten](Antichains.lean#L227-L272).

## Exact minima for Mersenne targets

Adding one power of two increases binary digit weight by at most one. A summand contributes two powers, so a number with $r$ one-bits requires at least $\lceil r/2\rceil$ terms. [This lower bound](Mersenne.lean#L19-L73) does not use incomparability.

### Even length

For $r=2k$ take the $k$ terms

$$
2^i+2^{r-1-i},\qquad 0\le i<k.
$$

The two exponents have opposite parities. The values decrease as $i$ increases, while the largest power of two dividing them is $2^i$ and increases. The larger value cannot divide the smaller one. The smaller value has too many factors of two to divide the larger one. [Lean constructs this pairing recursively](Mersenne.lean#L78-L137).

### Odd length

[The two small cases](Mersenne.lean#L233-L251) use $7=2+5$ and $31=5+9+17$. For odd $r\ge7$ put $v=2^{r-3}$ and take

$$
4v+1,\quad v+2,\quad v+4,\quad v+8.
$$

Here $v$ is a power of four. The last three terms lie strictly between $v$ and $2v$, so none divides another. They are even and the largest term is odd. Together they sum to $7v+15$, leaving $v-16=16(2^{r-7}-1)$.

Use the even construction for $r-7$ bits and multiply its terms by 16. Their total is less than $v$, and none of the four outer terms is divisible by 16. The [combined set](Mersenne.lean#L141-L231) has $4+(r-7)/2=(r+1)/2$ terms, attaining the [minimum](Mersenne.lean#L255-L265).
