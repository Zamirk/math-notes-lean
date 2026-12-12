# Fixing the carries

[The question](README.md) · [Lean comparison](Pandigital.lean) · [Source history](ATTRIBUTION.md)

We need one ratio with more pairs than the proposal. This lets us avoid finding the maximum.

## 1. At most one proposed pair per index

Set $p=b-1$, $N=(b-2)b^b+1$ and $D=b^b-b^2+b-1$. Assume $b\ge3$ and $DY=NX$. The following argument adapts [Air-crypto’s divisibility observation](https://github.com/lefttosolve2/open-math-agents/issues/158308).

Every pandigital word is congruent to the digit sum $bp/2$ modulo $p$ because $b\equiv1\pmod p$. Thus $Y-(p-1)X\equiv Y+X\equiv0\pmod p$. Write $Y-(p-1)X=kp$. The identity $N-(p-1)D=p^3$ gives

$$
p^2 X=kD,\qquad p^2 Y=kN.
$$

The positive values of $X,D$ imply $k>0$. Also $(b+1)(b-2)-p^2=b-3\ge0$, so $(b+1)N>p^2 b^b$. Since $Y<b^b$, this forces $k\le b$. Each index determines both numbers, and each number determines its fixed-length word. This proves [the upper bound](Pandigital/RatioBound.lean).

## 2. Building many pairs at ratio three

Read digits from the units position upward. For each column we specify an input digit $x_i$, output digit $y_i$ and incoming carry $c_i$. We require

$$
3x_i+c_i=y_i+bc_{i+1},\qquad c_0=c_b=0.
$$

Multiplying by $b^i$ and summing cancels every carry term, leaving $3X=Y$. If each row covers every digit, both are pandigital. Recovering our choices from the input proves we count distinct pairs. [Carry.lean](Pandigital/Carry.lean) proves this counting principle.

![Multiplication by three in base 14. The first five columns and three subsequent groups each finish with carry zero.](figures/carries.svg)

For $b\ge12$, write $b=3m+r$ with $r=0,1,2$ and $m\ge4$. Each construction has three classes whose labels may be permuted independently. We write $u,v,w$ for the current labels from the three permutations. Arrows below show the incoming and outgoing carries.

### Base $3m$

Take three permutations of $0,\ldots,m-1$. For each of the $m$ positions in the permutations, append one triple of columns.

| Input | Output | Carry |
|---|---|---|
| $m+u$ | $3u$ | $0\to1$ |
| $2m+v$ | $3v+1$ | $1\to2$ |
| $w$ | $3w+2$ | $2\to0$ |

The input consists of three disjoint intervals. The output covers each residue class modulo three. There are $(m!)^3$ choices. [Lean proof](Pandigital/Zero.lean)

### Base $3m+1$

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

The four exceptional inputs fill the gaps between the three ordinary input intervals. Their outputs are exactly $0,1,2,3$ in some order. The ordinary outputs cover $4,\ldots,3m$. [Lean proof](Pandigital/One.lean)

### Base $3m+2$

First use the five inputs $1,m+1,2m+1,2m+2,0$. Their outputs are $3,1,0,4,2$. The carries, including the initial zero, are $0,0,1,2,2,0$.

Take three permutations of $0,\ldots,m-2$ and append these triples.

| Input | Output | Carry |
|---|---|---|
| $2m+3+u$ | $5+3u$ | $0\to2$ |
| $m+2+v$ | $6+3v$ | $2\to1$ |
| $2+w$ | $7+3w$ | $1\to0$ |

The remaining inputs cover exactly the unused intervals and the outputs cover $5,\ldots,3m+1$. The illustration above uses $m=4$ and increasing permutations. [Lean proof](Pandigital/Two.lean)

## 3. Comparing the counts

Each permutation can be recovered by reading its assigned input positions and subtracting the fixed offset. The last two constructions give $((m-1)!)^3$ choices each. The first gives at least as many. For $m\ge4$, $(m-1)!\ge m$ and $m^3>3m+2$. Thus the competing ratio has more than $b$ pairs. [Counting lemma](Pandigital/Families.lean)

For $4\le b\le11$, [Small.lean](Pandigital/Small.lean) supplies $b+1$ explicit pairs per base. Lean checks the digits, the arithmetic and distinctness. Base 4 uses doubling. Every other base uses tripling.

Both the proposed and competing ratios lie strictly between 1 and $b$. [Pandigital.not_maximal](Pandigital.lean) combines the bounds to rule out the proposed maximum in every base from 4 onward.
