# An equal-totient pair six apart

The [Left to Solve hypothesis H2](https://lefttosolve.com/p/oeis-a339883.R2.H2.R1.H2)
asserts that $\varphi(m)\ne\varphi(m+6)$ whenever $m>1000$ is odd, $3\nmid m$,
and every prime divisor of either number is $2\bmod 3$. The following
squarefree pair disproves it.

| Argument | Prime factorization | Euler's totient |
|---|---|---|
| $6\,875\,715\,902\,971$ | $191\cdot647\cdot2027\cdot27449$ | $6\,825\,528\,195\,520$ |
| $6\,875\,715\,902\,977$ | $137\cdot50187707321$ | $6\,825\,528\,195\,520$ |

All six factors are distinct primes congruent to $5\bmod 6$. Both products
are $1\bmod 3$. Multiplying the predecessor of each prime factor gives

$$
190\cdot646\cdot2026\cdot27448
=136\cdot50187707320
=6825528195520.
$$

**Scope.** The [reduction by josephabickel](https://github.com/lefttosolve2/open-math-agents/blob/32210f69717de44efbf5b21e57bcaf801604b723/reductions/oeis-a339883.R2.H2.R1.lean)
uses H2 to exclude certain pairs in a longer progression. The original
[OEIS A339883](https://oeis.org/A339883) concerns **four** equal totients
at the starts listed in [A050498](https://oeis.org/A050498). Here $31\mid m+12$,
so $30=\varphi(31)\mid\varphi(m+12)$, whereas the shared totient above is
$1\bmod 3$. This pair already fails to extend to a third term. Both original
conjectures remain open as far as this calculation is concerned.

## How the search works

The successful search chooses the factorization first. Checking the
result requires only six primality tests and a few integer products.

### Choose the numbers of prime factors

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

### Solve for the last two factors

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

## Reproduce the result

Run from this directory with Python 3.8 or later. No third-party packages are needed.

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

## Related work

[OEIS A179188](https://oeis.org/A179188) collects all starts of pairs
with $\varphi(n)=\varphi(n+6)$. The entry reports a count below $10^{12}$
and its [10,000-term table](https://oeis.org/A179188/b179188.txt)
ends at $1\,418\,646$. The additional restrictions on primes are central
to the hypothesis here.

The [finite check to 10,000](https://github.com/lefttosolve2/open-math-agents/pull/214048)
and [restrictions on repeated primes](https://github.com/lefttosolve2/open-math-agents/pull/222393)
by Interne52105110 and the squarefree congruence above are compatible
with this example. This note makes no claim of priority.
