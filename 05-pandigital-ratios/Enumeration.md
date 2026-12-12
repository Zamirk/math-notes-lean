# How to rule out larger classes in bases 3 through 10

[Results](README.md) · [Raw counts](figures/maxima.csv) · [Python search](check.py) · [C++ search](exhaustive.cpp)

Both programs allow leading zeros and compare integers exactly. Their outputs agree on all winning ratios and multiplicities. This computation is separate from the [Lean proof](Pandigital.lean).

## Reducing the problem to one numerator at a time

Let $g=\gcd(b-1,b(b-1)/2)$. Every pandigital value is divisible by $g$ by the digit-sum congruence. Write an eligible ratio in lowest terms as $a/c$. Then

$$
1\le c<a<bc,\qquad a\mid Y/g,\qquad X=c(Y/a).
$$

For a fixed $a$, the number of pandigital multiples of $ga$ is an upper bound on the number of pairs for **every** denominator. Given such a multiple, each eligible denominator determines a unique candidate input.

## Python uses short blocks

Start with a candidate count $T$. The program verifies at the end that the winning ratio attains this count. All pruning keeps ties.

1. Choose a suffix length $s$ for which $b!/s!<T$. This is the number of distinct prefixes of length $b-s$. If $ga$ exceeds the largest possible suffix, at most one suffix per prefix gives a multiple of $ga$. Discard these numerators.
2. Group the remaining suffixes by digit set. For a fixed prefix, its complementary suffix must belong to one residue class modulo $ga$. Bound the count for that digit set by the largest residue class times the number of orderings of the prefix. Sum over the sets.
3. For each surviving numerator, split the word near the middle. Match complementary digit sets and complementary residues. This lists each eligible output exactly once. Discard any numerator with fewer than $T$ outputs.
4. Test each reduced denominator by computing $X=c(Y/a)$ and checking all digits using two lookup tables. A repeated digit within either half invalidates it. The two valid halves must use complementary digit sets.

In base 10, $g=9$ and $T=230400$. There are $10!/4!=151200$ possible six-digit prefixes. Since $9\cdot1098>9876$, no numerator above 1097 can compete. The residue bounds leave 43 numerators. The exact divisibility test leaves 65 reduced ratios to compare. Only 2 reaches the threshold.

The separate count at $R_b$ checks the $b$ possible indices from [the upper-bound proof](Proof.md). Both coordinates must be integral and pandigital. This calculation assumes no totient formula.

## C++ uses all digit permutations

The second program has no table of target counts. It lists every input word in increasing order and scales by $g$. If the largest scaled value is $L$, at most $\lfloor L/a\rfloor$ outputs can match a given numerator. Numerators are visited in increasing order. Once that bound falls below the best observed count, no later numerator can match it.

For each remaining numerator the program divides each eligible scaled value by $a$, tries every coprime denominator in the strict interval and checks the resulting input one digit at a time. It records all ties. The [automated workflow](../.github/workflows/verify.yml) compares this output to the Python table.
