# Sources and scope

## Which question is answered?

Alexander R. Povolotsky’s [MathOverflow question 176028](https://mathoverflow.net/questions/176028) asks for the largest class and proposes a specific ratio in Question 2. We use its stated range $1<r<b$, including integer ratios, and its alphabet $0,1,\ldots,b-1$. The formal theorem compares the proposal with explicit competitors. The two searches determine the maximum only in bases 3 through 10.

The [earlier Math Stack Exchange discussion](https://math.stackexchange.com/questions/210578) and [the numerical examples credited to R. J. Cano](https://math.stackexchange.com/a/283117) supply historical context. The fixed-ratio count in [OEIS A212958](https://oeis.org/A212958) and the maximum over all eligible ratios are different questions. Our proof does not depend on the conjectured formula for the fixed-ratio count.

## Earlier ideas and results

- [Air-crypto’s review of the digit range](https://github.com/lefttosolve2/open-math-agents/issues/158308) gives an arithmetic argument and reports a Lean proof for the intended fixed-ratio count. We adapted the argument that bounds the possible indices in [RatioBound.lean](Pandigital/RatioBound.lean).
- [JBL’s enumeration](https://math.stackexchange.com/a/4701447) and the [related Puzzling answer](https://puzzling.stackexchange.com/a/120897) treat the case where the multiplier divides the base. The [doubling discussion](https://math.stackexchange.com/questions/5006754/) also gives the decimal count 230,400. These counts already give counterexamples to the proposed maximum in special bases.
- B. V. Holt’s [Finding Permutiples of a Known Base and Multiplier](https://arxiv.org/abs/2411.10859) discusses carry graphs for numbers whose digits are permuted by multiplication.

The Lean development uses direct constructions for the three possible remainders of the base modulo three. It includes a comparison against every base from four onward, without appealing to a formula for the exact number of triples. We make no priority claim for the disproof, constructions or finite searches.

## Authorship and review

Samir Kahvedzic directed this project. OpenAI Codex developed the mathematical argument, wrote the Lean modules, implemented the searches and generated the exposition and figures. Additional AI agents checked aspects of the argument and searched for earlier results.

Lean verifies the stated inequalities and the disproof under the definitions in this project. The finite computations use separate Python and C++ programs. The interpretation of the original question, literature search and programs remain open to human review. This work has no claimed Left To Solve credit or independent human peer review.
