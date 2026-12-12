# Sources and scope

[The question on four-point lines](https://www.erdosproblems.com/101) is a geometric problem. [@bennybuoy's reduction #117663](https://github.com/lefttosolve2/open-math-agents/pull/117663) separates a geometric hypothesis from an abstract statement about a palette of ratios. [The second hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/22d679aa4f553833e29bde92088e09d6561cb76b/reductions/Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H2.R2.H2.R1.lean) is the target of `RainbowCover.triples`. An edge represents at most three members of a finite set and its color is a real number.

We submitted the proof of that step in [PR #269288](https://github.com/lefttosolve2/open-math-agents/pull/269288). This standalone development makes the target explicit and includes a theorem for every capacity and a sharpness construction. The geometric hypothesis remains separate. GitHub Actions reports verification in this repository only.

The maximal matching argument is standard. Here it gives a cover by vertices and a choice of colors for an arbitrary indexed family, with a matching example at $k=1$. No claim of mathematical priority, platform credit or human peer review is intended.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed this formalization, exposition and the figures with OpenAI Codex (GPT-6). The upstream target is from [Left To Solve](https://github.com/lefttosolve2/open-math-agents). The code uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). See the [Apache 2.0 license](LICENSE) and [notice](NOTICE).
