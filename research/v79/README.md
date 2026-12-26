# Energy differences on Gibbs cuts

Zongzheng Zhang, Tsinghua University · PC-2714 · Research note 79

**Status**  Partial mathematical progress. The bound needed at the critical exponent and the full registered problem remain open.

[Paper](output/pdf/velocity-v79.pdf) · [LaTeX](src/main.tex) · [Reading guide in Chinese](ProofGuide.md) · [Audit](Audit.md) · [Iteration summary](iteration-summary.csv)

This note studies the saturated one-dimensional Ising model with pair strengths proportional to the inverse distance to power 5/2, a fixed nonzero uniform transverse field and positive inverse temperature. It uses [note 78](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/005f3076c8c330c9fc63215d07572e32e1e6b443/research/v78/output/pdf/velocity-v78.pdf) and the earlier results cited in the paper.

## Main results

* Theorem 3 gives a signed Gram matrix comparison for aligned, measured histories. Theorem 5 separately excludes certain sparse tagged-string approximations.
* Theorems 7 and 11 convert the middle current to a signed difference of positive energies without an approximation by strings. A bounded second primitive accounts for the off-diagonal discrepancy.
* Theorem 12 bounds the joint sum of squared differences of square roots across levels and actual frequency packets. Equation (60) still has a square-root weight in the level.
* Corollary 14 and Lemma 15 remove the two outer frequency regions, including the coherent cross terms in trace norm. Theorem 17 requires a large positive alignment cost in the middle bands even after the specified deletions.
* Proposition 18 gives a fast thermal example with a local source and transported Gibbs cuts outside the Ising interaction and measurement hypotheses.

## Reproduction

Run with ordinary Python 3 and NumPy in an extracted copy.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
```

The first command verifies the manifest, audits the recorded Lean output and recomputes all seven numerical tables. The optional Lean command needs Lean 4.35.0 with Mathlib on the search path. The optional TeX command uses pdfLaTeX. The supplied PDF was built offline with Tectonic. The commands use no network services.

Three 100-step algorithms are run on 100 settings each. The other four tables are diagnostic evolutions or scans. The Lean supplement contains 22 auxiliary algebraic results. Neither the computations nor the Lean file verifies the main analytic theorems.

The current deliverable has no benchmark acceptance claim. Default license terms follow the repository.