# Predicting thermal cut positions from a growing spin record

Zongzheng Zhang · Tsinghua University · PC-2714 · Research note 65

[Paper, 15 pages](output/pdf/velocity-v65.pdf) · [中文导读](ProofGuide.md) · [Proof audit](Audit.md) · [LaTeX](src/main.tex) · [Checks](records)

**Partial analytical result.** The model has a uniform nonzero transverse field and equal-sign Ising interactions of strength J₀/r^(5/2) in an open chain at fixed positive temperature. Section 7 separately considers the normalized trace. The unrestricted linear cone, the removal of the double logarithm and the registered Lean goal remain open.

## Two questions about the same measurement

* Can a reader guess the sending position from spins already behind it? Theorem 1 bounds the magnetic response carried by successful guesses with a pointwise probability budget. The allowed region grows with the candidate position.
* Given the position, can a short list predict the spin pattern? Theorem 8 bounds the total probability of matching K proposed strings on m sites by C√((1+log K)/m). The list may depend on the position. The bound is uniform in the evolution time and in the measurement offset, with averaging over the grid.

Theorem 13 applies the two bounds under one response-weighted law. Conditional on the current reduction in [note 62](../v62/README.md) and [note 63](../v63/README.md), a failure of linear propagation would require both costs to be large at many widths. The spin list estimate uses a short-time return expansion and a bound on the mean sum of squared energy differences after the cuts. Its proof does not use the current reduction.

[Paper 64](../v64/README.md) remains the consolidated treatment of the propagation windows. The remaining estimate for the special chain is equation (24) of this note. Dense sets of moderately magnetized configurations may still contribute.

## Reproduction

Run `python -I -B reproduce.py` with Python and NumPy. It checks the manifest and the recorded Lean axiom output, then recomputes 380 rows in six tables. To compile the [33 auxiliary Lean statements](formal/Pair65.lean), run `python -I -B reproduce.py --lean` with Lean 4.35.0 and the corresponding Mathlib on the search path. The optional `--tex` builds the paper with pdfLaTeX. The distributed PDF was compiled offline with Tectonic. See the [audit](Audit.md) for the scope of these checks.

The supplement does not supply the registered Solution.lean. The official checker result reported at the repository root is unchanged.
