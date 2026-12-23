# Oscillations of thermal currents under frequency shifts

Zongzheng Zhang · Tsinghua University · PC-2714 · Research note 67 · 23 December 2026

[Paper, 12 pages](output/pdf/velocity-v67.pdf) · [中文导读](ProofGuide.md) · [Proof audit](Audit.md) · [Source](src/main.tex)

The interference in [note 66, equation (45)](../v66/output/pdf/velocity-v66.pdf) pairs two real spectral filters of a single spin. Here one packet stays fixed and a triangular window moves to either side. We test the current after summing over all channels, on individual spin records and at a single receiver.

* Theorem 1 proves a uniform upper bound on the part with too few sign changes. It uses the interval during which the orbit of that spin has very small amplitude on the middle cuts.
* Corollary 4 counts distinct energy differences with nonzero coefficients in the actual current. A hypothetical failure of linear propagation would require at least order log n divided by any fixed positive power of log log n on the largest sweep. Multiplicities do not increase this count.
* Theorem 5 constructs two nonnegative weights on ordered microscopic pairs whose currents cancel up to a small integrated error. Theorem 6 retains the two lag intervals, the matched receivers and both prediction costs.
* Proposition 7 gives a finite-dimensional example with a common initial vector, small early response and bounded receiver square sum. All scale labels can still contribute with the same sign. The example lacks the spatial geometry of the Ising chain.

The full upper bound on the original weight remains open. The [propagation windows in paper 64](../v64/README.md) and the official checker status have not changed.

## Reproduction

Run `python -I -B reproduce.py` with Python and NumPy. This checks the manifest and recorded axiom reports and recomputes 316 rows in six tables. For a fresh compilation of the [29 auxiliary statements](formal/Pair67.lean), use `python -I -B reproduce.py --lean` with Lean 4.35.0 and matching Mathlib on the search path. The optional `--tex` uses pdfLaTeX. The distributed PDF was compiled offline with Tectonic. The [audit](Audit.md) specifies the numerical tests and their limits. There is no completed Lean proof of the registered theorem here.
