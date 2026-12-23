# Magnetization loss in thermal cut currents

Zongzheng Zhang · Tsinghua University · 23 December 2026

[Paper, 15 pages](output/pdf/velocity-v68.pdf) · [Source](src/main.tex) · [中文导读与十轮记录](ProofGuide.md) · [Proof audit](Audit.md)

This is a partial analytical result for PC-2714. The paper treats the open chain with all positive couplings exactly proportional to distance to the power −5/2 and fixed nonzero uniform field. Its constants can depend on the physical parameters. No improvement of the general propagation exponent is claimed.

* Theorems 4–6 compare a coherent sum of received amplitudes with the magnetization predicted from the sending record. Up to a bounded operator error, only entries decreasing the score by a prescribed amount are needed.
* Theorem 7 and Corollary 8 reduce the single-site problem to a one-sided fluctuation estimate. Equation (35) gives its two-packet version. Proposition 9 connects it to the preceding frequency tests.
* Proposition 10 determines the sharp summability threshold for the abstract moment argument. Theorem 11 exhibits fast repopulation with the specified Hamiltonian and a nonlocal input in a fixed annulus of energy differences.

## Reproduction

Use Python with NumPy from this directory. Run `python -I -B reproduce.py` to verify the manifest, audit the recorded Lean output and compare all six tables against new computations. The release was tested with Python 3.12 and NumPy 2.3. The tables contain 316 rows.

Add `--lean` for a fresh build with Lean 4.35.0 and its matching Mathlib available on the search path. Add `--tex` for an optional PDF build with pdfLaTeX under a temporary directory. The distributed PDF was built with Tectonic. The document uses no external figures. The [33 auxiliary Lean statements](formal/Pair68.lean) have [individual axiom reports](formal/Pair68.lean.log).

Earlier inputs are linked to immutable copies in the paper. The mathematical claims require independent review. The computations and formal supplement do not certify the analytic estimates or the registered theorem. No official checker status is changed.
