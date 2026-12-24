# A common spectral window for thermal cut currents

Zongzheng Zhang · Tsinghua University · 24 December 2026

[Paper, 14 pages](output/pdf/velocity-v71.pdf) · [LaTeX](src/main.tex) · [中文导读与百项研究记录](ProofGuide.md) · [Proof and numerical audit](Audit.md)

**Partial analytical result for PC-2714.** The note combines the common frequencies, rank estimate and thermal embedding of [note 70](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/0ee596554f3a02a3fca98b5f2fb69dfcd0f08ee7/research/v70/output/pdf/velocity-v70.pdf). It does not establish a uniform velocity bound, even in the specified positive saturated model with a fixed transverse field.

- Theorems 1 and 2 keep the exact source while restricting the displacement, exceptional records and positive current to the same packets. The support width is a constant times an arbitrarily small positive power of the scale count divided by the observation time.
- Theorems 4 and 5 and Corollary 6 give signed and covariance estimates at bin width 2/T. The full covariance bound uses padded windows. The signed estimate uses no padding.
- Theorems 7 and 8 combine both thermal marginals with the ordered positive eigenvalues in the actual cyclic spaces. Equation (28a) characterizes the best bound in that relaxation.
- Theorem 9 keeps the entire real covariance. Equation (28c) is an exact trace-norm optimization for a specified relaxation. Equation (28d) makes a uniform bound on this expression sufficient for the model. Numerical comparisons use the differential current on small chains.
- Theorem 10 gives a necessary rank condition. Proposition 11 tests its limitations on a true zero-field orbit with a different observation.

## Reproduction

Use Python 3 and NumPy from this directory.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
```

The first command checks hashes, audits the Lean log and reruns all finite tests. The second also needs Lean 4.35.0 and Mathlib on the search path. The last needs pdfLaTeX with the packages in the source and writes under tmp/rebuild. The released PDF was built offline with Tectonic. Engine and font differences may change pagination.

The 38 Lean statements cover auxiliary algebra. The 12 CSV files include 100 seeded spectra and two 100-step optimizations with 24 parameter settings each. There are 5,396 rows including correlated iterations, repeated diagnostics and zero buckets. See the [audit](Audit.md) for conventions. No row or auxiliary theorem constitutes verification of the registered problem.
