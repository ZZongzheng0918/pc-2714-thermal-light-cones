# Note 59 · Rare magnetization and noncommuting thermal currents

Zongzheng Zhang · Tsinghua University · 23 December 2026

[Paper, 15 pages](output/pdf/velocity-v59.pdf) · [中文导读](ProofGuide.md) · [Source](src/main.tex) · [Records](records) · [Lean](formal/Pair59.lean)

**Partial analytical result for PC-2714.** The uniform linear window remains open. This supplement concerns the saturated transverse-field Ising model at exponent 5/2. The registered Lean theorem has no proof in this repository.

## Findings

1. Theorem 1 controls a square sum of trace norms with inverse probability weights. The local flags are diagonal. The operations on their ranges and an arbitrary common left memory can be non-diagonal and entangling. Theorem 2 gives exponential suppression for rare weighted magnetization events. The proof exchanges two copies of the Gibbs path outside the quantum regions. Theorem 4 records the cost of access to a growing past.
2. Theorem 5 treats a single projection and changes the weight to account for the mass after a quantum operation. Theorem 6 applies these results to compositions of Gaussian averages of two real jumps at unrestricted time separation. Equations (15)–(17) control the conditional deviation from the Gibbs prediction. The scalar kernel multiplying the Gibbs mean is still unknown.
3. Theorem 7 uses a separate time-frequency argument without a readout assumption. Unless the sum of individually minimized powers is unbounded, exceptional speed requires positive remote correlations persisting after independent choices of long box averages for the pairs in (20).

The return reduction uses the current estimates of notes 52 and 58. Sections 1–6 give the thermal estimates separately. The final section explains why centered tests alone cannot suppress the mean.

## Reproduction

From this folder, with Python 3 and NumPy installed, run

```sh
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
```

The first command verifies the manifest, audits the recorded Lean dependencies and regenerates 250 numerical rows in memory. The second compiles 40 auxiliary lemmas using Lean 4.35.0 and matching Mathlib. See the [compiler log](formal/Pair59.lean.log). The scalar and ring lemmas cover sign, graph, variance, truncation, normalization, shift and frequency estimates. They do not formalize the physical theorems.

For an optional rebuild with pdfLaTeX, run `python -I -B reproduce.py --skip-numeric --tex`. The distributed PDF was built with Tectonic. Pagination may vary by engine.

| Table | Finite calculation |
| --- | --- |
| gram | Noncommuting insertions, memory subtraction, trace duality and one-sided normalizations |
| swap | The disconnected contribution for a cut with quantum insertions on the same or opposite slices |
| tilts | Magnetization tails, two-slice probabilities and the tilted covariance matrix |
| returns | Two time shifts of a width-one jump on four spins, both Gaussian contour factors and the conditional trace |
| history | Removal of the count cutoff in small histories |
| graph | Exact enumeration of independent edge configurations on up to six vertices |
| windows | The common shell and window multiplier bounds for synthetic finite spectra |
| grouping | The eight classes with a finite increasing surrogate cutoff |

Matrix calculations use at most eight spins. The checks distinguish identity residuals from physical effects such as nonzero connected contributions. The tables do not validate any thermodynamic limit or replace independent mathematical review.
