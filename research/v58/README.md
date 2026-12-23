# Note 58 · Signed thermal currents and the evolution of a Gibbs interval

Zongzheng Zhang · Tsinghua University · 23 December 2026

[Paper, 22 pages](output/pdf/velocity-v58.pdf) · [中文导读](ProofGuide.md) · [Source](src/main.tex) · [Finite checks](records) · [Lean](formal/Pair58.lean)

**Partial analytical result for PC-2714.** The model is the fully saturated transverse-field Ising chain at exponent 5/2, fixed positive field and inverse temperature. The uniform linear window remains open. None of the files here changes the registered checker result.

## Main results

- Sections 7–8 study the first-matching-word example of note 57. Theorem 6 uses an explicit commutator test on an entire one-site orbit. Theorem 7 gives sharp limiting distances in normalized Hilbert–Schmidt norm for equal word lengths. Theorem 8 computes the positive-temperature distance up to a vanishing error for contiguous blocks. The key step compares two imaginary-time slices by exchanging copies across an empty cut. These reachability arguments can be read independently of the earlier cut estimates.
- Corollary 11 applies the two-slice estimate to Gaussian averages of the physical jumps. It excludes a sum of centered readout contributions against a physical slot, even when each width uses its own readout, for the word lengths in the corollary.
- Theorems 1–2 use earlier analytical inputs. The first follows a Gibbs interval by folding the chain. The second treats independent delays up to powers arbitrarily close to one over a specified range of scale ratios. Equation (20) separates selection costs from the entropy change in the free part of an actual packet history.
- Theorem 12 retains signed correlations on the physical orbit. In (43) the diagonal power and correlations beyond the exponential cutoff still need a uniform bound after subtraction of the indicated loss. General non-diagonal operator histories fall outside the readout theorem.

## Reproduction

Run from this folder in an environment with Python 3 and NumPy.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
```

The first command verifies the manifest, audits the recorded Lean dependencies, and regenerates all 205 diagnostic rows in memory. The second needs Lean 4.35.0 with matching Mathlib on the search path. The [record](formal/Pair58.lean.log) contains the actual compilation output and file digest. Its 47 auxiliary statements cover finite algebra, parameter margins, inequalities, the convex step, distance minimization, swap comparisons and the Gaussian exponent. The many-body arguments and registered theorem are outside their scope.

For an optional LaTeX rebuild use `python -I -B reproduce.py --skip-numeric --tex` with pdfLaTeX and the dependencies of the source. The distributed PDF was built with Tectonic. Engine-dependent line breaks may vary.

## What the tables check

| Files under records | Checks |
| --- | --- |
| work, repairs, radius | Matrix work identity, conserved derivative, one- and two-repair counts, conservative explicit radii |
| tracial, echo, asymptotic | Fallback mass, field-only correlation versus direct matrix evolution, short-time comparison and large-word formulas |
| thermal, exchange, contour | Two-slice identity, closed-cut contribution in two copies and Gaussian contour shift for the signed jump and its adjoint |
| folded, signed, selection | Straight transport by numerical integration, reordered exterior spans, time reflection, lag sign and convex minimization |

The finite systems used for matrix diagonalizations have at most seven spins. Larger entries evaluate scalar formulas or enumerate classical configurations. The thermal table's distance_error is a finite-size cross term, which can be appreciable. A negative dual_lower in work gives no exclusion in that case. The selection table uses a synthetic finite-frequency example. These tables do not certify thermodynamic limits, the preceding notes or the full solution. Independent mathematical review is welcome.
