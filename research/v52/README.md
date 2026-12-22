# Successive jumps of thermal operator fronts

Zongzheng Zhang · Tsinghua University · 22 December 2026

[Paper](output/pdf/velocity-v52.pdf) · [Proof guide in Chinese](ProofGuide.md) · [Source](src/main.tex) · [Previous note](../v51/README.md)

**Partial analytical result for PC-2714.** We consider the positive, exactly saturated Ising chain with exponent $5/2$ at fixed positive inverse temperature and fixed nonzero uniform transverse field. The uniform bound in [note 51](../v51/output/pdf/velocity-v51.pdf), equation (61), remains open even for this model. The unrestricted task covers more general Hamiltonians.

## What the estimates control

* **Theorem 1 and Corollary 7.** Combine arrivals at each receiver before applying the thermal bound. For an earlier width $D$ followed by an emission at $d\le D$, (44) sums the moduli of individual pairings over the entire triangle with a square cost on the earlier coefficients. The lags can depend on the smaller width. Equation (45) imposes a gap for the corresponding result with an adjoint or the full signed map. The reversed order is different.
* **Theorems 5 and 6.** One residual works over a band of widths and a continuous time interval. On the actual pair of orbits in (39), one can subtract fields of earlier arrivals, preserving the lag tests of note 51 on the last emission. The earlier maps used for the subtraction stay exact.
* **Lemma 8 and Theorem 9.** The coefficients of the regularized least squares fit change with every cutoff. Equation (48) charges them to a telescoping sequence of positive operators. Equation (50) bounds the total change in the pairings by a constant times the square root of the regularization strength, with the prescribed choice of gaps.
* **Corollary 10.** If a fast block with speed parameter $v$ exists, one can retain order-$v$ signed current while the total squared response of the sending residuals to arrivals at their own widths is $O(v^{-2})$. At zero lag either the difference between nearby cutoffs carries a large signed current, or the contribution with identical cutoffs remains large after removing any sufficiently small constant times $v^4$ widths at each time. The abstract example in Section 11 illustrates the first possibility with a specially prepared extended input. It does not describe preparation from a single spin.

## What still needs review

The proof uses the earlier moving thermal estimate, receiver maps, prefix bound, and measurement reduction. See [14](../v14), [36](../v36), [41](../v41), [45](../v45), [47](../v47), [50](../v50) and [51](../v51). Review should check the truncation before the event split in Section 4, the summation over very distant receivers in (29)–(30), and the common time variable used to sum different fits in Section 10. The estimates require independent mathematical review. Neither alternative of Corollary 10 has been excluded for a genuine one-site orbit.

## Verification

Run `python -I -B reproduce.py` here with Python, NumPy and SciPy. It verifies 21 SHA-256 entries, audits the recorded results of 34 auxiliary Lean statements and recomputes 532 rows in [eleven tables](records). Add `--lean` with Lean 4.35.0 and matching Mathlib on the search path. Add `--tex` with pdfLaTeX to rebuild under `tmp/rebuild`.

The projection and displacement checks use chains with three to six sites. The [phase test](records/signed_pairs.csv) uses six sites, two widths and a time-shifted test on the same orbit. It tests algebraic identities, without the sharp positive spectral projection of (38). The [inverse test](records/inverses.csv) uses noncommuting finite Gram matrices. The other tables include abstract generators, controlled grids and synthetic data. Finite tests cannot establish an asymptotic estimate.

The [Lean file](formal/Pair52.lean) and [log](formal/Pair52.lean.log) include the weighted Schur estimate, its finite time sum, the algebraic identity for noncommuting inverses in (48), and the scalar inequality for the matched current. The analytical estimates have no complete formal proof here. The registered task still lacks a completed Solution.lean.
