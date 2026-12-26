# Audit of the interval and pressure arguments

[Paper](output/pdf/velocity-v84.pdf) · [One row per step](iteration-summary.csv) · [Reproduction](README.md)

## Dependencies and proof boundaries

The proof uses the setup, channel estimates, pool bound, mollified displacement and three-cell pairing of [note 83](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/3a22b293ff68b8b4db00d0ea57188608b54e0a88/research/v83). The uniform tilt estimate used by Lemma 5 is from Supplement B.2 there. Earlier analytical inputs remain subject to external mathematical review.

| Claim | Point checked | Limitation |
|---|---|---|
| Theorem 1 | Both translations in the bilinear estimate are applied at a fixed shift before the supremum. At a fine input level only endpoint pieces of two incomplete blocks contribute. The weight costs \(O(pNT/S)\). | The error is summed over lengths. The prescribed final length may be exceptional. |
| Theorem 3 | At a fixed block, its subinterval selection can vary by edge. Only a positive lower length fraction is used. | These averages do not necessarily define feasible delay laws in note 83. |
| Theorem 6 | The two physical marginals come from the same measured vector for every magnetic length. Empty prefixes are kept. Infima are taken before charging everything to the whole time block. | No claim that a conditioned pressure drop is controlled by the unconditional initial entropy. |
| Equations (A)–(E) | The inverse of the truncated exponential uses a convergent geometric series of adjoint shifts. For varying entrywise delays, smoothing precedes the norm estimate. | A uniform box cannot replace this inverse. The broad objective is a separate sufficient test. |
| Proposition 7 | Integration by parts includes both edges of each physical time interval and the derivative of the weight. The single-spin source has an exact primitive. | The low exclusion shrinks as the interval grows. |
| Theorem 8 and Proposition 9 | The top-sector test uses a genuine nonzero gap, with order proved by a positive-coupling comparison and the polar entry of a bidiagonal matrix. The sector estimate sums disjoint departures from the rightmost tree path. | The hot example uses a last leaf and a prepared state. The exclusion uses a linear residual suffix. |
| Equations (P1)–(P5) | The calibrated pressure uses the Hessian limit at fixed volume first. The projection uses the true prefix marginal. Skew-adjointness is used for the full dynamics before splitting shells. The sign of the modular multiplier selects raising frequencies. | The exponent in the transfer cutoff does not remove the square root of the pressure drop. The small-scale additive error still matters. |

The main interval proof and the prefix response were reviewed separately within the research session. This is internal checking. The [Lean file](formal/Pair84.lean) and [transcript](formal/Pair84.lean.log) cover only finite algebra such as the bilinear cost, quadratic certificates, noncommutative rearrangements and final contradiction under explicit inequalities. They do not prove a spin-chain theorem.

## Finite studies

Each CSV uses case and step indices from 0 through 99. The summary uses human-facing round numbers from 1 to 100. Two searches adapt to preceding steps, while three studies vary a parameter. There are 50,000 data rows.

- [Convex search](checks/convex.py) · [data](records/convex.csv). In each of 100 three-site settings, Frank–Wolfe performs 100 exact quadratic line searches on a grid. The final mean squared objective is 0.189671 versus 0.303329 with uniform grid weights. The largest final difference from the grid lower certificate is 0.048234 rounded up. The continuous lower estimate is positive in only 24 cases. This is a finite sampled-time surrogate using bond commutators with thermal cuts. It omits the large-chain masks. A numerical lower estimate does not enclose floating-point or Gibbs-transport error.
- [Dyadic search](checks/haar.py) · [data](records/haar.csv). At each step optimize independent shifts and signs, then each of the two unit vectors in turn. This probes the bilinear estimate on periodic grids. The largest objective is 6.071530. Different initial vectors can converge to different extrema. Floating-point ties may change the selected branch on other platforms.
- [Prefix response](checks/prefix.py) · [data](records/prefix.csv). Independent marginal Sylvester equations check both cuts. A first implementation also solved the full-space Sylvester system numerically, producing an idempotence discrepancy above \(10^{-9}\) on an ill-conditioned case. The full-space projection is the identity and is now set exactly. The nontrivial cuts still solve their equations. The largest final idempotence discrepancy is below \(9\cdot10^{-13}\). The finite-memory Hessian is compared with the limiting metric at a fixed projected observable. The experiment uses a cubic transition profile for the one-sided split.
- [Filter sweep](checks/broad.py) · [data](records/broad.csv). Includes 20 controls concentrated on zeros of a box multiplier, a truncated exponential test, and an independent signed support-function check.
- [Open-chain order](checks/order.py) · [data](records/order.csv). Lengths 2–101 at 100 field ratios. Direct five-spin calculations compare the saturated and nearest-neighbor matrices. The weakest slack against the elementary square-root bound is above \(7.9\cdot10^{-8}\). The smallest singular pair may need its relative orientation fixed at machine precision. The code checks the absolute raw entry as well.

These data are diagnostics. Neither the case count nor the number of search updates is a count of independent mathematical proofs. The squared minimum still has general upper estimate \(CpN\) in this reduction. No lossless endpoint bound or full submission is claimed.
