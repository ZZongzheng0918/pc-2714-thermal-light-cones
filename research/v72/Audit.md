# Proof and computation audit · note 72

## Logical dependencies

The static order estimate (2) comes from note 41. The model, cut flow, early-time and annular inputs in (3)–(7) are those used in notes 70 and 71. These inputs are not proved again here. Note 71's selected sender is optional in Proposition 2. The new positive-subspace claims concern the family constructed in this note. They do not give a bound on every eigenvalue of the old sender.

1. In Theorem 1 the radius recurrence has a free small coefficient. It is chosen before induction. Compress on both sides before summing shells. Taking a triangle inequality over all cuts would lose a factor of the chain length.
2. The covariance is the real part in a real basis. Time reversal of each sample separately preserves the two marginal equations. This is why the optimized trace cost for a fixed current can still overestimate signed transport.
3. The source in Lemma 3 is an oriented integral also for negative displacement. Inequality (11) controls all receivers through the same vector. No union bound over the chain is used.
4. The common Gram bound (28) is obtained before restricting to small norm and small penalty. The two discarded codimensions add. The estimate for arbitrary thermal subtractions uses one pair chosen before the frequency lists. The polynomial test in Theorem 5 drops the subtraction.
5. The probability density in (5) is a Cauchy smoothing. Only after paying the total outside-padding cost of order b/w is it replaced by the raw ordered masses. The stronger count (27) requires the separate bin bound.
6. The three-atom multiplier is positive at real frequencies. Its zeros are evaluated at a complex shift. The receiver correction in (35) is spatially supported, imaginary Hermitian and polynomially bounded. Removing that support condition would incorrectly cancel the entire signal.
7. The singular cutoff in (39) is on a linear map of skew forms. In (40) it is on receiver vectors in three translated spaces. In (41) the projection acts on the full cyclic space. Neither the dimensions nor their probability weights can be substituted for one another.
8. In Theorem 8 transposition reverses the gap and adds the thermal multiplier. The comparison generator changes the evolution by at most time times bin width. The final orbit uses the original generator. Only the observation has been replaced. In Proposition 9 the prefix representation depends on the commuting Hamiltonian.
9. No estimate here proves a uniform bound on (37) or a contradiction to (26). In particular an early vector may have very small receiver norm for ordinary locality reasons.

## Finite checks

All [tables](records) are recomputed by [verify.py](checks/verify.py) with the [common routines](checks/base.py). In total there are 3,496 rows. Independent rows, optimization steps and analytic arguments have different meanings. The tolerances for replay are absolute 1e-7 and relative 1e-6, with tighter identity checks inside the calculations.

| File | Rows | What is tested |
|---|---:|---|
| boxes | 100 | Independent quadrature of tilted boxes, zeros on the lattice and response off the lattice |
| clock | 24 | Travel on finite cycles of length 32 times the distance, with four cutoffs. This samples the dispersion only |
| inverse | 100 | Three-site true cuts, three-atom inverse, receiver fit and the three translates |
| masses | 100 | Ordered sums before and after Cauchy smoothing |
| measure | 100 | Oriented source, conjugation and density |
| physical | 48 | Two to four sites, transport ODE, projection checks, signed derivative and trace norm |
| polynomial | 100 | Taylor truncation from independent circular quadrature |
| rank | 100 | Common Gram restriction, positive penalties and paired eigenvalues |
| shadow | 100 | Orthogonal assignment within a spectral bin and propagation error |
| signs | 24 | Two-level oscillation with signed and folded averages |
| solve | 2,400 | 24 finite parameter sets with 100 steps each |
| straight | 100 | Nonnested neighboring projections, distant nesting and interpolation |
| stress | 100 | Same parameter sets as inverse on the entire numerically occupied spectrum |
| velocity | 100 | Finite-time shift formula and the trace tail estimate |

In the 100 matched cases the three-bin residual is at most 6.5e-15 relative. In the larger space the range is 0.1000 to 0.5987. Gap values are grouped by nine-place rounding and groups of norm at most 1e-9 are discarded. The skew map uses cutoff 0.2. Of the 30 occupied directions, 28 survive a separate receiver threshold of 0.01. The predicted 378 pairs agree numerically with the retained count. The early receiver maximum sampled on 31 points is at least 0.7657 in all these examples. This prevents a fast-sequence interpretation. A finite threshold has no exact rank interpretation without a conditioning bound.

In solve, the two gauge terms are fitted by orthogonal projection in the Frobenius norm. The simplex descent uses a smoothed sum of singular values with smoothing parameter 0.002. The best unsmoothed feasible cost divided by the initial ungauged equal mixture has median 0.2115. This compares different feasible choices and does not certify an optimizer, isolate a gauge benefit, or extrapolate to large volume.

## Verification boundary

The standalone Lean file checks 48 auxiliary identities with the printed axiom dependencies. The finite-dimensional analysis, the comparison construction and the registered theorem remain outside that formalization. The public record contains the arguments and the reproducible tests, with no credentials or private task files.
