# Note 75 · Verification and scope

## Logical dependencies

The finite spin problem in Section 2 fixes positive coupling, field and inverse temperature. All constants are allowed to depend on these fixed parameters. The manuscript cites immutable copies of earlier notes. Its analytic claims rely on the estimates it imports. In particular, no computer calculation certifies a volume-uniform constant.

| Input | Use |
| --- | --- |
| Note 64, Sections 2–4 | Thermal concentration, marked norms, weighted propagation over one step |
| Note 65, Sections 2–3 and 6 | Arrays of actual Gibbs cut maps, moving prefix tests, bounded time derivatives |
| Note 72, Theorem 1 | Tail localization at a cut, including the tensor inequality for arrays of position functions |
| Notes 66 and 74 | The current decomposition, its signed Gaussian comparison and the selected form in (44) |
| Note 74, Theorem 3 and equation (9) | Exact selected densities, ranks, early and late position tests and narrow carriers |

The exact eigenvectors in Sections 11.5–11.6 are taken real. Eigenvalues below n^(-4) are omitted when a unit-vector thermal bound is required. The dropped trace vanishes by the rank estimate. The projected polynomial spaces from note 74 need not retain the same covariance order.

## Checks on the argument

* In (13) the supremum may depend on the frequency interval and the group. The columns of a fixed interval use a common time for that group. The positive excess in (14) is summed only once. Taking all groups without subtracting their thermal caps is unjustified.
* Equation (27) sums all sufficiently distant earlier left cuts with separate delays. It requires a distance exponent strictly below one. The ordered products in (21) have a smaller cut range and a variation condition. The weak space in (20) can contain a large part already on the right.
* In (35) one common delay and the one-site global thermal budget enter. The comparison model in Proposition 13 uses an extended input. For a common delay the band condition in (42) cannot be removed by adding (41) at different delays. The lower bound (43) discards only a nonpositive contribution at label zero.
* In (46) the matrix-element multiplier is a difference of two commutators. Small separations use the affine approximation on a pair of tents. Large separations use the marked estimate on the lower input, with the adjoint and reversed time when the lower side is the test vector. Multiplying a sharp position spectral projector by an input would not supply the required marked norm. The proof first inserts physical cut projections and only then pays for the approximation by cut differences.
* The outer factor d in the sum over large widths in (47) must be included. The residual bound after the array replacement is of order d^(-1/2). The marked part is of order sqrt(Λ/d), summable on dyadic d above Λ. The signed comparison applies to the full masked vector before any selection of individual records.
* In (49) popular positions are defined by grid probability. The smaller radius Λ for the final overlap count gives a vanishing weighted error. The primitive of the suppressed region has norm at most C n Λ^(-6). The narrow carrier supplies an independent factor O(Λ²/n).
* The conclusion (50) concerns the outside of a new list for every column, time, grid and score. It is compatible with high power inside that list. The entropy statement after (51) concerns what remains after removing the largest atoms. It does not lower bound every untrimmed column entropy.
* In (54) a single signed multiplier works for any subset of cells. Averaging signs leaves the primitive unchanged because the ramps have disjoint interiors. Choosing the positive and negative discrepancies separately gives a total absolute error bounded independently of the cell count. The mask can depend on time because the difference of the unmasked primitives is taken at a fixed time before integration. The conclusion in (52) is about a time average.
* Corollary 22 uses unmasked cell currents on one retained real packet at a time. The bound on the sum of their variations uses a differentiated band projection. A norm bound on the discarded spectral tail alone would not control its derivative. Instead the uniform error is paid once per cell, giving O(m K_* n^(-2)). The time intervals may differ across packets.

## Numerical record

The tables have 80,300 rows. Rows on a given system can be highly dependent. The 100-iteration experiments include adaptive searches and deterministic sweeps. The mathematical proofs stand separately from these counts.

| Table | Rows | Purpose |
| --- | ---: | --- |
| [moving](records/moving.csv) | 10,000 | Repeated varying cut delays on a 13-point grid and adaptive selection on three input columns |
| [histories](records/histories.csv) | 10,000 | Exact sinc Gram integral, quadrature cross-check, thresholds and projection losses |
| [entropy](records/entropy.csv) | 10,000 | Adaptive list choice and entropy inequalities on synthetic arrays |
| [stopping](records/stopping.csv) | 100 | Balanced word, Walsh transform, thermal hit law and two-frequency Gram identity |
| [signed](records/signed.csv) | 10,000 | Direct displacement versus signed tree allocations at 100 delays per case |
| [aligned](records/aligned.csv) | 100 | Analytic sums and lower estimates for an aligned comparison generator |
| [exact_wave](records/exact_wave.csv) | 100 | Dense evolution of the comparison generator and direct checks of the signed expansion |
| [twists](records/twists.csv) | 10,000 | Finite second differences of powers and direct phase conjugations |
| [localization](records/localization.csv) | 10,000 | Localized displacement, primitive and exact transfer remainder |
| [tents](records/tents.csv) | 10,000 | Coarse and fine interpolation, nonzero offsets and gap test |
| [cells](records/cells.csv) | 10,000 | Ten blocks of ten subset optimization steps per comparison system, with exhaustive sign and subset checks |

The spin calculations use three or four physical sites, hence two or three interior cuts. The finite masks are diagnostics. They do not realize the scale hierarchy of the asymptotic argument. In signed.csv the sign comparison uses the last row of each case. In 76 cases the separately optimized rate sum exceeds the best joint rate by more than 1e-8. The largest gap is about 0.56114. In histories.csv the field named op_visible stores the operator norm restricted to the weak space. In localization.csv the clipped and strict columns store the localized and primitive displacements. The error column checks the transfer identity after the output commutator correction. In cells.csv the generator is a comparison matrix and the sign average is exact up to floating point error.

## Formal scope

The 70 auxiliary Lean statements check noncommutative and scalar algebra, including the two telescoping orders, the second-difference product identity, an affine cancellation and the elementary sign and cell calculations. The fresh compiler output is compared against the expected names and standard axiom lists. No arbitrary new axiom, omitted proof or native decision shortcut is allowed by the audit script. The script verifies a source hash and the recorded compiler version. Numerical tests use floating point linear algebra. Neither set of checks formalizes the analytic light-cone theorem.

## Open step

A bound of order o(v²) for the trimmed integrated record power in (50) would contradict the fast sequence. A different sufficient bound would control the sum of the positive signed local averages in (52) by o(v). The independent-spin example realizes broad positive record power but no transport, even with many candidate positions deleted. An argument about signed current or about dynamical accessibility of the exact packet family is still required.
