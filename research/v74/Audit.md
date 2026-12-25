# Audit of note 74

## Scope

The target is the endpoint for a homogeneous one-dimensional transverse-field Ising chain at inverse power 5/2. The analysis is conditional on the fast-sequence reduction in notes 64 and 71. The physical endpoint remains unresolved. No official checker result is inferred from these checks.

## Analytical dependencies and checks

1. The true thermal cut is a transported matrix subspace. The static almost-inclusion estimate comes from note 72. The quiet-time hypothesis, averaged displacement and the current comparison use the earlier reductions. The note cites immutable versions of the inputs.
2. The pulse uses angular frequency and an L2 normalization. Its tail and the polynomial approximation are estimated after integration, with padded multiplicity three. There is no division by a small packet norm. The high and low gap tails follow from the one-site moment and the commutator of H with the initial Z.
3. In Theorem 3 the positive spectral projection is taken **between** covariance square roots. Directly projecting the covariance need not give a subdensity. Mass and physical marginal claims apply to exact densities. The finite trial spaces are used for dimension and bounded form tests.
4. The frequency bin has width 1/tau. A diffuse mass bound is an extra hypothesis. Without it use the cumulative mass in (13). The projected subspaces in other padded intervals need not be orthogonal unless the pads are disjoint.
5. The triangular signed integral counts both edges. The estimate using an exact low-frequency plateau is separate from the stronger pointwise estimate using the soft multiplier. The latter has no low-frequency gap in its residual.
6. A delay may vary between frequency intervals within one common window. It must be shared by the columns of each interval in (19). The prefix pullback is S* z S^{-*}. Using S^{-1} on the left introduces an unwanted factor (SS*)^{-1} inside the modular product. The new compressed coefficient is recovered by the inverse of the positive prefix matrix in Theorem 8. The erroneous transformation is retained as a negative control in the test suite.
7. The Gibbs maximal-eigenvalue estimate uses [King, Theorem 3, equation (26)](https://arxiv.org/pdf/quant-ph/0204172). The upper bound can be vacuous for a dense many-body spectrum. It is not required for Theorem 11.
8. The long jump in Theorem 10 is charged before taking adjoints. Its selected cost is averaged on the true input, using note 66. Notes 69 and 71 supply the exceptional-record and signed-current estimates. The entrywise real part of the signed form is used on the real subspace.
9. Theorem 11 uses the measured Gaussian estimate in note 64 and the entire array approximation in note 65. The anchored spin score is shifted by at most a bounded amount in square-root norm. The true ancestral path is restored only after applying the spectral separation estimate. This avoids multiplying its replacement error by the full score norm. At level r the candidate list is common to all columns at a given grid and time. A selected set for a column can have at most D to the power 3 minus sigma groups with 0 < sigma < 3 fixed. Removing either restriction is unproved.
10. The sparse exchange counterexample uses infinite temperature and order-one bonds at growing distances. It violates the physical spatial decay assumption. The clock is an independent observation-space test. Neither is a counterexample to PC-2714.

## Numeric protocol

The same 100 cases appear in three searches. Each has 100 updates, yielding 30,000 search rows. A row is an optimization step. The 400 additional rows contain 100 pulse tests, 100 clock tests and 200 slot tests on 100 subtrees. The numerical trials use 3 or 4 physical spins, include both signs of energy differences and apply thresholds chosen for finite-size diagnostics. The clock has 51 to 89 modes. No finite-size scaling extrapolation is used.

For a case take the last row in each search. The combined upper dimension is the minimum of best_rank in optimize.csv and upper in envelope.csv and amplified.csv. The lower dimension is lower in envelope.csv. The separate count is separate in optimize.csv. The sums of the separate, scalar, combined and lower counts are 298, 275, 228 and 193. Agreement on 79 cases includes 17 zero and 62 positive brackets. Missing agreement on 21 cases is recorded. All comparisons are floating point with a conservative numerical zero tolerance. Individual iterations can be sensitive to eigensolver conventions across platforms.

The column lower_bound in optimize.csv is the subgradient lower bound for a convex surrogate objective. It is not a lower bound on the feasible dimension. In contrast, lower in envelope.csv uses a constructed subspace and a continuous-time interpolation allowance. The latter addresses the finite early and late constraints only.

In packing.csv the maximum residual of the corrected modular identity is below 7.3e-12. The negative control reaches 0.375. Five empty positive selections are explicitly flagged by positive = 0 and use a single Fourier column to test covariance order. In corners.csv the last two columns compare the worst generalized thermal ratio of the delay assignment against a discrete bound from telescoping and Cauchy–Schwarz on eleven consecutive shifts. The test uses a two-spin diagonal score. The time support does not wrap at those shifts. The measured, sylvester and telescoped columns are ordered on both slots.

## Formal and build boundary

The Lean file proves 46 auxiliary algebraic statements. The script audits the recorded output, source hash, number of theorems and axiom lists, allowing only propext, Classical.choice and Quot.sound. Recompilation is optional and independent of the numerical run. Neither the spectral selection argument nor the physical endpoint theorem is formalized. The package contains only the listed files. Temporary build products and environment paths are excluded.
