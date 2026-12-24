# Internal audit of note 71

## Scope of the arguments

This is a conditional failure analysis. Equations (3)–(7) import the physical estimates in notes 64–70. The paper links previous versions at commit 0ee596554f3a02a3fca98b5f2fb69dfcd0f08ee7. The physical propagation reduction and signed cut expansion are inputs, with no claim of a new proof or independent formal certification here.

| Point checked | Result or limit |
| --- | --- |
| Global phase | Multiplying the initial Pauli letter by i leaves quadratic forms unchanged. Undo that phase to use note 70's Hermitian rigidity statement. |
| Early times of both signs | The source integral from 0 to a negative shift is oriented. The available early time is halved to leave room for the half-step shift. |
| Truncation and width | The exponential moment in the filter normalization cancels the original coefficient exactly. Only the observed error is small to every power. A factor of n would destroy that argument. The centered average has norm O(n/τ). |
| Sign | The current is purely imaginary and self-adjoint. The real even component enters at least once. A real symmetric contribution would not satisfy the skew identity. |
| Bins and intervals | The unpadded signed bound uses the Poisson-smoothed carrier law. The full covariance bound uses raw spectral masses and padding on both sides. A last partial bin works in the parity splitting. The overlap count is bounded on a tiling. |
| Multiplicity | Equal gaps contribute one vector to the cyclic subspace. Small numerical tests group to ten decimal places. The theorem uses exact equality. |
| Marginals | The unmodified right test and the modularly transformed left test are distinct. They are applied before the spatial cuts. A single test across the intervals is paid only once. No assumption of simultaneous measurements on two branches is used. |
| Optimization | Positive tests in (28a) and zero-mean skew tests in (28c) have different domains. The latter require the whole line, or including the missing complements. The real part is taken entrywise in a real basis. Kernel directions have zero mass by positivity. |
| From a signed set to the whole line | The lower bound in (28d) uses (3), (6) and Plancherel. Positivity on a subset alone cannot imply it. |
| Rank demand | Equation (29) is conditional on the failure sequence. The count in (30) further needs a bin-mass upper bound. The paper has not proved that assumption for the noncommuting model. |
| Comparison | The observation in Section 10 uses late orbit samples and a synthetic output weight. The orbit itself is exact. The comparison sets h to zero. It cannot disprove the claim for physical cuts. |

## Finite calculations

All calculations use floating point. None is used to certify a continuum constant. The checks run with one BLAS thread. The numerics implement direct thermal transport by a fourth-order Runge–Kutta scheme and QR in the Hilbert–Schmidt space. In the small chains the displacement sums all internal cuts, not a macroscopic middle list. The example grids therefore test identities and optimization procedures, not the asymptotic failure hypothesis.

| Table in records/ | Rows | What was tested |
| --- | ---: | --- |
| physical.csv | 48 | Nonzero fields, 2–4 sites. Gibbs transport, exact source, both shift signs, skew reduction, differential current and odd component. |
| average.csv | 36 | Centered averaged displacement on 2–3 sites. The omitted endpoint term is visible, up to 0.158. With it the maximum residual is below 3e-16. |
| translation.csv | 48 | Both translated marginals on 2–3 sites, including nonzero translates. Residuals below 5e-14. The deliberately unweighted left test differs by 0.120–0.680. |
| pole.csv | 8 | A single line gives bounded even synthesis and odd squared norm above 255 on a list of 256. |
| bessel.csv | 100 | Five seeded spectral families with continuous samples, tied lines, tight single clusters, two clusters and an evenly spaced grid with uneven masses. |
| covariance.csv | 100 | The maximum ratio of a leading covariance sum to its raw ordered masses on the grid reached 1.587 rounded up. Constant one is not used. |
| signed.csv | 100 | An unpadded weighted signed test and comparison of the two equivalent cross terms. |
| receiver.csv | 100 | After seeing the integrated data, the same real receiving space is fitted for the entire interval. Direct integration agrees with the selected eigenvalue sum within 3e-16. |
| control.csv | 32 | A separate smooth time observation on 4–7 classical spins, normalized to norm one. Late readout exceeded the initial one in 24 rows. All eight reverse comparisons are retained. |
| witness.csv | 24 | Two restricted rank-one tests on the uncompressed small-chain space, with coefficients on a finite grid. Four instances reduced the ordered price by more than 1e-7. |
| opt.csv | 2400 | The relaxation (28a) on cyclic spaces with two unrestricted positive tests, one frequency region and the empirical covariance eigenvalues. |
| phase.csv | 2400 | The real covariance (28b), the zero-cost skew directions and the trace distance in (28c), with the physical differential current. |

The four 100-row tables reuse the same 100 spectra. They do not represent 400 independently sampled spectra. The compact filter in the quadrature uses a discrete symmetric approximation to the time kernel and a smooth spectral cutoff. It tests the finite formulas. The rapid tail estimate in Section 3 uses a smooth time density in the proof.

## Two optimization checks

In opt.csv use only carrier samples with differential current above 1e-11, to avoid counting roundoff around zero. Eight of 24 configurations have no retained signal or no active window. Their 100 positions are explicit zeros. On the other 16 configurations, six reduced their ordered prices by more than 1e-7, with best relative improvement of about 18.2%. Nine have a feasible relaxed value within 1e-7 of the original price. A feasible value is a lower bound on the maximization in (28a), not a lower bound on the true current. The restricted grid and the compressed optimization have different baselines.

For the search direction in (28a), maximize a linear form on the weakly majorized positive matrices with a quadratic penalty α‖G‖²/2. In a descending eigenbasis with eigenvalues e, the candidate spectrum is the positive part of (e−q)/α. Here q is the nonnegative decreasing least-squares fit of e−αd by merging adjacent violating blocks. This gives the multipliers for the prefix constraints by successive differences. The script checks feasibility, ordering and complementarity. A projected step on each positive matrix uses backtracking. The reported bound always uses the original unpenalized eigenvalue formula. The feasible check rescales a running mean by both largest normalized marginal eigenvalues.

In phase.csv the real covariance is factored only on eigenvalues above 1e-12. Compress all real skew right and left physical basis directions and keep their numerical span by singular-value decomposition. Project an iterate to the affine space of residuals, then apply singular-value soft thresholding to its reflection and add the difference to the iterate. Each reported upper test uses an affine residual. Each lower test uses a contraction orthogonal to the retained directions. Both are numerical tests of the truncated relaxation. The code checks the actual current against the source identity and the computed bounds with tolerance. There is no claim of exact optimizer convergence.

All 24 nonzero-field phase checks improved on the ordered eigenvalue comparison, by 14.1% to 58.9% with outward rounding. Freezing the real covariance already gives much of the gain. The further skew subtraction alone removed at most 21.7%. The comparison uses the differential current, not the selected current in (28d). There is no measured exponent improvement.

## Formal supplement and reproducibility

Pair71.lean checks 38 auxiliary algebraic implications, including the source sign, spectral weighting, sum bounds, marginal algebra and rank threshold manipulations. The log records the compiler version, source hash and axiom reports. It is independent of the official challenge. No claim is made about formal proofs of the Fourier analysis, physical cut identities, optimization duality or the endpoint. Rounding in eigensolvers and iterative trajectories may vary with numerical libraries. The release replay compares the saved tables with absolute tolerance 1e-7 and relative tolerance 1e-6.
