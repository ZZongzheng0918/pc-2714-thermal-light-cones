# Proof audit for research note 67

## Dependencies and scope

The upper bound in Theorem 1 uses the transported cuts, static separation and the receiver tail from [note 41](../v41/README.md) and the pre-exit passage estimate in [paper 64](../v64/README.md), Section 15. The passage time is shortened by a fixed positive power of the double logarithm. No strict linear input is assumed. The contribution of the first, formal leaf is removed by an admissible deterministic guess as in [note 65](../v65/README.md). The lower bound used in Theorem 6 and the previous comparison with displacement come from [note 66](../v66/README.md), equations (45) and (52). The new argument does not reprove all earlier estimates.

## Analytical checks

1. The triangular moving window is continuous and compactly supported. Its convolution with the square of a smooth bump supplies the smooth main test needed for note 66. The two original packets are real filters of a purely imaginary vector. The formula for a channel combines both multiplication sides before any sign is tested.
2. The scale of the independent variable is fixed throughout. Integration in u is integration against S times the original carrier measure. No estimate uses a sum of normalized packet values in place of the original weights.
3. The first leaf can have order-one mass at early times. We explicitly remove it for the sender. The receiver estimate uses a physical cut a macroscopic distance to the left and splits the receiver sum into small and large physical scales. The Fourier restriction in (13) acts on the moving entry alone. This gives pointwise bounds even when the subsequent test depends on the group and carrier.
4. Formula (15) uses a compensating even power to cancel the linear growth of the product of roots on the left. The optional root at the inner endpoint changes the frontier sign and costs only one linear factor. The polynomial approximation uses spatial decay away from the support. A uniform error on a growing interval would not suffice. The sinc power gives Fourier support of order 1/H and controls the extension beyond the outer radius.
5. In (16) the threshold is small enough to absorb the cost of testing the ignored points. The amplitude threshold in the frequency-count result depends on the group envelope. Theorem 1 does not prove a fixed lower amplitude at each extremum. Corollary 4 counts distinct energy differences with nonzero coefficients. It implies no bound on their spacing or degeneracy.
6. In (17) both weights are nonnegative only on ordered pairs. They may overlap. The cancellation in (18) is an estimate on their sum. It does not give the required upper bound for either term separately.
7. The two net signs in (19) use the full receiver list. The third term counts only accepted channels. Excluding rows costs the integral of their absolute net currents. The whole-width test is a separate marginal statement. We do not infer that a signed selection on one partition is a positive selection on every refinement.
8. In Proposition 7 the index called a width is an auxiliary label. The real generator, small early response, disjoint filters and square bound hold. The example has no Ising interactions, no specified transported cut tree and no physical incidence relation between successive arrivals. It disproves a shortcut using fewer assumptions. It does not disprove the registered statement.

## Finite checks

The [scripts](checks/verify.py) recompute 316 rows. Residuals below are rounded up from the reference run. In addition to direct assertions, tabulated values are compared with absolute tolerance 1e-7 and relative tolerance 1e-6 for library variation.

| Table | Rows | Scope |
| --- | ---: | --- |
| [ordered](records/ordered.csv) | 64 | A three-spin displacement with its imaginary Hermitian part. The ordered sum agrees with direct evaluation within 6e-14. The two-product identity has residual below 2.1e-12. The finite taper is piecewise linear. |
| [physical](records/physical.csv) | 4 | Eight sites, h = 0.82, coupling constant 1, inverse temperature 0.12. The noninitial leaf is Q5 P6 with receiver at site 8. Direct combination and spectral filtering agree within 9e-16. The projection normal-equation residual is below 1.1e-11. |
| [sweeps](records/sweeps.csv) | 120 | Synthetic antisymmetric matrices, repeated eigenvalues, both slots and both directions. The same quadrature recovers the packet current within 2.3e-12. Piecewise affine interpolation at all knots agrees within 1.5e-10. |
| [roots](records/roots.csv) | 40 | Prescribed signs with close and separated roots, including the optional sign switch. No sampled sign violations. The logarithmic compensator estimate is checked before exponentiation. |
| [cutoff](records/cutoff.csv) | 40 | A rescaled finite Chebyshev approximation. At degree 2560 the maximum sampled retained-interval error is below 8e-7. Lower degrees have errors up to 0.059. The grid, taper, bump and degrees illustrate the construction. They do not certify the infinite tail or the asymptotic bandwidth. |
| [translation](records/translation.csv) | 48 | The auxiliary translation model. Direct adjacent entries, the cosine coefficient and the sum of identical width terms agree within 1e-12. The measured early norm and finite-step displacement gap are finite-size quantities, not error targets. |

The eight-site calculation uses the actual field and bonds with a numerical transport and a hard spectral restriction on the input. Its currents are small. Its checks are algebraic, with no large-distance inference. The tiny three-site example also has no asymptotic early-silence regime. Its two weighted terms need not yet have opposite signs. No numerical row asserts a failure of linear propagation.

## Formal supplement

The [29 Lean statements](formal/Pair67.lean) check selected identities and scalar implications, including the imaginary sign, separated weights, compensator, clipping inequalities and equal-width example. The [compiler log](formal/Pair67.lean.log) records the source digest and axiom reports. The checks permit only propext, Classical.choice and Quot.sound. They do not formalize Fourier localization, the asymptotic approximation lemma, the entropy argument or the registered solution. [Reproduction commands](README.md) are supplied.
