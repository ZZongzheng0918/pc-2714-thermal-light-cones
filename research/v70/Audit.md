# Internal review of note 70

The PDF is a research preprint. This review explains what is conditional, where cancellation is needed, and what the executable tests cover.

## Analytical dependencies

All prior notes are linked in the paper at commit 3d54ef926e9229de4cd761fceb38652e02fad8a6. The physical early-time bound uses the entry and ordered cut estimates of notes 41, 64 and 67. The displacement on failure, width expansion and orbit tail are inputs from note 66, which in turn cites the earlier decomposition. The static selected current and definition of the two-end record test come from note 69. Sections 3–7 are finite-dimensional arguments after the early-time hypothesis. The comparison chain in Sections 12–13 uses explicit conditional expectations in the actual single-flip sector.

## Points checked

| Possible failure | Resolution or remaining assumption |
| --- | --- |
| Taking a sum of signs after changing the receiver | Both the center and output direction are fixed throughout each detuning sweep. No simultaneous claim for an arbitrary intersection over directions is used. |
| Losing a power of the observation time in the early error | The proof estimates a Poisson average of the squared truncated transform. It discards a single small set of centers before choosing directions. |
| Applying the logarithm at a zero | The central value is nonzero when the test is invoked. Zeros of the nontrivial rational boundary function are integrable in the logarithm. |
| Confusing the sign of a probability with that of a cross term | Equation (19) concerns a real quadrature of a complex overlap. The quadratic test uses the square of an analytic function. Replacing that square by an absolute square in the support argument would fail. |
| Hidden spacing assumption on the Hamiltonian | Exact degeneracies count once. Equation (22) also treats sufficiently narrow groups with multiplicity cost. It does not impose a gap on the spectrum. |
| Using the geometric expansion outside convergence | The proof uses its finite remainder identity, valid away from the pole for all real arguments. The powers of the sinc window pay for polynomial growth. |
| Concluding divergence from a tiny pointwise lower bound | The lower bound in (20) decays exponentially with the time-bandwidth parameter. Its sum alone cannot close (24). |
| Replacing the physical displacement by an arbitrary vector norm | The one-sided shift includes an explicit source over the first time unit. Its cost after the displacement operator uses the stronger unit-time estimate. |
| Bounding absolute rows of the frequency kernel | The complex Cauchy kernel is compressed before absolute summation. Only the discretization and smooth remainder use absolute row sums. |
| Treating the full receiver as the displacement | Equation (32) uses an earlier list with macroscopic separation. In passing to (31), parity splitting enforces frequency separation. Low-rank fits must be common to an entire interval. |
| Omitting the initial letter in the rigidity theorem | Without the initial letter, equality only fixes evolution from the candidate's own input. The first comparison explicitly tests this distinction. |
| Replacing exact dynamics by small generator error | In the second comparison the residual is of order 1/T. The construction preserves the Gram but need not preserve a Hermitian thermal factor. It cannot be used as an exact physical history. |
| Extrapolating from the diagonal chain | Both comparison theorems set the transverse field to zero. The positive-field question is left open. |

## Reproducible checks

[verify.py](checks/verify.py) contains deterministic tests with independent identities and CSV comparisons. The stored tolerances for the tables are 1e-7 absolute and 1e-6 relative. Direct identities have separate assertions. The fixed small systems below are examples for implementation checks, with no claim about asymptotic constants.

| Data | Rows | Checks |
| --- | ---: | --- |
| [gram](records/gram.csv) | 48 | Nonzero transverse field on 4–6 sites. Integrate the thermal transport ODE, split at three actual cuts, compare the full and decomposed Gram, and check regularized prediction. |
| [carrier](records/carrier.csv) | 48 | Exact finite spectral resolvents, common source, phase bound and the two-carrier one-step shift with a physical cut. The phase column records a signed excess over the upper bound. |
| [poisson](records/poisson.csv) | 36 | Cauchy angular quadrature of the logarithmic inequality. The directions and spectral weights are synthetic and deterministic. |
| [poles](records/poles.csv) | 36 | Complex root sign, cancellation at selected poles, finite geometric remainders and the window bound. The examples test the algebra without requiring the asymptotic degree fraction. |
| [packing](records/packing.csv) | 40 | Complex off-diagonal kernel, absolute comparison and vector factorization on 4–256 carriers. The table compares operator norms after multiplying by the spacing. |
| [rigidity](records/rigidity.csv) | 60 | Five energies with a mixture of two incorrect gaps that preserves the full input Gram. Check the deficit and exact mean over starting times. |
| [diagonal](records/diagonal.csv) | 48 | All configurations on 5–12 spins. One short marker tests the tag formula, nested conditional expectations and unchanged Gram. |
| [frame](records/frame.csv) | 24 | Finite time quadrature and exponential of a compressed real skew operator. The last-tag test increased in 20 of 24 cases. The four contrary cases remain in the table. This toy uses a short tag, not the large multiscale event. |
| [rankbudget](records/rankbudget.csv) | 36 | Separate bounds for even and odd bins, a leading eigenspace chosen after forming the covariance, and the ordered probability sum. |
| [oscillations](records/oscillations.csv) | 27 | Finite Fourier sums. Check the early-only identities for the linear and quadratic tests and count signs for three phases. |

The 42 Lean checks cover auxiliary algebra for these estimates, including a finite geometric identity and noncommutative commutator expansions. The main theorems rely on analytical arguments that have not been formalized. The official checker and its earlier outcome are unchanged.
