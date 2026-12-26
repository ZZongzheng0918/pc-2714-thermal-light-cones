# Reproduction and scope audit

## Status

The analytic claims are research arguments with explicit imports from the author's earlier notes. No claim of independent peer review, complete Lean verification or resolution of the registered problem is made. The proofs of the fast-sequence implications use the stated inherited reduction. The global analytic vector estimate, recent-source estimate and nonlocal control do not assume a fast sequence.

## Checks of the argument

- The Gaussian event bound uses a squared-magnetization threshold proportional to (d³/m)^(1/2) on a block of nominal size m. Its smallest exponent is proportional to d³.
- The short-history clock may vary across positions. The exponential-window clock is common to all positions at a given register value. Moving a different long clock into each output would invalidate the isometric sum in the error estimate.
- The marked estimate on a terminal path truncates its ancestry first. Accumulating a constant loss at every level up to the full system size would be invalid.
- Clamped endpoints are handled by the thermal norm of the full string sum. The tail argument uses a midpoint cut only when it lies in the physical list.
- The derivative step uses a uniform second energy-gap moment for the linear synthesis map. The short recent integral in (56) is an integral of norms after propagation and record selection. It does not control the unobserved forcing.
- The two likelihood splittings act separately on disjoint output events. A simultaneous noncommuting factorization is unnecessary.
- The auxiliary control in Section 13 uses the prescribed Hamiltonian but changes the initial observable and the sampling interval. Its chain can be very large. It separates unsigned cost from response at one selected level, with no claim of forward superlinear motion.

## Computational ledger

The 100 indexed steps run over 100 settings in each of 12 tables. They are optimization iterations, cumulative mixtures, time samples, repeated adversarial inputs and parameter sweeps. They share data. The 120,000 rows do not constitute 100 independent proofs, independent statistical trials or estimates in the thermodynamic limit. The summary takes maxima of absolute values unless prefixed by min. The recorded data use 13 significant digits. Reproduction uses the tolerances in checks/base.py.

| Table | Computation | Diagnostic |
|---|---|---|
| thermal | Thermal Gram inverse iteration and Pauli channel interpolation | Extrapolation error below 8.1e-13 |
| evolution | Five-spin real string projection and local degree | Squared nonlinear fraction up to 0.9683 |
| phases | Tilted pulse versus reflected time law | Paired current below 6.7e-16 |
| source | Interfaces, cut source, linear exchange | Centered derivative error below 1.2e-9 |
| band | Gap multipliers on sampled matrix elements | Compact multiplier error below 1.1e-15 |
| joint | Likelihood and entropy of cumulative mixed states | Positive mixing gap above 0.068 in some cases |
| balance | Three groups and an optimized imaginary receiver | Signed quadrature error below 2.5e-15. Reversing an edge can cause errors above 4.5. |
| persistent | Three-spin singular subspace and unitary register mixing | Aligned mixing residual below 1.8e-15 |
| delayed | Full real string projection including imaginary Z-ending columns | Source quadrature error below 1.8e-15 |
| splitting | Two independent row splittings with a common pulse | Reconstruction error below 1.2e-14 |
| imaginary | Power iteration and both evaluations of imaginary time | Evaluation error below 8e-16 |
| tags | Controlled strings and an effect shared by all times | Right marginal error below 2.2e-15 |

An initial development test for delayed propagation used an incomplete real subspace. The archived test constructs all complex strings and checks its real projection against an independent implementation. The tabulated errors compare identities at the same finite numerical precision. They do not certify the convergence of the transport integrator.

## Formal scope

The 44 auxiliary Lean theorems cover algebraic identities and inequalities including the controlled involution, window scales, mixed terms and cut signs. The driver checks for proof holes and validates the recorded axiom lists. The analytic inequalities, physical spin dynamics, asymptotic bounds and official challenge are outside this file.
