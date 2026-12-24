# Proof and computation audit for note 69

This is an internal review. The estimates in the paper require mathematical review beyond the auxiliary Lean and numerical checks.

## Input lemmas and scope

The bibliography pins the earlier notes at commit d89c2935d645c6eeefd0749712a335d458207804. The operator comparison from note 68 applies to a sublist by setting the other weights to zero. The tree comparisons and real-time estimates in Sections 2–5 are inherited from notes 41, 62 and 64–68. In particular the reduction (22) is an input. The manuscript gives the argument for the new restrictions conditional on those earlier results. The registered problem has a wider class of interactions.

## Checks on the reasoning

| Question | Resolution in the manuscript |
| --- | --- |
| Can the sender end with negligible score left? | Pay a final as well as an initial segment, including its first increment. The active record then has both a large initial score and a large remainder. |
| Do the output events for different score levels need to be disjoint? | No. Compare the selected map with the original bounded operator on disjoint input blocks. The operator errors are summable even with the square-root sender factor. |
| Does testing several times require commuting projections? | No. Each defect in the telescoping expansion is tested on the same arrival. The new observation grid is independent of the original sender array. |
| Can one ignore very small norms after spectral filtering? | No. The uniform lower singular bound in (29) controls normalization on the entire prepared space. The stationary exterior assumption matters here. |
| Can exponentially many locations evade the right-marginal argument? | Yes at the shorter marker length in Section 9. The proof keeps a blank between a block and its tag, and a separate blank before the fallback. |
| Is a uniformly bounded thermal second moment enough? | Theorems 9 and 11 distinguish the thermal second moment of a particular global switch from an operator bound on a derivative. |
| Does conditioning cost a constant for arbitrarily many blocks? | Bounds depend on each fixed number of blocks. The probability of an extra hit given all those conditions uses isolation of just one additional block. |
| Can one replace the inverse Gibbs density by its operator norm? | That would lose a volume factor. The three ordered exponential expansions in (47) retain a full rare probability for every block in the union. |
| Does a uniform analytic continuation exclude every modification? | No. Theorem 13 smooths the operator before completing it to a Hermitian unitary on spins preceding the tags. It preserves the far high event. |
| Are odd moments truly independent at high temperature? | At zero inverse temperature they vanish. For small positive inverse temperature the invertible rescaling in (52) uses a strictly positive Gram matrix. Matching uses the transformed coordinates at the actual temperature. |
| Where is the positivity of the bonds used? | In the rotation Jacobian all contributing growth paths have the same sign. The star contribution alone is nonzero. This argument makes no claim for arbitrary signs. |
| Can the construction match the entire measure by sending the moment order to infinity? | No such passage is justified. The temperature range, time, recovery mass and separation constants may all change. |
| Is the endpoint proved? | No. The static tests can be large for a short interval without creating a large signed current. A bound such as (54) on the actual orbit would suffice. |

## Finite calculations

[verify.py](checks/verify.py) regenerates the values from fixed formulas and deterministic seeds. The data contain 404 rows. Each test has analytic assertions in addition to the CSV comparison. The CSV comparison uses absolute tolerance 1e-7 and relative tolerance 1e-6 to allow changes of numerical libraries.

| Table | Rows | Test and limitations |
| --- | ---: | --- |
| [gaps](records/gaps.csv) | 90 | Deterministic normalized score lists including flats and steps. The shifted output here is idealized. |
| [products](records/products.csv) | 36 | Noncommuting positive contractions. The forward and adjoint defects need not agree as vectors. |
| [triangles](records/triangles.csv) | 48 | Repeated energy labels, strict and weak truncations, rectangular stacks and a right projection that need not commute with the density. |
| [subspace](records/subspace.csv) | 24 | Open chains of 3–6 spins, a uniform compact time kernel and four prepared columns. The finite Fourier identity uses a discrete circle. |
| [switch](records/switch.csv) | 128 | All sign choices for small switches, with a real cat input. Tests the exact marginal and sign-averaged energy identity. |
| [conditional](records/conditional.csv) | 42 | Conditional input and output maps, trace duality and the inverse density cross sum. The smallest gain is below one in a non-dilute example. The lower bound is checked with all blocks selected, where no unselected hit remains. |
| [moments](records/moments.csv) | 36 | Seven spins. Two-parameter rotations match the first two original moments numerically. The first three even derivative rows also test the triangular Jacobian. |

The last table uses two simple Pauli strings as perturbations. The sixth-moment differences include both signs. A positive gap in Theorem 13 uses (51) and a large enough first even moment of the perturbation. These seven-spin strings do not implement the asymptotic construction. No finite table simulates a thermodynamic limit or certifies a bound uniform in system size.

## Formal checks

The 38 Lean statements concern scalar estimates, products, order, commutators and the final implications of the conditional test. The log is checked against the source digest, theorem names and standard Lean axiom dependencies. There is no formal proof here of the comparison estimates, Gibbs inequalities, limiting arguments, moment matching theorem or registered PC-2714 statement.
