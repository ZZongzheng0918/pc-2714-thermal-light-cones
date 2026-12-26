# Verification and falsification record

The paper treats a fixed positive transverse field, inverse temperature, and common positive coupling prefactor. Uniform constants can depend on all three. No uniform lower bound as the field vanishes is asserted.

## Logical dependencies

1. The fast-sequence premise and three tests are imports, with versions pinned in the bibliography. The present estimates do not independently reprove the baseline cone theorem. The early concentration argument uses the same orbit at both ends.
2. The common physical detector needs the mixed-delay bound for a whole register. Pointwise smallness of the response would not justify interchanging the order of optimizing a measurement and choosing a history.
3. The signed scalar integral is oriented for negative observation times. Early control uses differences of primitives. An absolute early source bound is neither needed nor obtained. A uniform absolute bound holds only for the last short interval on the tested records.
4. The physical tags in Section 8 avoid their own prescribed endpoint windows. The actual dressed cut differences need not be positive or orthogonal physical multipliers. The examples with stored positions change the initialization. The separation bound permits arbitrary phase choices. It does not give a velocity upper bound on its own.
5. In the conditional estimate the normalizing probability enters the entropy upper bound and the partition estimate with opposite signs. In the stronger proof the original projection must be restored after the gap restriction. The analytic improvement assumes an additional exponential moment of the tagged inputs. Zero-mass tags are omitted.
6. The true trajectory uses a real thermal projection. The observation inequalities use the complex span. The argument exploits that the latter kills the entire subtracted part. Replacing complex strings by an orthonormal thermal basis without the Gram bound would be invalid.
7. The two-time inverse can cost the inverse cube of the step. The error estimates include that factor. An approximate reconstruction of the input is not a suppression bound on its output.

## Finite checks

The table records the largest observed absolute errors rounded upward. One step consists of one best response on each member of a 100-case grid and the corresponding point of the other nine scans. There are 100 steps. Only the detector optimization uses feedback from the preceding step. Raw tables contain 10,000 rows each. The companion summary gives extrema across the parameter grid for every step. These are numerical checks and controls, not independent analytic research cycles.

| Table | Quantity checked | Result |
|---|---|---|
| minimax | Worst gap between running certificates at step 100 | < 0.00552 |
| flux | Moving-interval signed primitive | < 2.7e-12 |
| clocks | Four independent delayed components | < 1.8e-15 |
| gram | Oriented Laplace boundary | < 1.3e-15 |
| jets | Skipped-site coefficient | < 1.9e-14 |
| localtag | Split of physical and isolated references | < 9e-16 |
| oldspace | Covariance basis reconstruction | < 1.6e-15 |
| slots | Rotation of the common two-slot covariance | < 1.6e-15 |
| observations | Single-spin squared generator norm identity | < 3.7e-14 |
| reconstruct | Signed correction in the inverse formula | < 1.3e-15 |

The four-spin reconstruction residual itself reaches about 0.759 on broad packets. The small reported error is for the identity including its correction. A deliberately wrong adjacent sign in the flux check gives an error above 0.19. A deliberately wrong boundary sign in the Laplace identity gives an error above 0.4. The two-slot covariance uses adjoints on the last two axes only. A preliminary test incorrectly transposed the carrier axis too, triggering an assertion. The corrected implementation was run again.

The numerical grid uses five field values, five inverse temperatures and four durations. In addition, checks/patterns.py enumerates first- and third-order Pauli selectors including the signed cubic paths, with 253 chain and source configurations. checks/conditional.py uses all pair interactions in a nine-spin compression, an exterior tag, and three temperatures. No numerical extrapolation or empirical constant enters the proof. Floating point replay tolerances are in checks/base.py. The exact enumeration uses integer Pauli codes. Eigenvectors within degenerate blocks and numerical thresholds can be sensitive to the linear algebra library.

## Formal scope

Pair78.lean contains 23 auxiliary algebraic facts, including noncommutative identities, signed endpoint arithmetic, and norm budget inequalities. The replay checks the source digest, statement names, and permitted dependencies on standard Lean foundations. The analytic arguments in the paper, the earlier notes and the registered target have not been formalized here. No new official checker verdict is claimed.
