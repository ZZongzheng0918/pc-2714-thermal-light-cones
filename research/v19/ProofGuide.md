# Review guide for research note 19

[Paper](output/pdf/exceptional-subspace-v19.pdf) · [Numerics](checks/slab.py) · [Previous paper](../v18/output/pdf/critical-magnetization-v18.pdf)

This is a partial analytical result for the homogeneous model at exponent 5/2. It relies on the companion notes. The physical linear cone and the registered theorem are open here.

## Reading the claims

1. Theorem 1 concerns the compression of a positive contraction to the complement of a single spatially localized projection. Equation (9) is an angle bound. A high spectral subspace need not be contained exactly in the common space. The construction fixes the observation family, height, orientation and length of the terminal input slab. Arbitrary system sizes consistent with that length are covered.
2. Theorem 2 is an implication from a bound at polynomial volume. The clock is inherited. The schedule can acquire extra Pauli pulses and the exponent can deteriorate. A fixed inverse power of one's choice is possible with sufficiently strong input powers and corresponding budgets. No constant-size diagonalization is asserted.
3. Theorem 7 uses actual surviving projected paths for (26). The controlled experiments occur in a separate sufficient condition. An experiment violating a sufficient condition would not disprove the physical estimate.
4. Proposition 8 applies to every erasure pattern up to its stated total size. Each pattern uses its own reduced projection. Repeating the argument cannot remove the remaining input sites at the same exponent.

## Points to check closely

- In Lemma 3 the initial condition is on the marginal of an arbitrary positive input. The identity for the row norm uses the positive square root. Each padded arc has moving speed fixed before applying note 15. The total number of inserted kicks can exceed the original budget in the positive integral. The bound for large counts uses the trivial probability cap.
- The duality in (15) uses a positive majorant on the terminal input slab. Sum these majorants before applying a single spectral cutoff. Gibbs weights of spans of noncommuting projections cannot be added directly.
- The Gibbs split on the right uses small imaginary-time comparison. A comparison of full Gibbs states by a constant in positive order is unnecessary. Keep the scalar interpolation in (23) when making the prefactor arbitrarily small as a power of time.
- In Lemma 4 the swap registers are grouped by spatial coordinate. The ends commute only after localizing the edge generators. The uniform bound is independent of the particular sequence of inserted tensor Pauli products. Note 18, Lemma 4, supplies the dimension-independent finite-range step.
- Equation (18) counts all long bonds touching the buffers and those skipping them. Both powers of the range matter. For fixed inverse powers take the range proportional to the square of time and buffer length proportional to that range times the logarithm of time. For common exponential compression use the larger buffer from Section 8.
- In Lemma 5 the two applications of Cauchy–Schwarz are on measured amplitudes. The post-expansion integrals are positive. Rates in the enlarged list include both colors even for exterior pairs that restrict to the identity. The majorant in (21) is unnormalized.
- Apply (24) before discretizing the remaining controls. The polynomial truncation concerns the positive majorant on the retained chain. The grid bounds a supremum of probabilities for each density, using the same grid for all densities.
- The site-count argument for (30) only needs the margin for intervals longer than the new moment scale. Keep the magnetization sign inside the sum in (26). The exponent gain does not apply to the old event.
- The rank-one example in Section 13 illustrates why a statement about an effect's Gibbs weight cannot exclude every large eigenvalue. It is an abstract effect, with no claim of realization by an allowed control.

## Checks

The [scalar slab lemmas](../../formal/src/Slab.lean.inc) and [reservoir lemmas](../../formal/src/Reservoir.lean.inc) add 28 results to the previous 514. The [audit](../../formal/records/lean.txt) covers these auxiliary declarations. The operator arguments remain paper proofs. The script uses ordinary trace, signed durations, noncommuting rotations, suffix replacement, single and double positive expansions, and 40 tests of partial traces and Pauli averaging. It makes no large-time extrapolation. The archive excludes the restricted task and the assembled Lean input.
