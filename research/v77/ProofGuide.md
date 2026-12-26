# Proof guide for note 77

The shortest route to the new long-delay result is Sections 1–3, the definition of the linear projection in Section 7, the definition of its forcing in Section 10 and Sections 12–13. Sections 4–9 also give separate restrictions on shorter histories.

## Dependency map

| Result | Essential input | Limitation |
|---|---|---|
| Lemma 2 | Dyadic magnetic columns and the prefix commutator | The score forces a joint event on far disjoint intervals. It need not be large on one prescribed interval. |
| Theorems 3–5 | Weighted block rows, Pauli interpolation, spectral binning | The two input decompositions generally do not commute. |
| Theorem 11 | The adjoint restricted to singular values at least d to the power −A | Both cost tests hold in the same subspace. Its thermal weight does not control its dimension. |
| Theorems 13–14 | Differentiation along the true trajectory, cancellation at a common cut | These are signed balance formulas. Extensive absolute variation is possible. |
| Lemma 15 | Arbitrary thermal spin flips from note 76, bounded crossing strength | It gives a uniform analytic vector for every coherent linear string sum. |
| Theorem 16 | Lemma 15, uniform terminal estimate, distant prefix tails | Excludes recent forcing on selected records. It does not bound the entire time integral from zero at arbitrarily late times. |
| Theorem 17 | Coarse spatial grouping, conditional likelihood factorization | A fast sequence forces at least exponential growth in squared speed of the supremum of a conditional relative entropy. This cost can grow with volume. |
| Theorem 18 | Packet lower bound and receiver rank inequality of note 76 | The rank budget may be zero. The common clock can depend on both pulse variables but is shared by all output positions. |
| Proposition 19 | A distant conserved label for a separated Hamiltonian, then true evolution | A nonlocal initialization and a selected observation window. No counterexample to PC-2714. |

## Why two spatial scales matter

For dyadic magnetic level r, d is defined in Section 2. The record needs high magnetization on blocks starting at length 2d³. At a single label the global thermal bound therefore gives exponential smallness in d³. An unrestricted sum over all labels would consume that gain.

Section 12 pays for the near labels through a count that is exponential with a smaller exponent. Distant string endpoints are summed in shells using propagation from a midpoint cut. The same argument for arbitrary earlier inputs uses telescoping of contiguous coarse groups before a spectral expansion. The result contains no count of all sites. A difference quotient is used only after establishing uniform control of the second derivative of the whole string synthesis map.

## How to read the new obstruction

In (64) subtract low-cost approximations from each of two possible slots, then synthesize the physical receivers and form the packets. The positive signed sum (65) and the post-deletion power (66) refer to this very same array. Equation (67) gives a sufficient unsigned target. Proposition 19 shows that the unsigned quantity may stay large even for an input that produces little magnetic response.

A direct signed route is to bound (45) for the single-site trajectory. Another route is to retain the receiver maps in (64) and bound their overlap with the excess from the likelihood decomposition. Doing so would need to distinguish information already stored in a nonlocal input from information generated on a single-spin history. The paper proves neither upper bound.
