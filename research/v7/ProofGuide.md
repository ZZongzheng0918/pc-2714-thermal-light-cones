# Verification map for PC-2714 research note 7

The note gives analytical arguments. The Lean files prove the named parts listed below. Every theorem in the combined build was checked on Lean 4.35.0 with Mathlib v4.35.0. The source modules here extend the [257-theorem public version](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/4f7312ed306e13bb0433d8456fd247779546adb6). The build is separate from the official full-solution checker.

## New files

| File | Count | Main results |
|---|---:|---|
| [Strip](../../formal/src/Strip.lean.inc) | 6 | The derivative of the threshold has a finite global bound for each positive threshold. The signed current is dominated by the sum of the absolute raw fluxes times this bound. There are also the split-energy identity, a disjoint-strip estimate and a compression inequality. |
| [FluxTree](../../formal/src/FluxTree.lean.inc) | 3 | An induction over a supplied finite tree bounds the total variation. A uniform tree budget on all prescribed physical orbits implies the signed current hypothesis and hence the stated light cone. |
| [Window](../../formal/src/Window.lean.inc) | 6 | The window energy and its finite moving sum are bounded without assuming nesting. The last result is a two-radius vector estimate for a given operator under near, far and overlap bounds. |
| [Orbit](../../formal/src/Orbit.lean.inc) | 6 | Covariance and bounded norm of the physical velocity, Hilbert norm conservation, complementary derivatives and a bound using the smaller of the two projected components. |

The exact input of `upper_of_flux_tree` includes `FluxTreeInput`. At a parent with budget B, k disjoint candidate strips and common child budget b, the total error over all candidates must be bounded by ((k-1)B-kb) times the squared parent norm. The candidate children and their estimates must be provided. The induction charges at most one copy of the parent to all disjoint omitted strips. It does not construct the required trees for arbitrary Hamiltonians.

The unconditional theorem `physical_flux_bound` holds for an arbitrary fixed orthogonal cut on the actual single-site orbit for all real times. It controls one cut. Replacing every term by its maximum and summing would lose a factor proportional to the number of cuts.

## Analytical dependencies

The note uses the spatial real-time estimate, weighted thermal estimates and stability of the projections from the companion note 4. New steps include a concentration bound for the commutator with a weighted spin sum, control of a differentiated transport, selection and summation across radii, the spatial sparsity criterion and the calculation for an extended observable. The generalized rate bound, the large-distance transfer estimates and the asymptotics of the example are outside the Lean audit.

The first matrix experiment uses a dense four-site chain, a local Pauli insertion, a spectral evaluation of the belief-propagation kernel, and an independent orthogonalization of the transported subspace. The second uses eight spins and tests the diagonal formula by direct projection. Its coefficient test uses a single selected cell. The many-cell limit and threshold argument in Section 8 are analytical. Floating-point errors depend on the numerical library.

## Audit trail

The [record](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/da45f3e4019b2140f03398540a9ba25b0efdbc47/formal/records/lean.txt) starts with the SHA-256 of the local assembled file and the compiler version. Each declaration's dependency list is checked against propext, Classical.choice and Quot.sound. The assembly script checks the expected local task digest, builds from the definitions and proof fragments, and prints dependencies. It omits the target theorem of the restricted task. The local assembly and the SSH helper are excluded from this repository. The public proof fragments contain no extra axioms or proof placeholders.
