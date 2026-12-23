# Scope and audit of note 65

## Analytical dependencies

Theorems 1 and 8 use the grid and static projection estimates of [note 41](../v41/README.md) and the Gibbs and locality bounds of [paper 64](../v64/README.md). Theorems 6 and 13 also assume the earlier current reduction recorded as equation (16) and a bounded mean coarse cost. The paper states the reduction explicitly. Those earlier arguments have not been re-proved in this note.

| Point checked | Reason it matters |
| --- | --- |
| Product comparison of diagonal events | The sign-path argument bounds ratios even for rare events. It does not order the two Gibbs matrices. |
| Opposite triangular block | Equation (12) uses the invariant range of the transported multiplier. The ordinary diagonal multiplier can fail that identity. Removing long columns in the suffix norm gives inverse distance in (8), which makes the array sum convergent. |
| Dependence on the grid | In (14) both whole trees have grid-independent initial vectors. Only afterwards is the proof restricted to a coarse parent. |
| Offset and conditioning | The polynomial time factor in (4) constrains the Gaussian smoothing exponent. Exceptional probabilities are paid before conditioning. The position predictor can read growing prefixes. The pattern list only has the external data and the position. |
| Derivative of the cuts | Differentiating the unit-time norm bound directly would be invalid. The proof first controls three derivatives and then takes a central difference at a scale depending on the gap. The mean leaf energy is bounded, without any assertion that every normalized leaf has bounded energy. |
| Strings | The return expansion controls ratios of complex partition sums by induction. The nonreturning sites give real diagonal fields of bounded strength on the others. The estimate deteriorates as the transverse field goes to zero. |
| Response weighting | Section 8 uses the factor a_d twice in Cauchy–Schwarz. The posterior spin estimate loses a_d² in its lower bound. These factors are retained even for rare events. |

The elementary counting example at the end is an obstruction to a direct entropy inference. It does not exhibit a fast trajectory. Equation (24) remains an open uniform estimate. A positive moment can overestimate the signed current.

## Recomputed diagnostics

| File | Rows | Test |
| --- | ---: | --- |
| [cuts](records/cuts.csv) | 54 | Four-site transports from a Runge–Kutta integration of the cut equation. Check the invariant range, triangular formula, diagonal comparison and transported probability. |
| [energy](records/energy.csv) | 96 | Exact four-spin dynamics, all four shifts and recursive derivatives. Recompute the derivative at the leaves independently. |
| [strings](records/strings.csv) | 84 | All entries of short-time unitaries for two through eight spins. Check the odd-site bound, the curvature and the integrated derivative identity. |
| [hazard](records/hazard.csv) | 45 | Compare recursive binary risk with log loss for geometric first hits grouped into cells. |
| [permutations](records/permutations.csv) | 5 | Enumerate finite involutions, their trace and the last changed spin, including fallback. |
| [tilt](records/tilt.csv) | 96 | Reweight exact four-site leaf laws in each orientation. Construct increasing-prefix guesses and posterior lists. Check the probability budget, the binary loss identity and conversion to the original probability. |

The last table uses short illustrative prefixes and a bounded two-spin weight to exercise the change of measure. It cannot realize the asymptotic distance hierarchy. These finite tests do not certify a uniform exponent. On the recorded runs the triangular residual was below 3.6 × 10⁻¹⁵ and the derivative reconstruction error below 2.4 × 10⁻¹⁵. The undressed invariant-range defect reached 0.158. The projection can change the total energy difference squared, as the energy table illustrates.

[Pair65.lean](formal/Pair65.lean) contains 33 auxiliary results, including the exact noncommuting remainder, the shell insertion, derivative identities and tilted scalar estimates. The [compiler output](formal/Pair65.lean.log) includes the source hash and axiom report for every theorem. Neither the full analytic argument nor the registered Physics Commons statement was compiled.
