# Scope and checks · Note 76

## Dependency audit

The new analysis concerns the fixed uniform transverse field and the fully saturated positive coupling profile only. In particular the Gibbs-path proof is for a spin Hamiltonian with nonpositive off-diagonal elements after a basis change. The comparator in Section 12 has different interactions. All older papers used here are linked at pinned revisions in the bibliography.

| Input used | Where it enters | What it does not imply |
|---|---|---|
| Notes 71, 72 and 74, fast sequence, early and late times | (2), selection in Section 2 | A fixed positive lower bound for the optimized tail probability |
| Note 72, Theorem 1 | (1), (16), (46) | That the physical projections are actually nested |
| Notes 66, 74 and 75, signed localization | (3), (21), (22), (31) | Positive current from a large magnetic statistic |
| Note 65, Sections 2–3, projection and transport arrays | (42)–(44), Lemma 13 | An operator-norm transport error of order inverse distance on arbitrary inputs |
| Note 64, Sections 3–4, global marked norm | Sections 1, 3 and 6 | A uniform bound for the nonlinear remainder |
| Note 75, Sections 4 and 11 | (42), (48), (51) | A uniform velocity bound |

Section 9 proves the Gaussian estimate used for the anchored events directly by a pair of marked replicas and block connectivity. Other results imported from earlier notes retain their original dependencies. The new proofs are analytic arguments. The older inputs have not been formally verified here. Equation (46) needs the separation estimate on two tents for unit times only. Its proof uses random-offset averaging before optimizing width, and short time smoothing before differentiating the smooth multipliers. Neither step takes a spatial supremum in place of a squared array sum.

## Quantifiers and possible failure modes

1. The new carriers need not diagonalize the older pulse density. The common block has length comparable to R, which can be smaller than n. The common time interval has length comparable to S. The estimates apply on a hypothetical sequence satisfying (2).
2. Equation (19) is pointwise for the selected packets. Equation (20) uses a time-smoothed physical orbit. Equations (23)–(25) concern localized signed forms. Equation (29) is time averaged and allows a different exceptional set for each superposition.
3. Rank removal in (36) and (55) is per cell and includes time in the output space. A single dominant frequency can make the guaranteed rank zero. No spectral density hypothesis is used without being stated.
4. Conditioning on a different time at each position requires the maximal bound (46). Within a given position the same delay is used for all frequencies in (53)–(56). The cutoff in (55) acts on the reconstructed error. It is dropped only for the summed input bound (56).
5. Lemma 13 uses an isolated suffix with a fixed tensor factor on both sides of the pairing and a uniformly bounded multiplier. The right-tail estimate uses all flips on a common untouched block at once. The left-tail estimate uses vector truncation. Formal endpoints contribute zero discrepancy.
6. The actual orthogonal remainder is retained in (61). Neither projected dynamics nor a short Taylor expansion is used as a substitute for the full Heisenberg evolution.
7. Proposition 15 uses real hopping with a different decay and a nonlocal change of basis. Its rapid propagation is compatible with the registered problem remaining open.

## Finite checks

Each table has 100 case identifiers with 100 rows each. Runs mix adaptive searches, optimization updates, grid samples and parameter sweeps. These are not 80,000 independent systems or 100 independent proofs. The small-chain calculations use double precision and the Gibbs transport is integrated with 48 fourth-order Runge–Kutta steps. Replay tolerances are absolute 1e-7 and relative 1e-6. Finite differences or optimizers alone would not certify the asymptotic constants.

| Table | Main check | Limitation |
|---|---|---|
| [physical](records/physical.csv) | Adaptive window and packet search, exhaustive final check over 92 short windows, thermal Parseval identities, derivative and spatial variation | 4 spins and a discrete Fourier window |
| [coherent](records/coherent.csv) | Recompute the most negative sampled direction by direct evolution | Frequencies and weights do not implement the asymptotic selection theorem |
| [clocks](records/clocks.csv) | 100 updates of separate times and a graph-normalized direction per system, with restarts. Compare with the common-time optimum and a sum of largest eigenvalues | Width two, a restricted 12-dimensional input space and 25 trial times |
| [optimize](records/optimize.csv) | 100 feasible conditional-gradient iterations per system, exact directional line search, trace-dual support check and running lower bound | The radii are imposed finite test values |
| [strings](records/strings.csv) | All nonempty flip masks, real projected generator and nonlinear residual, complex combinations and squared gap tails | Small-volume checks do not estimate uniform decay constants |
| [replicas](records/replicas.csv) | All 64 dominating graph configurations on four spins and random local tilts of the doubled measurement law | Tests the comparison for the two observed times only |
| [example](records/example.csv) | Wave residual, motion on a space-time rectangle and crossing trace norm | Discretized comparator envelope |
| [clifford](records/clifford.csv) | Exact five-spin evolution versus coefficient evolution, bare projection versus suffix weight | Bare projection identity only |

The parameter and step numbering starts at case 0 and step 1. In the first five tables the 100 case index runs over field, inverse temperature and time-scale choices. Some static quantities repeat. The least eigenvalue example is reproducible in the coherent table at case 70, step 13. The clock comparison at case 0 has a nonzero difference even at width two.

The recorded Lean transcript contains 41 checked auxiliary theorems and their dependency lists. It covers elementary variational, scalar and algebraic identities only. No registered Solution.lean is supplied. The local package tests and the registered machine checker answer different questions.
