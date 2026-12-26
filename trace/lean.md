# Development of the Lean supplement

This is a retrospective technical summary of work on 14 December 2026. It supplements the earlier trajectory with links to the checkable artifacts. It omits private paths, user messages, credentials, and gated definitions.

1. The [first stage](../formal/src/Ballistic.lean.inc) assembled the non-nested projection recurrence. [Spin](../formal/src/Spin.lean.inc) connected it to the task's actual observable and norm definitions. This yielded conditional upper-range results and complete results for structured families.
2. The [second stage](../formal/src/Power.lean.inc) removed distant bonds only at selected cuts. Bounding their cost and evolving the remaining layers gave a polynomial window for general couplings. This argument does not yield the registered linear time scale.
3. The [filter calculation](../formal/src/Gaussian.lean.inc) moved the frequency approximation to the decoupled Hamiltonian. Transporting the two operators separately gave an exact output identity. Reversing the sign in the phase failed the finite-dimensional test as expected. See the [residuals](../formal/records/examples.txt).
4. The [ODE bounds](../formal/src/FlowBounds.lean.inc) show how to handle normalization, inverse transport and distant probe errors given the equations and Gibbs congruence. The [initial hypothesis](../formal/src/Affine.lean.inc) includes existence of the required flows and the one-step bound. At this stage both obligations were open.
5. The combined local input was checked with Lean 4.35.0. After extracting the portable archive, the reconstructed input was byte-identical to the checked file. The [audit](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/86c6eaf0c7026fb0b563f2df49ac67cc31b68a1c/formal/records/lean.txt) records the input digest and the axiom dependencies of all 192 declarations. No full solution was produced by that run.

## Exact transport and single-site estimates

6. [The scalar kernel](../formal/src/Kernel.lean.inc) was constructed from a summable family of two-sided exponentials. The [shifted cotangent sum](../formal/src/HalfPole.lean.inc) keeps its finite boundary term. Continuity supplies the zero-gap identity. [Gibbs](../formal/src/Gibbs.lean.inc) proves the exact integral norm.
7. The [Picard construction](../formal/src/Dyson.lean.inc) and [noncommutative divided difference](../formal/src/Duhamel.lean.inc) give [both transport equations and the terminal Gibbs identity](../formal/src/Transport.lean.inc). These discharge the transport premise in the previous release.
8. The [time-averaged test](../formal/src/TimeAverage.lean.inc) recovers a uniform short-time bound by splitting the unitary evolution. As [the block example](../formal/ProofNotes.md) illustrates, averaging still permits highly polarized inputs that obstruct the desired exponent for the natural decomposition. A separate [signed score](../formal/src/Drift.lean.inc) uses only actual one-site trajectories. The [instantaneous rate](../formal/src/Current.lean.inc) has a checked formula. A bound independent of chain length has yet to be proved in general.
9. In the numerical sector test the dressed matrix unit and the physical single-site probe initially shared a Gibbs weight. Correcting the initial data separately recovered the analytical sector formula. A noncommuting example checked the transport sign and a nine-site example checked the rate against centered differences at positive and negative times. See the [test code](../formal/transport_checks.py) and [record](../formal/records/transport.txt).
10. The [combined audit](../formal/records/lean.txt) now covers 257 theorems. The registered theorem is still open in Lean. The original checker verdict applies to the three unchanged manuscripts.

## Supplement of 18 December 2026

This is a retrospective summary. OpenAI Codex assisted with the analysis, implementation and checks.

1. The velocity estimate for the physical one-site orbit and a bound using both complementary projections were checked in [Orbit](../formal/src/Orbit.lean.inc).
2. [Strip](../formal/src/Strip.lean.inc), [FluxTree](../formal/src/FluxTree.lean.inc) and [Window](../formal/src/Window.lean.inc) record finite splitting and averaging statements. A uniform budget on physical descendants remains a hypothesis.
3. [Note 7](../research/v7/output/pdf/thermal-current-v7.pdf) gives analytical estimates and a limit of moment-only arguments. The [matrix diagnostics](../research/v7/records/flux.txt) test the thermal projections and the selected-cell formula at finite sizes.
4. The audit now covers 278 theorems. The signed rate for general physical orbits at and below the critical exponent remains unresolved.

## Signed currents and frequency cancellation, 18 December 2026

This retrospective summary records the additional research assisted by OpenAI Codex.

1. [Net](../formal/src/Net.lean.inc) keeps the signed integral and allows one additive error. [Balance](../formal/src/Balance.lean.inc) verifies a sufficient estimate on pairs of frequencies.
2. A separate discrete extrapolation argument uses conjugate phases. Its application to the cumulative spectral measure is analytical. A nearest-neighbor transfer example limits the scope of the sign-change test.
3. The [finite diagnostics](../research/v8/records/signed.txt) test spectral reconstruction, phase cancellation and endpoint transfer. The [combined audit](../formal/records/lean.txt) covers 306 theorems. The general linear window remains open here.

## Frequency cancellation, 18 December 2026

OpenAI Codex assisted with the following supplementary work.

1. [Tails](../formal/src/Tails.lean.inc) and [TailBound](../formal/src/TailBound.lean.inc) estimate an absolute cumulative cost using two quadratic forms. [Grid](../formal/src/Grid.lean.inc) and [Cover](../formal/src/Cover.lean.inc) formalize conditional implications.
2. [Detrend](../formal/src/Detrend.lean.inc) checks the finite filter estimates. The projection formula and passage to continuous variables are on paper.
3. [Finite diagnostics](../research/v9/records/tails.txt) compare a direct spectral-window sweep with the coefficient expansion. The [audit](../formal/records/lean.txt) now covers 332 theorems. The universal variation bound is still open.

## Total variation, 18 December 2026

OpenAI Codex assisted with the following supplementary work.

1. [Nodes](../formal/src/Nodes.lean.inc) compares variations on a discrete grid. [Band](../formal/src/Band.lean.inc) includes the scalar estimates and shifted front sums.
2. [Phase](../formal/src/Phase.lean.inc) gives a conditional implication for the thermal target. The unrestricted phase estimate remains open.
3. [Finite diagnostics](../research/v10/records/windows.txt) compare phase rotations of projected vectors with the spectral formula. The [audit](../formal/records/lean.txt) covers 349 theorems.

## Research note 11

The [thermal derivative](../formal/src/Tangent.lean.inc) removes the stationary component. The [channel estimates](../formal/src/Channels.lean.inc) use orthogonality. The [finite dephasing estimates](../formal/src/Dephase.lean.inc) accompany the continuous argument. [Five-spin checks](../research/v11/records/ising.txt) compare independent evaluations of the same samples. The shared audit now includes 361 named results.

## Research note 12

The [norm comparison and score estimate](../formal/src/Remainder.lean.inc) accompany the resonance calculation. [Switches](../formal/src/Switches.lean.inc) treats finite averaging and rank estimates. [Diagnostics](../research/v12/records/response.txt) include padded cuts and an independent quadrature of the signed remainder. The combined audit includes 370 named results.

## Research note 13

The new fragments cover [signed cells](../formal/src/Gates.lean.inc), [endpoint comparisons](../formal/src/Corner.lean.inc) and [orthogonal exchanges](../formal/src/Relay.lean.inc). The [finite diagnostics](../research/v13/records/gates.txt) test both time directions, schedules, masks and terminal outputs. The combined audit now includes 387 named results. The large-distance limit is open.

## Research note 14

[Scale](../formal/src/Scale.lean.inc) and [Pairing](../formal/src/Pairing.lean.inc) check scalar recurrences and finite error bounds. The [numerical checks](../research/v14/records/suffix.txt) cover weighted rows, moving cuts and output identities. The combined audit lists 403 named results. The propagation estimates are analytical.

## Research note 15

[Order](../formal/src/Order.lean.inc) and [Velocity](../formal/src/Velocity.lean.inc) check order inequalities, scalar amplification, shifts and exponent calculations. The [numerical checks](../research/v15/records/velocity.txt) cover positive majorants, two block constructions, radius sums and finite projection paths. The combined audit lists 430 named results. The propagation estimates are analytical.

## Research note 16

[Entropy](../formal/src/Entropy.lean.inc), [Corridor](../formal/src/Corridor.lean.inc), [Resonance](../formal/src/Resonance.lean.inc) and [Protected](../formal/src/Protected.lean.inc) check scalar entropy budgets, cutoff conditions, resonance bounds and iteration steps. The [numerical checks](../research/v16/records/entropy.txt) include projected paths and their signed rate balance. The combined record contains 465 named results. The operator analysis remains a paper proof.

## Research note 17

[Excursion](../formal/src/Excursion.lean.inc) and [Ramp](../formal/src/Ramp.lean.inc) check scalar branch losses, finite weighted sums, the current budgets and parameter choices. The [finite diagnostics](../research/v17/records/bands.txt) include a moving log moment, a reversal and spatial checks. The combined record contains 490 named results. The operator analysis remains a paper proof.

## Research note 18

[CellMass](../formal/src/CellMass.lean.inc) and [BandWidth](../formal/src/BandWidth.lean.inc) check scalar estimates, interval joins, finite sums and site counts. The [finite checks](../research/v18/records/cells.txt) test the ordering of projections, two-point functions, reset comparison and optimization of a channel effect. The combined record contains 514 named results. The operator estimates remain analytical.

## Research note 19

[Slab](../formal/src/Slab.lean.inc) and [Reservoir](../formal/src/Reservoir.lean.inc) check scalar estimates, finite sums and error budgets. The [finite checks](../research/v19/records/slab.txt) cover spectral compression, two positive expansions, partial traces and erasure. The record now covers 542 auxiliary results. The operator estimates remain analytical.

## Research note 20

[Ordered words](../formal/src/Ordered20.lean.inc) and [parity](../formal/src/Parity20.lean.inc) add 36 auxiliary results, bringing the total to 578. The [audit](../research/v20/checks/audit.py) checks the stored spectra, currents and energy windows. The operator estimates remain analytical.

## Energy windows and directed products, 19 December 2026

[Energy estimates](../formal/src/Energy21.lean.inc) and [matrix powers](../formal/src/Ladder21.lean.inc) add 27 auxiliary results for a total of 605. The [audit](../research/v21/checks/audit.py) compares the saved time series, energy balances and directed products. The formal files do not prove the registered theorem.

## Magnetic order and energy-lowering tests, 19 December 2026

[Note 22](../research/v22/README.md) adds [19 auxiliary theorems](../formal/src/Detector22.lean.inc) on directed Gibbs weights of matrix powers, swap inequalities, the block trial estimate and a parity gap criterion. The shared Lean 4.35.0 transcript covers 624 declarations. The operator estimates and the thermodynamic limit argument are analytical. The main registered theorem remains open.

## Return probabilities and transferred energy, 19 December 2026

[Sender compression](../formal/src/Return23.lean.inc) and [transfer estimates](../formal/src/Echo23.lean.inc) add 46 auxiliary results. Windows and Linux checks of the same assembled input gave matching axiom dependencies for 670 theorems. [Scope and numerical diagnostics](../research/v23/README.md) describe the remaining analytical work. The full Lean target is open.

## Conditioned histories, 20 December 2026

The [additional source](../formal/src/History24.lean.inc) adds 30 auxiliary results. A local Lean 4.35.0 build checked 700 names and the recorded axiom dependencies. The [scope](../research/v24/README.md) distinguishes the finite sums and scalar implications from the analytical current argument and the open registered theorem.

## Detection probabilities, 20 December 2026

[Eight new auxiliary implications](../formal/src/Detection25.lean.inc) cover the drift window, counts, likelihood mass, the measurement tail, binary rounding, two comparisons of gains and the amplitude margin. A local Lean 4.35.0 run checked all 708 declarations. The [analytical results](../research/v25/README.md) and the registered theorem are outside that audit.

## Signed work, 20 December 2026

[Fourteen auxiliary statements](../formal/src/Work26.lean.inc) cover sums, spectral thresholds, the central interference estimate under orthogonality and contraction, and linear occupation under an assumed work bound. Lean 4.35.0 checked the combined 722 statements with Mathlib. The [paper](../research/v26/README.md) contains the analytical arguments. The registered theorem remains open.

## Fixed perturbations, 20 December 2026

[Twenty-four auxiliary statements](../formal/src/Shell27.lean.inc) address compression, rounding, the high power, scalar entropy bounds, the distance series and summation under given charge bounds. Lean 4.35.0 checked all 746 statements with Mathlib. The interval selection and the analytical operator arguments in the [paper](../research/v27/README.md) still require mathematical review. The registered theorem remains open.

## Entropy currents, 20 December 2026

[Twenty auxiliary statements](../formal/src/Flow28.lean.inc) address modular phases, a truncated block moment, the scalar current identity, drift, the threshold integral, the spectral cost and power balance. Lean 4.35.0 with Mathlib checked all 766 named statements. The operator arguments and the application of the physical induction in [note 28](../research/v28/README.md) require independent mathematical review. The registered theorem remains open.

## Filtered entropy gains, 20 December 2026

[Thirty auxiliary statements](../formal/src/Filter29.lean.inc) include window budgets, recovery from a signed combination, both transport contractions, a two-time identity, power margins and the physical exponents. Lean 4.35.0 with Mathlib checked all 796 named statements. The mixed-state, spatial-average and operator-growth arguments of [note 29](../research/v29/README.md) need independent review. The registered theorem remains open.

## Magnetic localization, 20 December 2026

[Twenty-four auxiliary statements](../formal/src/Clip30.lean.inc) include the noncommutative reordering, scalar spectral clipping, a summed outer-window estimate, the new contraction and the physical example. Lean 4.35.0 with Mathlib checked 820 named statements. The restricted-vector localization, entropy differential and operator induction in [note 30](../research/v30/README.md) still require independent review. The registered theorem remains open.

## Delayed transport, 20 December 2026

[Twenty-four auxiliary statements](../formal/src/Delay31.lean.inc) include a variance absorption inequality, telescoping of a common budget, and the strict power comparisons for the transport step. The Lean 4.35.0 audit with Mathlib covers 844 named auxiliary results. The analytic arguments of [note 31](../research/v31/README.md) and the physical induction are outside this audit. The registered theorem remains open.

## Midpoint tests, 20 December 2026

[Twenty-seven auxiliary statements](../formal/src/Sender32.lean.inc) check parts of the orthogonal branch algebra, interference bounds, the relative sizes of the two sender terms and the new transfer exponent. The combined audit in Lean 4.35.0 with Mathlib includes 871 named statements. The physical induction in [note 32](../research/v32/README.md) is analytic. The registered theorem remains open.

## Conditional windows, 20 December 2026

[Twenty-nine auxiliary statements](../formal/src/Windows33.lean.inc) verify finite sums, signed selection algebra and power estimates. The combined Lean 4.35.0 audit with Mathlib includes 900 named statements. The entropy transport proof in [note 33](../research/v33/README.md) is analytic. The registered theorem remains open.

## Local gains and exchange, 21 December 2026

[Twenty-eight auxiliary statements](../formal/src/Swap34.lean.inc) verify finite averaging, the transport fixed point, independent centered exchange and scalar estimates. The combined Lean 4.35.0 audit with Mathlib includes 928 named statements. The main analytical arguments in [note 34](../research/v34/README.md) need independent review. The registered theorem remains open.

## Thermal propagation and conjugated tests, 21 December 2026

[Thirty-six auxiliary statements](../formal/src/Buffer35.lean.inc) cover cancellation at conjugated tests, the difference between two continuations, scalar estimates and the transport fixed point. The combined Lean 4.35.0 audit with Mathlib includes 964 named statements. The analytical arguments in [note 35](../research/v35/README.md) need independent review. The registered theorem remains open.

## A finite sequence of delays, 21 December 2026

[Thirty-six auxiliary statements](../formal/src/Cascade36.lean.inc) cover scalar estimates for composition and absorption, delay widths, the spatial inequalities and selection of a finite index at every positive target. The combined Lean 4.35.0 audit with Mathlib covers 1000 named statements. The operator estimates and the backward-witness construction in [note 36](../research/v36/README.md) require mathematical review. The registered theorem remains open.

## Selected thermal histories, 21 December 2026

[Twenty-nine auxiliary statements](../formal/src/Selection37.lean.inc) cover scalar estimates on mass, mismatch, projection error and the depth required for detection. The combined Lean 4.35.0 audit with Mathlib covers 1029 named statements. The operator bounds including the coherent sums in [note 37](../research/v37/README.md) require mathematical review. The registered theorem remains open.

## Two projection trees, 21 December 2026

[Twenty-seven auxiliary statements](../formal/src/Current38.lean.inc) cover odd piecewise linear weights, the doubling rule, finite transport and scalar estimates for matching and deletion. The combined Lean 4.35.0 audit with Mathlib covers 1056 named statements. The operator estimates and spectral reductions in [note 38](../research/v38/README.md) require mathematical review. The registered theorem remains open.

## Opposite resolvents and common cut currents, 21 December 2026

[Twenty-seven auxiliary statements](../formal/src/Packet39.lean.inc) include the resolvent pairing and its filtered version in a noncommutative ring, cancellation within a degenerate block, and scalar inequalities for normalization and selection. Lean 4.35.0 and Mathlib checked 1083 named statements in the shared supplement. The spectral estimates and simultaneous choice of a packet in [note 39](../research/v39/README.md) require mathematical review. The registered theorem remains open.

## Cut motion and variational selection, 21 December 2026

[Twenty-eight auxiliary statements](../formal/src/Drift40.lean.inc) cover noncommutative projection identities, a variational gain inequality, estimates on a selected interval and scalar bounds for localization and transfer. Lean 4.35.0 and Mathlib checked 1111 named statements in the shared supplement. The asymptotic profile and current form in [note 40](../research/v40/README.md) require independent analysis. The registered theorem remains open.

## Thermal cut currents and a common tree, 21 December 2026

[Twenty-one auxiliary statements](../formal/src/Receiver41.lean.inc) cover algebraic identities for the projection errors, scalar square-sum estimates, averaging and the numerical margin in the separated-band test. Lean 4.35.0 and Mathlib checked 1132 named statements in the shared supplement. The analytical estimates for the receiver and the common measurement in [note 41](../research/v41/README.md) require independent review. The registered theorem remains open.

## Signed frequency estimates, 21 December 2026

[Eighteen auxiliary statements](../formal/src/Resonance42.lean.inc) cover boundary differences, algebraic cancellations, signed squares, counting of frequency intervals and commutator identities. The shared supplement now has 1150 named statements checked with Lean 4.35.0 and Mathlib. The infinite-volume argument, the signed estimate and the conditional propagation criteria in [note 42](../research/v42/README.md) require independent review. The registered theorem remains open.

## Magnetic spectral overlap, 21 December 2026

[Fifteen auxiliary statements](../formal/src/Overlap43.lean.inc) address the two orientations of a magnetic response, variance inequalities, the duplicate-spin algebra and the transfer of a first energy moment. Lean 4.35.0 and Mathlib checked 1165 named auxiliary theorems. The joint measurement, the converse and the extremal-state argument in [note 43](../research/v43/README.md) require analytical review. The registered claim remains unproved.

## Ordered magnetic returns, 21 December 2026

[Seventeen auxiliary statements](../formal/src/Return44.lean.inc) cover truncation, prefix and adjoint algebra, two-time returns, rare events and counting. Lean 4.35.0 and Mathlib checked 1182 named auxiliary theorems. The spatial transfer estimate, high-order returns and chain decomposition in [note 44](../research/v44/README.md) remain analytical arguments for independent review. The registered claim remains unproved.

## Signed displacement, 21 December 2026

[Note 45](../research/v45/README.md) includes a [standalone supplement](../research/v45/formal/Outgoing45.lean) and a [Lean 4.35.0 compilation record](../research/v45/formal/Outgoing45.lean.log). Its 18 auxiliary statements include the phase alignment of finite complex sums and a scalar projection inequality. The shared 1182-theorem module is unchanged. The thermal, operator and asymptotic arguments still require mathematical review. There is no complete formal proof of the registered statement.

## Joint endpoint observations, 22 December 2026

[Note 46](../research/v46/README.md) includes a [standalone file](../research/v46/formal/Pair46.lean) with 18 auxiliary statements and its [Lean 4.35.0 compilation record](../research/v46/formal/Pair46.lean.log). These cover elementary window, Gram, projection and reconstruction identities. The norm estimates, thermal arguments and registered theorem have no complete formal proof here.

## Propagation and ordered products, 22 December 2026

[Note 47](../research/v47/README.md) includes a [standalone file](../research/v47/formal/Pair47.lean) with 34 auxiliary statements and its [Lean 4.35.0 compilation record](../research/v47/formal/Pair47.lean.log). They include finite corridor, ordered-product, power and reconstruction identities. The propagation recursion, spectral estimates, thermal arguments and registered theorem have no complete formal proof here.

## Corrected currents, ordered columns and reversal, 22 December 2026

[Note 48](../research/v48/README.md) includes a [standalone file](../research/v48/formal/Pair48.lean) with 32 auxiliary statements and its [Lean 4.35.0 compilation record](../research/v48/formal/Pair48.lean.log). It treats finite algebra, shared boundary terms, support identities, threshold estimates and time reversal. The analytical extension, the magnetic and frequency estimates and the registered theorem have no complete formal proof here.

## Nested cuts, disjoint windows and time intervals, 22 December 2026

[Note 49](../research/v49/README.md) includes a [standalone file](../research/v49/formal/Pair49.lean) with 36 auxiliary statements and its [Lean 4.35.0 compilation record](../research/v49/formal/Pair49.lean.log). The statements cover product expansions, signs, scale conversion, variance, time boundaries, and a stationary row. The analytical estimates and the registered theorem have no complete formal proof here.

## Velocity selection and repeated observations, 22 December 2026

[Note 50](../research/v50/README.md) includes a [standalone file](../research/v50/formal/Pair50.lean) with 40 auxiliary statements and its [Lean 4.35.0 compilation record](../research/v50/formal/Pair50.lean.log). The statements include forward and backward accumulation of metric errors for finite sequences of contractions. The thermal estimates, construction of the trajectory and registered theorem have no complete formal proof here.

## Moving Gibbs cuts and entropy, 22 December 2026

[Note 51](../research/v51/README.md) includes [44 auxiliary statements](../research/v51/formal/Pair51.lean) and a [Lean 4.35.0 compilation record](../research/v51/formal/Pair51.lean.log). Topics include threshold counting, entropy changes, the expansion of the commutator of a square and the order of inserted projections. The analytical estimates and the registered theorem have no complete formal proof here.

## Successive jumps and finite sums, 22 December 2026

[Note 52](../research/v52/README.md) includes [34 auxiliary results](../research/v52/formal/Pair52.lean) and the [Lean 4.35.0 compilation record](../research/v52/formal/Pair52.lean.log). They include a weighted Schur bound, a finite time sum, the noncommutative inverse identity and a scalar bound for the matched current. The analytical results and the registered theorem lack a complete formal proof here.

## Four-width differences and the frequency windows, 22 December 2026

[Note 53](../research/v53/README.md) includes [24 auxiliary results](../research/v53/formal/Pair53.lean) and a [Lean 4.35.0 compilation record](../research/v53/formal/Pair53.lean.log). Topics include noncommutative inverse identities, telescoping sums for the four residue classes, the scalar band budget, the exterior commutator and the minimum of two estimates. The analytic spin-chain arguments and the full registered theorem lack complete formal proofs here.

## Frequency differences and time order, 22 December 2026

[Note 54](../research/v54/README.md) includes [27 auxiliary results](../research/v54/formal/Pair54.lean) and the [Lean 4.35.0 compilation record](../research/v54/formal/Pair54.lean.log). They cover the real finite signed kernel identity, orthogonal projection algebra, summation by parts, recurrence comparison and signed deletion. The analytic propagation and frequency estimates are outside this formal supplement. The full registered theorem remains open.

## Ordered currents and interlaced intervals, 22 December 2026

[Note 55](../research/v55/README.md) includes [37 auxiliary results](../research/v55/formal/Pair55.lean) with a [Lean 4.35.0 compilation record](../research/v55/formal/Pair55.lean.log). They verify algebraic and scalar steps for truncation, frequency identities, projections, interlacing and the rank count. The matrix and propagation theorems remain analytical. The registered theorem is open here.

## Conditional entropy and signed currents, 22 December 2026

[Note 56](../research/v56/README.md) includes [41 auxiliary results](../research/v56/formal/Pair56.lean) and the [Lean 4.35.0 record](../research/v56/formal/Pair56.lean.log). They check scalar phase and entropy calculations, left and right projection products, lag and shell decompositions, costs of minima, and counting inequalities. The interpolation, receiver estimates and the common-position theorem remain analytical. The registered theorem is still open here.

## One-sided entropy transport, 22 December 2026

[Note 57](../research/v57/README.md) includes [37 scalar lemmas](../research/v57/formal/Pair57.lean) and the [Lean 4.35.0 record](../research/v57/formal/Pair57.lean.log). These cover exponent comparisons, strip estimates at the scalar level, delay margins, localization powers and sample exponents. The operator estimates and the registered theorem are outside this supplement.

## Single-site reachability, 23 December 2026

[Note 58](../research/v58/README.md) includes [47 auxiliary lemmas](../research/v58/formal/Pair58.lean) and the [Lean 4.35.0 compilation record](../research/v58/formal/Pair58.lean.log). These cover parameter margins, finite scalar inequalities, distance minimization, a swap comparison, the exponent in a Gaussian shift and a convex minimization step. The quantum estimates and registered theorem are outside their scope.

## Thermal response to rare magnetization, 23 December 2026

[Note 59](../research/v59/README.md) includes [40 auxiliary lemmas](../research/v59/formal/Pair59.lean) and the [Lean 4.35.0 compilation record](../research/v59/formal/Pair59.lean.log). They check identities and scalar inequalities in the two-copy expansion, normalization, variance estimates, count truncation, two Gaussian shifts and time-frequency bounds. The many-body results and registered theorem are outside their scope.

## Forward delays and signed minima, 23 December 2026

[Note 60](../research/v60/README.md) includes [41 auxiliary statements](../research/v60/formal/Pair60.lean) and a [Lean 4.35.0 compilation record](../research/v60/formal/Pair60.lean.log). They cover algebra for the choice of scale, positive coefficients, signed variation, discarded directions, lattice balance and the count of products. The full spectral argument, the spin construction and the registered theorem are outside their scope.

## Grouped overlap and interval weights, 23 December 2026

[Note 61](../research/v61/README.md) includes [46 auxiliary results](../research/v61/formal/Pair61.lean) and a [Lean 4.35.0 compilation record](../research/v61/formal/Pair61.lean.log). The interval_measure theorem constructs a dominating discrete measure from a bound on every disjoint collection. Further checks cover signed selection, allocation, receiver geometry, grouping and time margins. The analytical Gram bound, the spectral comparison, the dynamical obstruction and the registered theorem remain outside the formal proof.

## Persistent sending intervals and weighted outcomes, 23 December 2026

[Note 62](../research/v62/README.md) includes [29 auxiliary statements](../research/v62/formal/Pair62.lean) and a [Lean 4.35.0 compilation record](../research/v62/formal/Pair62.lean.log). These check algebraic identities for complementary projections and thermal commutators, removal of large ratios, finite probability allocation, a quadratic count, a shell sum and the restricted mean. The many-body estimates, proof of the signed filter comparison and the registered theorem are outside the formal supplement.

## Time variation of a cut record, 23 December 2026

[Note 63](../research/v63/README.md) includes [32 auxiliary statements](../research/v63/formal/Pair63.lean) and a [Lean 4.35.0 compilation record](../research/v63/formal/Pair63.lean.log). These cover a noncommuting decomposition, cancellation in two pairings, signed differences, finite counting, scalar frequency factors and margins in the three-site test. They do not formalize the many-body estimates, analytic interpolation or registered theorem.

## Consolidated thermal propagation argument, 23 December 2026

[Paper 64](../research/v64/README.md) includes [33 auxiliary statements](../research/v64/formal/Pair64.lean) and a [Lean 4.35.0 log](../research/v64/formal/Pair64.lean.log). These cover noncommuting projection identities, composition, delay margins, the one-sided spatial induction and scalar steps in the record bounds. The analytical proofs and the registered theorem remain outside this compilation.

## Thermal cut predictions, 23 December 2026

[Note 65](../research/v65/README.md) contains [33 auxiliary Lean statements](../research/v65/formal/Pair65.lean) and the [Lean 4.35.0 axiom report](../research/v65/formal/Pair65.lean.log). These check the noncommuting triangular identity, derivative and shell algebra, probability allocation and scalar inequalities under response weighting. The thermal estimates and the registered goal remain outside the formal supplement.

## Signed thermal currents, 23 December 2026

[Note 66](../research/v66/README.md) includes [40 auxiliary Lean statements](../research/v66/formal/Pair66.lean) and their [Lean 4.35.0 axiom report](../research/v66/formal/Pair66.lean.log). The supplement checks selected spin and scalar identities, opposite-sign matching and clipping, support separation and the imaginary-part convention. The thermal estimates, the continuum argument and the registered goal remain outside this formalization.

## Frequency shifts, 23 December 2026

[Note 67](../research/v67/README.md) includes [29 auxiliary statements](../research/v67/formal/Pair67.lean) and their [Lean 4.35.0 axiom reports](../research/v67/formal/Pair67.lean.log). They cover scalar and complex identities for the sweep, sign weights, compensator and example. The analytic approximation and the registered theorem remain outside the formal supplement.

## Magnetization loss, 23 December 2026

[Note 68](../research/v68/README.md) includes [33 auxiliary statements](../research/v68/formal/Pair68.lean) and [axiom reports from Lean 4.35.0](../research/v68/formal/Pair68.lean.log). They cover scalar and algebraic steps in the comparison, one-sided bound, example and recovery test. The analytic estimates and registered theorem remain outside the formal supplement.

## Conditional derivative tests, 24 December 2026

[Note 69](../research/v69/README.md) contains [38 auxiliary statements](../research/v69/formal/Pair69.lean) and [compiler results from Lean 4.35.0](../research/v69/formal/Pair69.lean.log). They check algebraic steps in the receiving test, ordered products, spectral truncation and conditional derivative argument. The analytical results including moment matching and the registered theorem remain outside this supplement.

## Projected thermal correlations, 24 December 2026

[Note 70](../research/v70/README.md) includes [42 auxiliary statements](../research/v70/formal/Pair70.lean) and [compiler reports from Lean 4.35.0](../research/v70/formal/Pair70.lean.log). They cover scalar inequalities, the finite geometric identity, spectral factors, conditional variance and commutator algebra. The analytic estimates and the registered theorem remain outside the supplement.

## Common spectral windows, 24 December 2026

[Note 71](../research/v71/README.md) adds [38 auxiliary statements](../research/v71/formal/Pair71.lean) and [Lean 4.35.0 reports](../research/v71/formal/Pair71.lean.log). These verify algebra for the source, spectral weights, marginal identities and rank thresholds. The analysis, operator duality and the registered theorem are not formalized by this supplement.

## Simultaneous thermal currents, 25 December 2026

[Note 72](../research/v72/README.md) includes [48 auxiliary statements](../research/v72/formal/Pair72.lean) and [Lean 4.35.0 reports](../research/v72/formal/Pair72.lean.log). They cover algebraic steps including the three-atom identity, the receiver subtraction and the rank budget. The analytic estimates and the registered theorem are not formalized.

## Signed returns, 25 December 2026

[Note 73](../research/v73/README.md) includes [36 auxiliary statements](../research/v73/formal/Pair73.lean) and [Lean 4.35.0 reports](../research/v73/formal/Pair73.lean.log). They cover individual algebraic steps. The analytic estimates and the registered theorem remain outside this formalization.

## Delayed subspaces, 25 December 2026

[Note 74](../research/v74/README.md) includes [46 auxiliary statements](../research/v74/formal/Pair74.lean) and [Lean 4.35.0 reports](../research/v74/formal/Pair74.lean.log). They include the asymmetric pullback and a check of the additional factor in a symmetric inverse substitution. The operator estimates and the registered endpoint remain outside this formalization.

## Thermal records and earlier cut positions, 25 December 2026

[Note 75](../research/v75/README.md) includes [70 auxiliary statements](../research/v75/formal/Pair75.lean) and the [Lean 4.35.0 transcript](../research/v75/formal/Pair75.lean.log). These check algebra for projected histories, spatial localization and sign averages. The analytic estimates and the registered theorem are outside this formalization.

## Ordered currents in thermal spin chains, 25 December 2026

[Note 76](../research/v76/README.md) contains [41 auxiliary statements](../research/v76/formal/Pair76.lean) with the [Lean 4.35.0 transcript](../research/v76/formal/Pair76.lean.log). These cover algebra used in the pulse, thermal and string arguments. The operator estimates and registered problem remain outside the formalization.

## Thermal spin currents and local operator growth, 25 December 2026

[Note 77](../research/v77/README.md) includes [44 auxiliary statements](../research/v77/formal/Pair77.lean) and a [Lean 4.35.0 transcript](../research/v77/formal/Pair77.lean.log). They cover the algebra of windows, controlled involutions and signed sums. The analytical bounds and registered theorem remain outside this formalization.

## Local detectors for signed thermal currents, 26 December 2026

[Note 78](../research/v78/README.md) includes [23 auxiliary statements](../research/v78/formal/Pair78.lean) and a [Lean 4.35.0 transcript](../research/v78/formal/Pair78.lean.log). The auxiliary algebra concerns signed differences, norm budgets and coherent samples. The analytic results and registered theorem have not been formalized here.

## Energy differences on Gibbs cuts, 26 December 2026

[Note 79](../research/v79/README.md) includes [22 auxiliary statements](../research/v79/formal/Pair79.lean) and a [Lean 4.35.0 transcript](../research/v79/formal/Pair79.lean.log). These verify algebraic steps in the energy and square sum estimates. The main analytic results and registered theorem have not been formalized here.

## Positive interference on resolved spin packets, 26 December 2026

[Note 80](../research/v80/README.md) includes [22 auxiliary statements](../research/v80/formal/Pair80.lean) and a [Lean 4.35.0 transcript](../research/v80/formal/Pair80.lean.log). These cover finite sums, polynomial identities and scalar comparisons. The main estimates and the registered theorem remain outside this supplement.

## Signed currents from a single spin, 26 December 2026

[Note 81](../research/v81/README.md) includes [23 auxiliary statements](../research/v81/formal/Pair81.lean) and a [Lean 4.35.0 transcript](../research/v81/formal/Pair81.lean.log). The main analytic estimates and registered theorem remain outside the supplement.

## Coherence across magnetic scales, 26 December 2026

[Note 82](../research/v82/README.md) includes [23 auxiliary statements](../research/v82/formal/Pair82.lean) and a [Lean 4.35.0 transcript](../research/v82/formal/Pair82.lean.log). The main analytic estimates and registered theorem remain outside the supplement.

## Delayed magnetic response, 26 December 2026

[Note 83](../research/v83/README.md) includes [18 auxiliary statements](../research/v83/formal/Pair83.lean) and a [Lean 4.35.0 transcript](../research/v83/formal/Pair83.lean.log). The main analytic estimates and registered theorem remain outside the supplement.

## A time interval test for thermal currents, 26 December 2026

[Note 84](../research/v84/README.md) includes [19 auxiliary statements](../research/v84/formal/Pair84.lean) and a [Lean 4.35.0 transcript](../research/v84/formal/Pair84.lean.log). The main analytic estimates and registered theorem remain outside the supplement.

## Thermal increments and energy transfer, 26 December 2026

[Note 85](../research/v85/README.md) includes [20 auxiliary statements](../research/v85/formal/Pair85.lean) and a [Lean 4.35.0 transcript](../research/v85/formal/Pair85.lean.log). The pressure bounds, the multiscale example and the registered theorem are not certified by these statements.

## Signed thermal currents, 27 December 2026

[Note 86](../research/v86/README.md) has [17 auxiliary statements](../research/v86/formal/Pair86.lean) and a [Lean 4.35.0 transcript](../research/v86/formal/Pair86.lean.log). These include the source-support and late-interval identities. The analytic estimates and the registered theorem remain outside this compilation.
