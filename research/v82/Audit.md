# Audit of note 82

## Mathematical scope

The conditional fast sequence and channel estimates are imported from the references in the paper. The new work concerns the specified fully saturated critical chain. A proof on this subclass would not by itself establish the general registered statement.

* **Equations (14) and (15).** The moving thermal estimate uses a different power for each annulus length. With q at least 3 the exponent 1 − (12 + 9/q)/32 is strictly greater than 1/2. Powers of the logarithm are absorbed at large L for fixed q. The distance condition grows with the history length. The estimate does not hold at arbitrary delays with a fixed short separation.
* **Equations (24) to (26).** The positive dual weights are chosen before the Fourier inversion. The receiver multiplier can be nonlocal in time. The two-component sender is evaluated at one physical time. The radial projection is onto a ball defined by that same input. The signed complement is integrated on the positive set of the entire retained sum. The graph estimate charges both ordered orientations. The equal-time corollary uses all carriers and a separate, weaker sufficient test.
* **Theorem 7.** The positive Gram comparison concerns the causal response after one common compression and a simultaneous translation average. The derivative on the real packet uses different kernels. Confusing the two would give an invalid positivity assertion.
* **Theorem 13.** The discrete shift includes the term at time −1. The signed operator is the filter followed in the product by the spatial effect, minus the reverse product. In applying it to vectors the right factor acts first. The proof of (55) needs a smooth spatial window in the marked separated-tent estimate. The time scales T and S are different.
* **Controls.** Proposition 14 lacks a local preparation. Theorem 15 uses long strings, a different level selection and radial sampling of pairs of spins. They test different potential inferences.

The analysis received separate internal reviews of the spatial argument, the trace comparison, the measurement estimates and the spin control. This does not constitute external peer review.

## Computations

The 100 rows of [iteration-summary.csv](iteration-summary.csv) summarize four studies with 100 settings and 100 successive steps per setting. There are 40,000 raw diagnostic rows. A step can repeat a converged iterate. The studies use double precision. Each is distinct from a proof in the thermodynamic limit.

| File | Study | Check |
|---|---|---|
| [physical](records/physical.csv) | Four spins, true local derivative source and Gibbs projections | Analytic gradient at initialization, dual normalization and signs of cross terms |
| [hostile](records/hostile.csv) | Accelerated projected iteration for nonnegative weights | Exact optimum and weighted graph bound |
| [rays](records/rays.csv) | Adjustable phases | Monotone ascent, diagonal charge, derivative by a centered difference |
| [order](records/order.csv) | Three spins and two actual projection splits | Order of the operators, endpoint phases, source and commutator identities |

The order study advances the averaging horizon from 1 to 100. Two power iterations at each step use the preceding vector. The reported upper bound is the Frobenius norm. No convergence to an optimal vector is assumed. The spin studies use test maps specified in Section 12 and do not realize the asymptotic magnetic masks.

Run `python -I -B reproduce.py` here. The checks verify the manifest and compare computations with the stored records. CSV tolerances are absolute 1e-7 and relative 1e-6, with stricter assertions in the generating scripts. Optimizers can follow different trajectories on other floating-point platforms. The summary is reconstructed from the stored records. It checks the complete case and step indices.

## Formal scope

[Pair82.lean](formal/Pair82.lean) proves 23 auxiliary statements. In particular, `relation_bound` is a finite weighted-degree inequality on an arbitrary finite index set with a symmetric nonnegative kernel. The transcript records the Lean version, source digest and axiom reports. The reproduction driver rejects placeholders and checks the reports against the standard axiom list. Use `python -I -B reproduce.py --skip-numeric --lean` with the stated Lean and Mathlib environment to compile again.

The Lean supplement does not formalize the operator estimates, the limiting arguments or the registered problem. This is a partial result.
