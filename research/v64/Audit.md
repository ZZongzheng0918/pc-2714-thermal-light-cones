# Audit of the propagation argument

This is an internal reconstruction from the mathematical claims. It was performed by the same assistant that prepared the new text. It has no independent human referee or proof-assistant certificate for the analytical steps. The audit covers the core claims in [v4](../v4/src/main.tex), [v36](../v36/src/main.tex) and [v57](../v57/src/main.tex) that enter the [consolidated manuscript](output/pdf/velocity-v64.pdf). Earlier snapshots are unchanged. Their auxiliary examples, model-specific extensions and current reductions are outside this scope except where explicitly indicated.

## Result of the reconstruction

| Claim under review | Current proof | Assessment |
| --- | --- | --- |
| Linear window for arbitrary couplings above 5/2, v4 | §§2–5 | Recovered. The fluctuation estimate and both boundary maps have explicit proofs. |
| Critical window with every fixed positive double-log power, v36 | §§9–13, 14–15 | Recovered by a modified route. The starting step and short-duration derivatives no longer invoke the instantaneous filter. |
| Logarithmic exponent below 5/2, v57 Theorem 1 | §§6–8, 14–15 | Recovered with the strict inequalities in (1). No assertion at equality. |
| Bounded additive entropy cost at superlinear distance, v57 Theorem 2 | §13A, Theorem 22 | Recovered separately. The initial induction exponent is 9/8. Its additive constant is independent of time, and the coefficient on input divergence is slightly larger than one. |
| Positive net production in the middle, v63 (18) | Supplement, pp. 43–46 | New upper estimates and a conditional necessary dispersion result. The general uniform upper bound remains open. |

No counterexample to the three stated time windows was found in this review. The revisions below replace compressed or externally deferred arguments. Removing a dependency does not imply the old assertion was false.

## Static estimates and projection transport

1. A bound on the partition function with a field does not on its own control the measured moment generating function. In §2 the preparation channel and the isospectral pair of tilted states give the comparison in the needed direction. Both odd-order cancellation and the sum over incident bonds occur before the variance bootstrap. The clustering input is [Kimura and Kuwahara, Theorem 1, equation (19)](https://arxiv.org/pdf/2403.11431). The proof needs separated intervals of arbitrary length and no cardinality factor. Scalar shifts of the local interactions preserve the Gibbs density.
2. The preliminary variance split must count occupied sites for a sparse linear combination. The final weighted split instead removes a strip of small squared coefficient mass. The rank decomposition alone loses a logarithm. We retained both stages.
3. A Gibbs transport is invertible, with a bounded inverse, but need not be unitary. The projection in §3 uses the inverse compressed Gram operator. The interpolation for its geometric series is done separately in both row orientations. At time zero the ordered nesting error is still present.
4. The full direct interaction can leave effective fields on both sides. §4 subtracts only centered products. It factors the retained transport along each path and compares the right Gibbs lines. The exponents in the two column estimates differ by one half. For the very small moving powers, using the deterministic column norm on the exceptional set avoids a divergent inverse power of the weight. The constants multiplying the sum of mark errors are independent of the depth.
5. The physical input and exit need distinct arguments. The last filter transfers a single-site observable through the Gibbs square root with exponential frequency-cutoff cost. The cutoff is chosen only after propagation. The commuting example on p. 42 attains the unrestricted one-step exponent. Its two marginal divergences are each linear in the sender size. Using it to refute a statement for a single-site contraction would change the admissible initial data.

## Critical endpoint

1. A bounded estimate on the exact weighted norm of all evolved inputs is unnecessary. Theorem 14 constructs an approximate vector with a Hilbert error proportional to the incoming weighted norm. For a clipped rotation, the Duhamel expression places the exact propagator next to the reference power. The difference of the two conjugations is expanded in the order that needs no weighted estimate for a clipped propagator. §8 supplies the finite-range lemma including its polynomial losses across a sublogarithmic number of layers.
2. The local induction starts with the true vector, radius of order $s^2$ and truncation length of order $s^{9/5}$. It uses the differentiated gain test of Lemma 12. Thus the base no longer needs the separate bootstrap through the earlier research notes. The value error and the derivative error play different roles under spatial averaging.
3. For a delay, only the insertion time changes the filter. The derivative at fixed insertion time is the actual Hamiltonian derivative. The upper and lower limits of the time average contribute a difference quotient, including a point mass at the beginning. The complement on a left extension of the insertion box has a **plus** conditional entropy by purity. Binary extraction bounds it on low-mass remainders.
4. The two-vector comparison must retain interference. Lemma 21 equates the paired outer products in two ensembles, estimates the error of replacing their reduced logarithms by common ones and only then uses polarization. The contraction estimate of [Petz](https://doi.org/10.1016/0034-4877(86)90067-4) is given with its compression argument. The use of normalized windows is restricted to lengths at least $s^{-30}$.
5. For the generator insertion, choose the exterior references at the time of evaluation. In §13 a unit spectral-bin decomposition controls the large label shifts of the omitted operator. This permits use of a single enlarged window in (61). The derivative pairing uses the exact vector. The approximate vector is used solely for Hilbert action and end localization. The raw shortest duration has exponent $(1+v)/2$. The end-localization margin is $v/8$ and the inner perturbation margin is $3v/8$. The first induction step allows equality in one non-strict comparison, $h+m/2\le(1+v)/2$. The strict perturbation margin survives.
6. Summing currents with a fixed right endpoint already gives a factor $l^{-1}$ at the critical decay when both sides of the input cost are controlled. The one-sided refinement in §13A instead fixes the left endpoint. Its right energy commutator incurs a logarithm handled by the strict spatial margin. The spatial average in §13A must retain a constant coefficient in front of the local value error. Multiplying this term by an unrestricted logarithm could spoil the bounded additive conclusion.
7. The second theorem on the critical suffix uses (40) only through the already established local induction for gain averages. It starts at $a=9/8$, uses $v=4a/5$, and makes the single advance at each delay permitted by (66). This argument avoids the two special starting exponents of v57. The endpoint propagation proof itself does not require this refinement.

## Below the critical exponent and final composition

1. The total norm of deleted interactions in a box may grow. Lemma 11 uses a matching at a time, matching independence only in the product reference and a projection comparison when returning to the true reference. The variational argument before (30) controls the partition ratio. Treating all matchings as jointly measurable would be invalid.
2. The absolute current bound and the strip gradient test are separate. The latter clips only on the imaginary axis. The analytic test uses the original operator elsewhere. Boxes can be based at each integer center separately, including near chain ends.
3. The disk estimate must be tested against an arbitrary output witness. Its non-diagonal error is absorbed by the quadratic witness deficit. In the power cascade one must prove a bound with outside factor exactly one on long enough pieces. Repeating a fixed prefactor over arbitrarily many pieces would invalidate the rate.
4. In Proposition 25 the time-zero fourth term costs a portion of the step budget. The second application at the same level uses only the already proved small-error case. Each mark keeps its own power and its own rate. The cap and the global mark have different roles.
5. At the endpoint the radius sum is $O(1+\log w+w^{-q/3}(1+\log M_0))$. Taking $q$ arbitrarily large means first fixing $q$ and then choosing the constants. No uniform-in-$q$ conclusion has been used.

## The additional record result

Lemma 26 uses a dyadic ordering of cuts. It does not imply uniformity for arbitrary products in arbitrary order. The decomposition is applied before summing weighted errors, with formal endpoints at the root of each subtree. Theorem 27 uses the exact sum of squared leaf masses, never pairwise orthogonality of the physical leaf vectors. The information-label projections in (80) are fixed by the exact outputs while the tested input is truncated. This distinction permits postselection after the estimate.

The time comparison and current lower bounds cited from [v63](../v63/output/pdf/velocity-v63.pdf) are explicit external assumptions of the application. In particular the bound on the information of selected leaves does not force their conditional position entropy to be small. The possibility of a spatially broad set of high-current outputs is the remaining difficulty for this test.

## Verification boundary

The [reproduction guide](README.md) lists 623 regression rows and 33 Lean statements. All assertions about unbounded volumes, complex interpolation, conditional entropy and propagation require analytical review. The highest-value external checks are the weighted approximation on long intervals in §9, the replacement of logarithms in §12, and the use of the omitted Hamiltonian on the enlarged windows in §13. No claim is made about the correctness of every historical proof or about publication acceptance.
