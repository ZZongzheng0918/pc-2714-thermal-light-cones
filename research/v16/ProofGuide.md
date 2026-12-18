# Proof guide for research note 16

[Paper](output/pdf/projected-entropy-v16.pdf) · [Source](src/main.tex) · [Finite checks](records/entropy.txt) · [Lean record](../../formal/records/lean.txt)

The paper contains an obstruction to two earlier sufficient conditions, a linear result for positive but spatially varying couplings and a conditional reduction for the homogeneous Ising model. The full conjecture is open in this work. The mathematical arguments and earlier dependencies require independent review.

## Which conclusion is unconditional?

| Statement | Claim | Scope |
|---|---|---|
| Lemma 1 and Theorem 3 | Imaginary-time fluctuation bound, relative entropy derivative and integrated transfer bound | Arbitrary allowed interactions at fixed temperature |
| Theorem 4 | Sharp power of the log moment for an explicitly projected polarized block, stable under Hilbert smoothing | Uniform nonzero field, couplings varying with position and volume |
| Theorem 5 | Linear physical window when the weakest row sum in every interval has exponent greater than $1-u$ | Includes strictly positive couplings with a density tending to one of saturated long bonds |
| Theorem 7 | Equation (25) would imply a linear physical window | All couplings exactly saturated, uniform fixed field. The premise has not been proved |

## Dependencies and review points

1. [Note 4](../../submission/thermal-cuts-v4.pdf) supplies the dressed projection, thermal concentration in Section 12 and entrance and exit arguments. [Note 14](../v14/output/pdf/suffix-moments-v14.pdf) supplies the isolated row representation, global dual comparison, projection bounds and product change of density. [Note 15](../v15/output/pdf/moving-cuts-v15.pdf) supplies the simultaneous induction in Proposition 6 and the two path criteria. Only the new additive estimate changes the induction.
2. **Pages 5–7.** The generator of the imaginary-time correction has a short connected expansion. Both the row and column sums of the incidence matrix must grow at most factorially. The second moment of a commutator uses the random offset of a finite-resolution measurement. The entropy cost is estimated at each offset and the energy cost after averaging. The Gibbs state is never commuted through a field.
3. **Pages 7–10.** In (10) the derivative of the Schatten exponent contributes the negative entropy and the derivative of the weight contributes the energy and normalization. In (11) retain the column state. An instantaneous projection to the left of a chosen test cut still has bounded cost by (4). The real-time derivative is linear in the Hamiltonian with the reference density fixed. The entropy term is used once in (15).
4. **Pages 10–13.** The small norm of the block interaction controls the input dressing, but a long-time comparison by its operator norm alone would fail. Centering on both sides of the time-dependent product trajectory gives the Frobenius error in (18). Equal transverse frequencies yield the positive time integral of the squared cosine. The projection onto the measured tail has high output probability and exponentially small reference probability. For positive filler bonds use multiplicative comparison of the reference densities. An additive approximation to the rare probability would not suffice.
5. **Pages 14–15.** The positions of weakened bonds are periodic at each fixed distance. Their strengths have further variation. The model has a uniform transverse field but lacks translation-invariant interactions. Its window uses Proposition 7 of note 15 only where the row bound is subcritical.
6. **Pages 15–17.** The sender bound uses the one-sided row of $EV$ and the left Gram matrix. There is no assumed commutation with the column density. Spin flip removes the isolated means. For the homogeneous kernel the Laplace integral of the product of the Euclidean norms is finite with exponent $p$. Removing the local square requires at most two rectangles per sender group.
7. **Pages 18–22.** For each continuation the grid is stationary at its final allowance. Each successive weight is lower, with the entire change at height $j$ of order $(j+1)^{-2}$. The signed bound must hold on every subinterval, since only the last excursion above the old error scale is used. One cut can be chosen per grid interval for the whole path at the prescribed slope. The last mark may be farther right than the selected test cut. Monotonicity up to a constant is used only at the end. The earlier marks remain in the budget when the input is projected again.
8. **What is missing.** A uniform one-sided time integral in (25) or a direct replacement for it is still needed. A bound on the absolute instantaneous rate, multiplied by the elapsed time, would generally cost too much. The finite integrations only check the decomposition.

## Audit

The [auxiliary Lean files](../../formal/src) add 35 results in four fragments. [Entropy](../../formal/src/Entropy.lean.inc) concerns scalar entropy and path budgets, [Corridor](../../formal/src/Corridor.lean.inc) concerns the cutoff and grid arithmetic, [Resonance](../../formal/src/Resonance.lean.inc) concerns centering, the response and the obstruction, and [Protected](../../formal/src/Protected.lean.inc) concerns the iteration for earlier marks. The record has 465 named results. It does not certify the full operator estimates or the registered theorem.

The [Python script](checks/entropy.py) separates exact small-system computations from the larger product approximation. In the five-site integral test the basis is indexed from site one in the paper and from zero in the array. The omitted middle block in the resonance check is independent and contributes only its normalized equilibrium factor. The local assembler requires a separately authorized task file. Neither the restricted task nor the assembled file is distributed.
