# Verification record for research note 83

## Analytical scope

All asymptotic lower bounds use the assumed fast sequence, with the selected parameters and earlier spatial comparison inputs in Sections 1–3. The new chain argument has received internal mathematical checks. It requires independent external scrutiny. In particular, the earlier marked transfer, Gaussian time averaging, localization and ramp approximation are invoked as inputs.

* **Lemma 1.** The commutator order is BP − PB. The operator norm of a short translation of the spectral staircase only controls the displacement. Averaging its actual-cut surrogate over one unit supplies the derivative bound used in the phase test. The all-carrier tail is treated before normalization.
* **Theorems 2–6.** Translating the packet parameter shifts the weight inside the test. The left argument is a difference of two translates. Its displacement norm appears on the right side of the quadratic inequality. A negative delay reverses the endpoint sign. The final signed lower bound uses the full frequency axis. The output transfer can be exactly resonant.
* **Lemmas 7 and 9.** For the maximum inside the coordinate norm, sums of squared increments are estimated before maximizing. Independent cell signs are averaged at each fixed increment. In the fine estimate the additional error for Gaussian averaging is bounded by a constant times N times the sum of Λ raised to 1+2C′ divided by M and Λ raised to −2. See note 75, Sections 11.5–11.6, and note 76, Sections 6–7. Integer endpoint sums avoid the coarse boundary term in the continuous telescope.
* **Theorems 8 and 10.** Adaptive delays are selected at the emission time after rewriting the integral for fixed delays. A measurable time-dependent change of variables would require additional justification and is not used. In Theorem 10 the three-cell observation before mollification equals one on the cell being paired. Signs on the neighboring differences cost a factor at most two.
* **Theorem 11, Corollary 12 and (41).** The complementary pair sum is signed. The temporal deletion uses absolute products of child means. The spatial exclusion at the next step uses absolute products of individual amplitudes. The local version has one direct summand per cell. The bound concerns their total, without requiring any individual cell to saturate it.
* **Section 10.** The signed objective is affine in each delay distribution separately. The deterministic minimum equals the minimum over independent distributions because the diagonal is absent. The convex objective includes the diagonal, and the difference is estimated by the deleted-pair charge. This is an absolute error, not a relative approximation.
* **Supplements.** The conditional pressure drop upper bounds a particular part of a marginal entropy derivative. Taking the cutoff to infinity without controlling the rest is unjustified. The two-dimensional phase example tests a spectral relaxation. The two-spin entropy example changes the reference. Neither counterexample satisfies all the fast-sequence requirements.

## Experiments

There are 100 case indices from 0 through 99 in each study and 100 successive steps per case. A step may leave an optimizer unchanged. The experiments are finite tests of algebra, candidate obstructions and bounds, not independent proofs.

| Stored data | Procedure | Diagnostic |
|---|---|---|
| [Chain](records/chain.csv) | Three spins, two dressed cuts, 1 to 100 unit steps | Four identities on the physical matrices, with their signs |
| [Search](records/search.csv) | Shifted power iteration on a signed Gram matrix | Largest eigenvalue, deficit and residual |
| [Slabs](records/slabs.csv) | Increase the neighboring child terms at fixed mean and variance | Absolute deletion charge |
| [Reference](records/entropy.csv) | Shrink the smallest reference eigenvalue by ten decades | Derivative growth in the moving-reference counterexample |
| [Delays](records/delays.csv) | Two cells, 17 times, 18 to 28 widths, separate simplex per cell and width | Decrease signed cost and independently minimize full squared norm |

The final columns of the delay data track the upper value, best lower certificate and gap for the convex problem. The certificate uses the support function in Section 10. At step 100 the mean upper value is 9.006177 and the mean lower value is 9.006116. The largest gap is below 0.001284. In 75 settings the lower certificate for the full norm square exceeds the admissible near charge, compared with 62 for the original fixed direction. The signed objective itself has no claimed global optimization certificate. Real and imaginary axes use floating-point arithmetic, and very small negative gaps of order 1e-14 are rounding. All arrays in this experiment are synthetic.

The checks compare repeated data with the stored tables at absolute tolerance 1e-7 and relative tolerance 1e-6, with more stringent assertions in each study. Different numerical libraries can vary near ties. [The aggregate table](iteration-summary.csv) is recomputed from the stored columns. The code verifies the complete set of step and case indices. The archive has a SHA-256 manifest and is tested in a separate extraction.

## Lean

The file [Pair83.lean](formal/Pair83.lean) includes 18 algebraic lemmas. The finite weighted relation inequality is carried over from note 82. New lemmas include the accumulated square identity, the idempotent projection identity in a ring, and a quadratic closure. No placeholders or custom axioms are allowed by the reproduction driver. It checks the source digest and recorded axiom reports. A fresh compilation is available via the option in [the reproduction guide](README.md). No conclusion is drawn about the official checker from this supplement.
