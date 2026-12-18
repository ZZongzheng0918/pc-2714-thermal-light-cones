# Proof guide for note 12

**Scope.** This is a partial result. The [paper](output/pdf/field-response-v12.pdf) uses the thermal cut construction and bounds from the companion manuscripts. The obstruction is to a vector estimate in a particular zero-field expansion. No scalar sample diverges.

## Mathematical dependencies

- Theorem 1 uses the upper bound and motion of the cut and state in [note 11](../v11/output/pdf/ising-phase-v11.pdf), Sections 14–15. The new lower bound is in Sections 3–5 of this paper. The sign of the crossing ratio and the order of the two commutator terms are tested in the finite script.
- Theorem 3 applies the one-step mixed estimate of [note 4](../../submission/thermal-cuts-v4.pdf), Section 14, and its adaptive lemma in Section 10. The active projections coincide at both ends of an empty interval on the padded subspace. This allows an integrable profile with its small prefactor preserved down to rank zero. The block lift compares the actual and conditional transported right Gibbs vectors, since conditioning alters the right on-site terms.
- The variation step uses [note 7](../v7/output/pdf/thermal-current-v7.pdf), [note 9](../v9/output/pdf/frequency-cancellation-v9.pdf) and [note 10](../v10/output/pdf/projected-variation-v10.pdf). The hypotheses needed beyond the early bound are supplied by leakage at a cut strictly before the measurement region.
- Theorem 4 averages the deterministic Theorem 3 over switch masks. The derivative estimate is divided by the falling factorial. It does not give the small unnormalized integral in (17). Equation (18) gives a separate mixed field test involving two sets of sublinear total size.

## Lean boundary

The [audit record](../../formal/records/lean.txt) begins with the SHA-256 of the locally assembled source and the Lean version. Its 370 named theorem declarations include 361 inherited results. The new files are as follows.

| Source | Count | Scope |
|---|---:|---|
| [Remainder](../../formal/src/Remainder.lean.inc) | 4 | Norm comparison, affine cancellation, mixed increment estimate and a weighted score inequality |
| [Switches](../../formal/src/Switches.lean.inc) | 5 | Expectation split, gap sum, scalar rank estimate, conditional squares and minorant inequality |

The finite lemmas do not prove the characteristic integral, uniform resonance lower bound, spin transport, asymptotic estimates or the unrestricted registered theorem. The paper supplies analytical arguments for the stated special cases.

## Finite diagnostics

[The script](checks/response.py) and [record](records/response.txt) compare direct orthogonal projections and conditional variances, physical and conditioned orbits, and padded projections. A separate quadrature differentiates four-spin matrices numerically and tests both signed Taylor integration and cancellation between the two axes. A ten-switch check enumerates masks and compares the derivative of the probability polynomial with conditional differences. It is an algebraic test on a bounded array.

Use `python -I -B reproduce.py` to verify the archive and rerun the diagnostics with NumPy and SciPy. Add `--tex` for the PDF. With an authorized local challenge and matching Lean 4.35.0 and Mathlib, `python -I -B reproduce.py --challenge PATH/Challenge.lean --lean` reconstructs and checks the combined file. The challenge is not distributed. The numerical output may vary in the last digits across linear algebra libraries.
