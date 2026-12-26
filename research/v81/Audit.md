# Scope, checks and failure modes

## Analytic review

The Section 2 selection uses the fully screened set in the proof of note 80, Theorem 9. The lower bound on carrier power, the tail comparison at every middle cut and the error estimate after smoothing at the source are all required. The short history estimate is applied to both signs of time. The spectral energy variable in Section 3 is a difference of two energy gaps.

* **Retained receivers.** The error bound uses the true denominator only where it dominates a specified multiple of the local power budget. The summation leaves the convergent series of reciprocal squared dyadic indices. The proof sums over the finite potentially active levels.
* **Weak receivers.** The signed bound does not imply a bound for their original normalized square. The all-row estimate (19) widens the remaining frequency band on weak directions. The width need not be uniform.
* **Fixed cutoffs.** In Section 4, move the derivative onto the smooth kernel before using the spatial error estimate. Differentiating the unfiltered odd component first would introduce the bare source with the wrong normalization. Low differences use the all-time growth estimate for the projected even part. High differences use variation of constants, then integration by parts against the linear kernel with zero initial value and derivative. The estimate takes absolute values after the signed sum over levels.
* **Window exclusion.** The coefficients in Section 5 can be large. A small discarded norm before their application need not be a small error after amplification. Section 6 uses a modified compactly supported spectral multiplier, with separate selection and constants.
* **Saturated-chain control.** The order of limits, stationarity of the maximizing finite marginals, the square-root commutator on singular marginals and the forward and reverse signs were checked separately. The source is a derivative of a nonlocal prepared spin. There is no early distant-vacuum condition for this source, and the pulse duration stays fixed.

The revised arguments were checked in separate readings against the hypotheses in the cited notes. This exercise did not reprove the whole series or formally certify the analytic statements.

## Finite verification

The tables contain 40,000 rows. Each uses settings 0–99 and steps 1–100. Two tests are adaptive optimizations. Two scan a changing variable. The 100 steps are computational iterations, not 100 independent mathematical proofs.

| Data | Test | Observed result |
| --- | --- | --- |
| [scan](records/scan.csv) | 3–4 spins with all positive ZZ bonds and a physical Gibbs cut contrast, scanned over frequency | Maximum splitting error below 2e−17. The signs of the central part and the whole response differed with product below −1e−14 in 583 cases. |
| [directions](records/directions.csv) | Accelerated diagonal receiver optimization with a quadratic dual gap | Maximum gap from 0.84343 to below 1.45e−5. A scalar receiver rescaling leaves the unregularized quotient invariant. |
| [pool](records/pool.csv) | Accelerated minimization of overlapping dyadic window costs on a simplex | Maximum final optimality gap below 8.54e−6 for the discretized objective. |
| [sidebands](records/sidebands.csv) | Two-center diagonal model with hidden Fourier lines | At the last step the outside norm is below 0.000707 and every pairing exceeds 0.0159. |

The contrast in the first two tests is a finite static observation. The two-line example is not a spin Hamiltonian. The log quadrature grid and the time sampling are finite. No observed numerical ratio is used as a uniform estimate. The analytic arguments do not depend on these calculations.

## Replay

Tested with Python 3.12.14 and NumPy 2.3.5. Run `python -I -B reproduce.py` from the archive. The replay checks its manifest and compares all rows with absolute tolerance 1e−7 and relative tolerance 1e−6. Run `python -I -B reproduce.py --skip-numeric --lean` to check the Lean file with the matching environment. The compiler transcript contains a digest of the input and individual axiom reports for the 23 auxiliary statements. No registered solution or machine-verification claim is included.
