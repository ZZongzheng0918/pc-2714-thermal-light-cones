# Proof guide for research note 11

The [paper](output/pdf/ising-phase-v11.pdf) derives conditional analytical estimates for the Ising model. No unrestricted solution is claimed. All hypotheses on field strength, placement and probe choice matter.

## Dependency map

- **Theorem 1.** Sections 4–7 compare transport ranges and control the time-integrated defect of a frozen interval after subtracting the thermal response. Section 8 composes the estimate in rank order. The earlier inputs are the local commutator, transport, fluctuation, moment and composition estimates of [note 4](../../submission/thermal-cuts-v4.pdf), the front derivative estimate of [note 7](../v7/output/pdf/thermal-current-v7.pdf) and the Fourier and compression estimates of [note 9](../v9/output/pdf/frequency-cancellation-v9.pdf). The phase criterion and the translation argument are in [note 10](../v10/output/pdf/projected-variation-v10.pdf). The directional short-bond hypothesis of that manuscript is not assumed.
- **Theorem 4.** One sublinear weak interval suffices when its length exponent exceeds the reciprocal of the decay exponent minus one, written precisely as γ > 1/(α−1). Apply the defect on a single time interval with a fresh profile, then bound the low- and high-frequency integrals separately. Section 10 uses this theorem to relate the fully active sample to a derivative with respect to independent interval activation probabilities.
- **Theorem 5.** The shell estimate in Section 12 concerns a diagonal classical Gibbs law. Sections 13 and 14 include changes in the dynamics, the state and the cut. Section 15 transfers that derivative to a positive weighted vector space on a truncated time interval. The derivative of a squared sample would vanish by symmetry even without the new estimates. The field interpolation remainder is still open.

## Lean and numerical checks

The [Lean record](../../formal/records/lean.txt) covers 361 named results and begins with the assembled SHA-256 and toolchain. Its 53 inherited fragments have the same contents as the previous audit. Three additions supply 12 results.

| File | Count | Checked steps |
|---|---:|---|
| [Tangent](../../formal/src/Tangent.lean.inc) | 5 | Heat commutation, differentiation given the heat-filter property, stationary cancellation, mixed commutator and exact defect algebra |
| [Channels](../../formal/src/Channels.lean.inc) | 4 | Orthogonal norm identity, majorization, double-flip bounds under orthogonality and difference algebra |
| [Dephase](../../formal/src/Dephase.lean.inc) | 3 | Finite Gram expansion, row bound and untouched-spin estimate |

The real-time kernel, spatial estimates, spin-sector orthogonality hypotheses, probability expansion, limits, and conclusions of the three paper theorems are not proved end to end in Lean. The combined audit is a collection of lemmas, distinct from verification of the challenge statement.

[The numerical test](checks/ising.py) builds five-site matrices with all-positive couplings. It compares a direct window sweep to the frequency sum, checks the conditional blocks and tangent identities, and tests finite differences for the uniform perturbation and for sites 2 through 4. In the last comparison the projection derivative is itself a central difference, so the test checks the product rule and the other two differentiated factors. The record is [here](records/ising.txt). Last digits may vary by linear algebra library.

To audit the source hashes and theorem names, run `python -I -B reproduce.py --skip-numeric`. To run the matrix checks, omit the flag. With the matching authorized challenge file and a configured Lean 4.35.0 environment, use `python -I -B reproduce.py --challenge PATH/Challenge.lean --lean`. Generated material stays under a local temporary directory. No server connection is needed by the verification scripts.
