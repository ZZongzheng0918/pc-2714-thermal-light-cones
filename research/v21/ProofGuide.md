# Review guide for research note 21

[PDF](output/pdf/energy-exchange-v21.pdf) · [Source](src/main.tex) · [Note 20](../v20/output/pdf/ordered-spin-flips-v20.pdf) · [Public baseline](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/commit/5aae373a3bcc8202a13c31e1473b376e64cfd751)

This note treats the fixed, spatially uniform transverse field and positive saturated Ising bonds at exponent 5/2. There is no proof of the general PC-2714 theorem or of a linear cone for this special case.

## Short critical reading path

- **Pages 1–3.** Fix the incoming window, before applying the common exceptional projection. Equation (6) uses the physical positive effect and the operator approximation of note 20. An individual pure vector in that window can be used throughout.
- **Pages 4–13.** The whole experiment has small imaginary-time comparison cost on the two sides. Only the total energy is controlled. The unit-offset truncation permits a large Gibbs exponent on its retained part. Equations (8), (17) and (18) have an exterior price. Replacing the exterior test by the identity can invalidate any useful decay.
- **Pages 14–23 and 30–34.** Read Lemma 6, Theorems 7, 8 and 11 together. Increasing a span may increase its Gibbs weight by an arbitrarily large factor. First truncate energy offsets, then order the input bath energies from high to low. The order of the left and right factors in the moving expansion uses monotonicity. For Theorem 11 a reset must be after the current mark for the low-order assertion. Pulse positions on the sender belong to a prescribed polynomial list. Uniformity in the duration uses the incoming energy phase in (48), which removes the extensive sender energy. The projection may depend on the chosen incoming space. A different projection for each word does not suffice in (37).
- **Pages 35–39.** Theorem 12, independently of the exterior argument, controls the signed magnetic second moment for any amplitude. The local estimate (53) uses the finite-range input in note 18, Lemma 4. The cell calculation spends a fixed fraction of the analytic weight in the long evolution. The remaining weight controls brackets of every fixed order. Formula (51) follows by a sequence of gaps between spectral thresholds. The order of the commutator is chosen after the desired inverse power.
- **Pages 40–42.** Check the sign of the second commutator against (57). The boundary term has bounded norm by summability of the strength across a cut. The smooth near-zero multiplier costs a bounded constant. The error estimate (59) alone would not prove the high-probability assertion. The proof also verifies the repeated commutators for the transverse observable.
- **Pages 43–50.** Theorem 14 and Proposition 15 distinguish the nearly stationary contribution from long strictly directed products. Two smooth cutoffs in a fixed order precede (62). The successive gaps in (63) are of order the inverse number of steps. Estimate (66) prevents amplification of the small errors by uncontrolled intermediate powers. For (69) truncate the output joint energy before the ladder test. The reversed motion uses the adjoint of the entire dilated unitary. The displaced energy includes the inert bath copy. No classical exit probabilities are multiplied.
- **Pages 51–52.** Theorem 16 extends the spectral estimate to general two-body interactions of exponent 2+u for 0<u≤1/2. The finite-range growth scale is changed to match the exponent. The reduction from a general thermal commutator to such a measurement remains open.
- **Pages 53–57.** Original finite data and remaining conditions. For the conditional approximation theorem on pages 24–26, both the size and the tilted cost assumptions in (38)–(39) are open. The exterior affinity on pages 27–29 uses an unnormalized Gibbs weight and may exceed one.

## What would close the special case

A sufficiently large fixed inverse power for the supremum of (61) would suffice. Apply (51)–(52) to the part outside the physical projection and (47) inside. Sum the polynomially many terminal tests and use (6). The control budget must cover the finite-volume reduction in note 19, Theorem 2, and the comparison in note 18. Note 19, Theorem 7, then supplies the commutator implication. An independent sufficient estimate is the signed second moment on both matrix indices of every surviving path in that theorem. It can now be tested using (50) at the indicated mesh. No smallness of the near-zero transverse response has been assumed as a fact.

## Reproduction

Run from this directory with Python, NumPy and SciPy 1.12 or later. The supplied records are numerical diagnostics. Spectral projectors near clustered eigenvalues can depend on precision and threshold choices. The finite checks do not certify asymptotic constants.

    python -I -B reproduce.py
    python -I -B reproduce.py --challenge /path/to/Challenge.lean
    python -I -B reproduce.py --challenge /path/to/Challenge.lean --lean
    python -I -B reproduce.py --tex

The first command checks SHA-256 digests, named Lean declarations, the recorded dependencies, small independent matrix calculations and every saved row. The second regenerates the audited input using the authorized local challenge and checks its hash. Compilation needs Lean 4.35.0, matching Mathlib and LEAN_PATH. A TeX rebuild uses pdflatex with two passes. Differences in PDF metadata may change the rebuilt hash.

To regenerate the large numerical records use new output names. The scripts use exclusive creation and do not overwrite existing records. Keep the bundled originals for checksum verification. Compare numerical columns with a floating-point tolerance.

    python -I -B checks/quench.py --output new-quench.csv
    python -I -B checks/exterior.py new-exterior.csv
    python -I -B checks/readout.py new-readout.csv
    python -I -B checks/moving.py new-moving.csv
    python -I -B checks/frequency.py new-frequency.csv
    python -I -B checks/ladder.py new-ladder.csv

| Record | Rows | Main observable |
|---|---:|---|
| [quench](records/quench.csv) | 2,880 | Physical and separated energy changes from the best window at time 12. The reverse protocol starts with time 2 and a pulse. |
| [exterior](records/exterior.csv) | 324 | Joint measurement order, a real swap with a thermal register and a two-spin readout. |
| [readout](records/readout.csv) | 324 | Weighted order, exterior affinity, pinching and the nearly stationary output test. |
| [moving](records/moving.csv) | 2,592 | Three fixed and fifteen monotone lists with offsets 0, 1 and 2. Exact zero rows are removed before orthogonalizing. |
| [frequency](records/frequency.csv) | 72 | Operator identities, top-state near-degeneracy, commutator norm and overlap at a finite diagnostic threshold. |
| [ladder](records/ladder.csv) | 2,250 | Five cutoffs on the actual four-site marginal. Columns p1 through p6 are squared norms of unscaled powers. The interference term is signed. |

The Lean log covers 605 auxiliary declarations. [Energy21](../../formal/src/Energy21.lean.inc) contains 17 new estimates and [Ladder21](../../formal/src/Ladder21.lean.inc) contains 10, including a finite complex matrix result under a strict energy support assumption. There is no formal derivation of the operator-locality bounds, the Gibbs inequalities or the target light cone. The gated task, assembled input and machine-specific files are excluded.

The [derived interference summary](records/interference-summary.csv) takes the minimum and maximum of the interference column across the five times, using the negative sign rows once per parameter and mesh. It records a sign change if the minimum is below −1e−7 and the maximum above 1e−7. This summary adds no independent trajectories.
