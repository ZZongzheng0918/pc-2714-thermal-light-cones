# Scope and audit

## What was checked mathematically

* The new frequency selection maximizes over all late times before treating the tails of the two Schwartz windows. Parseval in the real frequency variable, monotonicity of the projections in the cut and averaging over a translated lattice are separate steps. The integrated mixed Gram identity uses the common time weight. Orthogonality is not used at a single time.
* A projection on the right of the packet maps may not commute with a middle-band mask. The proof removes right contractions only in squared row power. The original estimate retains the basis supremum. The smooth strip approximation keeps the receiver fixed.
* Both slot signs enter the ordered prefixes before taking the positive part. The kernel has a positive mixed second difference in ordered coordinates as used in (25). Its scale factor is d. Far rectangles and small signed sums cost a summable error. Cauchy–Schwarz is applied before division by receiver power.
* The smoothed source in Section 5A is necessary for the import of the spatial estimates from note 76. The early-time correction is small on the chosen tail. The exact resolvent is restored after spatial localization. The maximal estimate controls the sum of coordinate suprema, which permits dropping all unstable strips simultaneously. The final input tested for persistence is the resolvent of the local spin.
* The field exclusion uses a mixed two-pair excitation and the strict difference between the two bond strengths. The local suffix argument uses a nonzero Pauli character and a fixed relative-entropy comparison. These arguments concern the spin multiplier before downstream output masks.
* The positive example changes the preparation and time scale. Its constants depend on the fixed parameters and number of columns. Its sign is checked by the forward-minus-reverse real pairing. No counterexample is claimed for propagation from a single site.

The note uses spatial, thermal and magnetic estimates from the fixed references in the paper. Independent readings checked the new deductions against the cited hypotheses. The earlier series has not been formally verified as a whole.

## Finite tests

Python 3.12.14 and NumPy 2.3.5 were used locally on a 64-bit Windows system. In each table, case runs from 0 through 99 and step from 1 through 100. The four tables contain 40,000 rows combined.

| Table | Procedure | Diagnostic |
| --- | --- | --- |
| [strips](records/strips.csv) | Proximal optimization for bounded receiver prefixes on widths 8 through 128 | Worst bracket width fell from 0.24858 to 0.00490. The largest direct vs Abel error was below 6e−17. |
| [lines](records/lines.csv) | Normalized matrix powers for all surviving two-window candidates on 5–8 spins | Worst bracket width fell from 0.13564 to 0.00342 or less. The smallest leakage at the direct eigenvalue optimum was 0.00349048. |
| [gram](records/gram.csv) | Five spectral columns, 100 carrier spacings, translated squared-sinc quadrature evaluated by its exact frequency kernel | The 2,800 trials above spacing three have zero mixed off-diagonal norm. At smaller spacings a rotated lower bound can exceed the coordinate test. |
| [damped](records/damped.csv) | Scan 100 detunings, compare the resolvent, source, commutator, numerical derivative and translated integral | Both signs occur. With the declared relative margins, 43,206 coordinate tests retained their sign at the sampled times. |

The two iterative tests use previous steps. The two scans change a parameter. These are 100 computational rounds in each of four experiments. They are not independent analytic proofs. The Gibbs contrasts used in the two scans are finite static test maps. The asymptotic ramp and mask conditions in (1) are not imposed in the simulations.

## Formal and release checks

The Lean source has 22 named auxiliary statements. Each has a recorded axiom report and the compiler log identifies the source by SHA-256. The replay rejects placeholders, unexpected axioms and incorrect file hashes. The main analytic statements remain paper proofs.

Recompute with `python -I -B reproduce.py`. To regenerate a table deliberately, use the corresponding script with `--record` in a separate working copy. No network service or private data is used for the numerical tests. The PDF and source contain the references needed to locate the previous results.
