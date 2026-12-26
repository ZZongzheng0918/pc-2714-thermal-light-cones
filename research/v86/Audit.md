# Audit of research note 86

## Analytic checks

* The displacement uses the negative derivative of the squared real prefix projection. The cross term is paired with the same receiver on both pieces of the sender. Each shell includes both outer rectangles and the full Laplace parameter.
* A proposed square sum of block Schatten four-norms failed under unitary mixing. Fourier mixing of the diagonal matrix units changes that norm by the fourth root of the block count. Section 4 instead uses the maximum of two stack norms. The adjoint exchanges the stacks. Both spectral masks depend on a row label minus a column label. The right tail is taken **after** the modular shift, using singular values.
* Strong fields are split after projecting onto the spatial increment. The low term uses the original sender without a triangular reset cost. The earlier prefix is removed separately using Lemma 3. No compactly supported frequency filter is integrated against an exponential growth estimate in time.
* Every transformed thermal pairing in the mixed lower-bound construction also transforms the density. The rank argument bounds the transformed density by the split one in positive order. The cold exterior, ordered block and idle readout are separated only for a bounded number of intervals at a time.
* The conditional pressure test is chosen from the final amplitudes and held fixed in the signed decomposition. It is a real-linear test on purifications. Replacing the reference marginal by a time-dependent one within individual first-departure terms would invalidate the calculation.
* In Theorem 9 the input belongs exactly to the auxiliary complex prefix. In the original tree this property is replaced by a leakage estimate with a distance buffer. The left, measured and real marginal projections have different roles. Duhamel is used with oriented times on the negative half-line as well.
* The half-line response in Theorem 10 includes the endpoint term produced by integration by parts. The discrete stress test records the error if that term is dropped. Equation (30) is a separate time-window calculation. The multiplier at mode zero is the length of the retained interval. The finite circle is longer than every displacement used in the convolution, preventing wraparound.
* The estimate on the sum of squared injection norms is unconditional in the high-temperature model. The large lower bounds on backward responses and the relative frequency errors require the assumed fast sequence. No unconditional decay estimate for the adjoint evolution has been obtained.

## Finite studies

Each table contains 100 settings by 100 rows. The parameters are deterministic and the scripts recompute their rows before comparing them with the stored CSV. The maximum discrepancies below refer to the recorded run. Floating point roundoff may depend on the numerical library.

| Script and data | Test | Outcome |
| --- | --- | --- |
| [current](checks/current.py) · [CSV](records/current.csv) | Adaptive search on the Hermitian Gibbs sphere, four or five spins | Minimum terminal ratio 0.990534. Lag expansion error below 6.7e-15. |
| [fresh](checks/fresh.py) · [CSV](records/fresh.csv) | Adaptive initial Pauli direction, five or six spins | Minimum terminal ratio 0.979768. Opposite fresh and inherited signs in 44 settings. |
| [pressure](checks/pressure.py) · [CSV](records/pressure.csv) | Compact conditional pressure test, three spins | Signed integral error below 3.2e-15. The first and last integrands change sign in 78 and 80 settings. |
| [displace](checks/displace.py) · [CSV](records/displace.csv) | All-cut integral and analytic rotation, five spins | Integrated discrepancy below 1.8e-15. Both signs occur among perturbed endpoint changes. |
| [delay](checks/delay.py) · [CSV](records/delay.csv) | Adaptive error maximization for a finite discrete cosine kernel | Largest exact norm divided by its bound 0.756319. Omitting the primitive boundary term produces errors up to 38.18. |
| [modes](checks/modes.py) · [CSV](records/modes.csv) | Nested discrete Fourier windows in the compressed frame, three spins | Signed summation error below 2.3e-12. The derivative identity agrees within 6.8e-14. |

The delay diagnostic uses positive scale parameters starting at two to keep the unused first-column denominator nonzero. Its finite sine primitives vanish at the far endpoint. The discrete Fourier kernel counts both ends of an integer interval, explaining the extra one in its zero mode. These two tests have different boundary conditions. The three-spin diagnostics simplify the observation operator and do not simulate an asymptotic optimizing sequence. Several numerical parameter values extend beyond the unspecified small-temperature-parameter regime of the paper.

## Formal scope and dependencies

The Lean log is tied to the source by SHA-256. The reproduction script audits all 17 named auxiliary proofs against the standard Lean axiom list. It does not verify operator analysis, asymptotics, the imported mathematical claims of earlier notes or the official challenge target. The paper depends in particular on the polynomial-time locality estimates of note 64, the receiver restrictions of notes 83–84, and the isolated thermal moments, projection bounds and trigger-sector derivative estimate of note 85. Their pinned links are in the paper. This supplement does not establish a full solution or an improved general propagation exponent.
