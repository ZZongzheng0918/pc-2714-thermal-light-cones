# Signed thermal currents · verification map

The 306-theorem build extends the [278-theorem supplement](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/da45f3e4019b2140f03398540a9ba25b0efdbc47). All previous fragments are retained. The new audit was run in a single assembled Lean 4.35.0 file with Mathlib v4.35.0. The full registered theorem has not been established for arbitrary Hamiltonians.

| Fragment | New theorems | What the code establishes |
|---|---:|---|
| [Net](../../formal/src/Net.lean.inc) | 8 | Exact signed derivative of the sum of middle-cut probabilities, continuity, oriented integral identity, endpoint and small-initial-mass estimates and the implication from NetInput to the target. |
| [Extrapolate](../../formal/src/Extrapolate.lean.inc) | 3 | A Hilbert or normed-space finite-tone estimate with no separation parameter, including uniform approximation error. |
| [Annihilator](../../formal/src/Annihilator.lean.inc) | 6 | Extrapolation after unit-circle first differences. An aligned finite response is bounded by its value at zero after cancellation. |
| [Cosine](../../formal/src/Cosine.lean.inc) | 5 | Algebra of conjugate phase pairs and the finite sign-polynomial criterion. Reverse all signs to handle the other orientation. |
| [Balance](../../formal/src/Balance.lean.inc) | 6 | The finite pairing cost bounds the even response. A uniform BalanceInput implies NetInput and therefore the stated light cone. |

The hypotheses of upper_of_net and upper_of_balance are explicit. Neither theorem provides a universal certificate for those hypotheses. In particular the representation of the physical even response by frequency pairs of bounded cost is still missing in general. The history of the original submission is preserved in [issue 935](https://github.com/OpenRSI-Foundation/physics-commons/issues/935).

The cumulative-measure change of variables, the continuum version of the sign criterion, the asymptotic exponents, and the arguments importing earlier thermal bounds are on paper. The new code checks the discrete core. The [matrix script](checks/signed.py) tests only finite examples. It computes the even response of a physical local insertion averaged over three cuts, the cosine coefficients, a telescoping frequency pairing, and the analytic derivative. The perfect-transfer tests use all excitation sectors. The near-coincident frequencies test paired finite differences and numerical quadrature of the cumulative measure.

The [compiler record](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/c95681904014abdaac67898bfc134d4d321d9efd/formal/records/lean.txt) starts with the assembled SHA-256. The replay script checks the list of declarations and restricts dependencies to propext, Classical.choice and Quot.sound. Giving an authorized local copy of the task also checks the assembled source digest. The compiler is executed again only with the additional --lean switch. The official full-task checker is separate.
