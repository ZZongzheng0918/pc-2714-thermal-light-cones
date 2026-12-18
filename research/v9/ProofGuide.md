# Verification guide for research note 9

The assembled Lean 4.35.0 run with Mathlib v4.35.0 covers 332 named theorems. The 45 previous source fragments from [note 8](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/c95681904014abdaac67898bfc134d4d321d9efd/formal) are unchanged. Five new fragments add 26 declarations.

| Source | Added | Scope of the check |
|---|---:|---|
| [Tails](../../formal/src/Tails.lean.inc) | 10 | Cumulative sums, cosine increments, sharp grid Lipschitz duality, the primitive step, cell identity and Young inequality |
| [TailBound](../../formal/src/TailBound.lean.inc) | 2 | Telescoping estimate for the two nonnegative quadratic forms |
| [Grid](../../formal/src/Grid.lean.inc) | 3 | The two-energy hypothesis implies the grid estimate and the thermal target via the net current |
| [Cover](../../formal/src/Cover.lean.inc) | 7 | A finite list of upper bounds on time bands implies the balance condition and the thermal target |
| [Detrend](../../formal/src/Detrend.lean.inc) | 4 | Exact removal of a constant in the dual test, estimate for a filter vanishing at the last node, and constancy of the tail shift on a flat prefix |

Use [the audit log](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/08f15ea9ddaf2168cc68413457310fdb2287b2eb/formal/records/lean.txt) to inspect dependencies. The assembler checks the task revision, input hash, declaration list and permitted axioms. It rejects unexpected diagnostics. The local reproduction command checks the stored record unless a fresh Lean build is requested.

## How to apply the conditional theorems

* In `upper_of_grid_square`, the frequency list uses physical units. The rescaled list in the paper divides by the distance to get physical frequencies. The two physical energies equal the displayed scaled quantities divided by the distance and its cube, respectively.
* `upper_of_cover` permits frequencies chosen independently of the energy gaps. For note 9 section 9 use physical frequencies $2^k/r$ and multiply the cover amplitudes by the number of middle cuts. The initial mass is included in the allowed tolerance and additive constant.
* For `freq_detrend`, include a final node at the cutoff with zero multiplier. Insert zero coefficients at any missing endpoints. The witness supplied by `freq_dual_witness` has adjacent differences bounded by the grid spacings. Multiplying it by the taper yields zero endpoint values after centering at the first node. The proof can therefore subtract any constant from the tails.

The spectral expansion, the window integral, the continuous transforms, asymptotic estimates, projection comparison, infinite cover comparison and delayed example are paper arguments. The audit does not prove the general uniform bound. The [numerical script](checks/tails.py) computes windows by sweeping the vectors at both endpoints of each interval. Separately it forms the gap differences and checks agreement. Its three cut averages in four spins diagnose identities without extrapolation to large volume. Its delayed signal uses triangular averaging for a finite illustration.
