# Audit of the signed-return estimates

## Proof boundaries

The static comparison is imported from [note 72](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/6ecacd6e6f9875e0fa43834c0825840faf0c7e4d/research/v72/output/pdf/velocity-v72.pdf). The early and annular estimates and their connection to a failure sequence depend on prior notes. None of the new implications proves the existence of such a sequence.

| Claim | Dependency or possible failure mode | Check |
|---|---|---|
| Theorem 1 | Time reversal of different translates could introduce conjugation | The real symmetric receiver reverses and exchanges the two vectors. Both shifts in (8) are needed |
| Lemma 2 | Absolute values of operators could lose localization | The squared operators of the self-adjoint difference and its absolute value agree, giving identical right-tail norms |
| Proposition 3 | Entrywise source errors could grow with sample count | Subtract Gram matrices restricted to the short boundary interval using the squared Hilbert–Schmidt masses |
| Lemma 4 | Many changes of both cuts | Expand both prefixes at fixed resolutions and sum squares over the last factor first after dropping the output map |
| Theorem 5 | Product variation could reintroduce a large velocity | Logarithms appear only with a negative power of distance. Compression uses samples at early times |
| Theorem 6 | Nonnestedness of Gibbs projections | Compare the smooth restrictions by a two-sided resolvent identity. The hard-cutoff estimate has a separate dependence on the list length |
| Theorem 7 | Moving a spectral projection through an order inequality | Invert positive shifted matrices before testing the band. The spacing error is explicit |
| Corollary 8 | Reusing an estimate on a new target at every scale | The target is fixed along its list. For multiple targets a sum of target norms is charged |
| Equation (21) | Every missed direction treated as transmission | Early vectors force a lower bound even without any late receiver power |
| Theorem 9 | Constants depending on truncation degree | The filter is an explicit convolution with degree proportional to log distance. Both bin polynomials and source errors have explicit distance budgets |
| Corollary 10 | Independent delays and cuts multiplied by a sample count | The probability-normalized observation maps are used on both sides with a common lattice phase |
| Theorem 11 | Frequency smoothing could wash out the early error | The low component is extended by polynomial interpolation. Its early norm dominates a negative power of distance for each prescribed positive exponent asymptotically |
| Theorem 12 | A signed trace lower bound applied to every vector individually | Use a rank split of the return on the low singular subspace, then bound the positive late power on the selected right singular space |
| Theorem 13 | Gap multiplicity or aliasing | The scalar recurrence uses at most one root per distinct gap plus the target root. Repeated roots only enlarge the bound |
| Proposition 14 | An artificial rapid signal mistaken for physical motion | Its one-step norm is at least order 1/T, violating the required distant-cut estimate when T is sublinear |

## Data and reproducibility

[verify.py](checks/verify.py) uses [base.py](checks/base.py) for the straight Gibbs transport and storage. There are 10,700 numerical rows. Replays compare against the stored text with absolute tolerance 1e-7 and relative tolerance 1e-6. Smaller identity errors are also tested internally.

* [search](records/search.csv) uses 100 choices of field, inverse temperature, observation time, early width and delay. There are 100 multiplicative updates evaluated per choice. The trace bound uses a common probability vector and a matrix upper bound for every trial vector. Across the 100 final rows the median improvement factor over uniform sampling is 1.38349, the median relative bracket width is 0.00098124 and the maximum is 0.010213 or less. These are floating-point bounds. There is no interval arithmetic certification.
* [packed](records/packed.csv) uses 100 three-site choices and computes the powers in Section 14. Equal gaps are grouped to ten decimal places with group norm cutoff 1e-10. The imposed Gram cutoff is 0.035. Thirteen systems have an empty selected input space. Empty spaces retain zero placeholders for the absent power test. The operator comparison is checked in all systems.
* [samples](records/samples.csv) tests the complex time-reversal identity and independently integrates jumps of a delayed odd time kernel. The largest reconstruction error is below 9e-17.
* [bands](records/bands.csv) uses adjacent nonnested projections with explicitly measured defects. The example uses the individual defect in each soft comparison. It does not identify the sharp constant in (17).
* [shift](records/shift.csv) integrates shifted causal columns directly in a finite spectrum. It tests the boundary error with a coarse bound. This test alone need not have small early leakage.
* [witness](records/witness.csv) samples the cyclic translation example. The largest trace leakage at zero delay is below 4.2e-15 while all normalized pairings exceed 0.29.
* [sustained](records/sustained.csv) tests the continuous observation example with ten convolution orders and ten ratios. The Fourier approximation uses 8,192 samples and drops coefficients smaller than 1e-15. The finite choices T equal the squared convolution orders. This checks the construction and the one-step obstruction, not its limiting asymptotics.
* [recurrence](records/recurrence.csv) checks the generating polynomial identity on scalar sums of exponentials. The largest recurrence error is below 1.8e-14.

The [Lean dependency record](formal/Pair73.lean.log) covers 36 auxiliary algebraic statements from [this file](formal/Pair73.lean). The three main analytic estimates, their consequences and the counterexamples are paper proofs. The official checker has not accepted a completed solution here.
