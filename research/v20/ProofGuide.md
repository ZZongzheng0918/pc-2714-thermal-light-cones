# Review guide for research note 20

[Manuscript](output/pdf/ordered-spin-flips-v20.pdf) · [TeX](src/main.tex) · [Earlier arguments](../) · [Public v19](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/commit/ac2925627e2ca79c6e6220267e87950fe58d5d27)

This is a research draft for a special case of PC-2714. The main issue is still the conditional probability of a rare longitudinal readout when an adversary may prepare an arbitrary input state. A tiny isolated Gibbs probability of an input space does not bound a Rayleigh quotient on it.

## Logical dependencies

1. Use the conditional small imaginary-time bounds and moving estimate of notes 4, 14 and 15 at a fixed sufficiently small weight. Note 18 gives the link from a controlled readout to the commutator, and note 19 supplies the common exceptional projection. The general problem is broader than the saturated homogeneous chain in (1).
2. On pages 4–14, Theorem 1 removes the stopped terms in operator norm. The label estimate (15) is applied at the entrance to a *new* interval. The more expensive restart applies at an original intervention. One cannot afford the latter at every release. In (19) count first occurrences inside a stage. A repeated letter costs nothing new in the masked propagator.
3. In the positive comparison for signed insertions, the two completely positive pieces sum to the identity channel plus a conjugation. The release is on the discarded side. Absolute values are used to control failure histories only. The completed sum can have either sign.
4. On pages 15–20, Theorem 5 uses the sum of the pointwise suprema of profile differences. Covering in an ordinary pointwise metric without the summability would miss the interchange with the correlated state. Theorem 7 uses the true state inside (27). The insertion of a parity pinching changes the state. It is made at the starting cut, and a factor two per piece is paid before taking logarithms.
5. On pages 21–23, Proposition 8 truncates the dressed projection expansion before applying the ordered decomposition. In (33) add amplitudes first, then square. The right-hand side uses the original path norm, and both matrix indices must be tested. This route retains the signed magnetization sum.
6. On pages 24–28, Proposition 9 gives a relative comparison on a short arc for a retained sender of length of order the fifth power of its allowance. The weighted product estimate is applied separately on segments between kicks. The finite-range estimate is note 18, Lemma 4. The minimization (38) is an exact dual formula, with the operator on the receiver dominating the response after extension by identity.
7. On pages 29–32, Proposition 10 tests every subinterval with the same list of rates. The buffer unitary is taken in a left frame. Its error may depend on the preceding pulses. At a fixed error time dominate the reduced insertion by a common right operator on the incoming marginal and integrate *before* taking its norm. Ordinary pulses on the next interval then have the same generator for every past. This is what permits the shorter length bound conditional on (39). The receiver is still unrestricted.
8. On pages 33–35, Theorem 11 uses both signs in (43) for the physical effect. A block diagonal of a given offset is an orthogonal direct sum. Positivity controls the near offsets before substituting the signed compression. In (42) multiply the narrow energy projections on the outside. No commutation of the energy and exceptional projections is assumed. In particular, the input to the original experiment need not itself be an eigenstate.
9. Page 36 specifies the remaining sufficient estimates. Neither counting releases nor averaging the Gibbs weights gives the missing uniform bound. The original registered theorem has not been proved or verified.

## Numerical checks

The reference environment used Python 3.12, NumPy 2.3.5 and SciPy 1.18.1. Run `python -I -B reproduce.py` from research/v20 to check digests, audit the saved Lean output, repeat the small experiments and inspect every stored row. Exact diagonalization describes the finite-matrix method. The numbers are floating point, with no interval certification.

For a complete rerun use new output names. The long sweep originally used a time budget and stopped at a job boundary. The command below specifies that boundary explicitly. All schedules use the generator of (1) with J equal to one and open ends. CPU time and the last digits can vary across systems.

```text
python -I -B checks/spectrum.py --jobs 218 --output new-sweep.csv
python -I -B checks/flow.py --full --steps 64 --output new-flow.csv
python -I -B checks/refine.py new-flow.csv new-refine.csv
python -I -B checks/pinch.py new-pinch.csv
python -I -B checks/energy.py new-energy.csv
```

| File | Scope and interpretation |
|---|---|
| [sweep.csv](records/sweep.csv) | 20328 rows and 19632 distinct tuples of size, field, inverse temperature, gap, time and pulse flag. Some grids revisit the same tuples. The first part spans 8–12 spins, followed by additional grids on 10–12 spins. The receiver is the gap plus four sites. The high-energy eighth, top two states, and two aligned prefix basis states are separate diagnostics. They are not the common projection in (8). |
| [energy.csv](records/energy.csv) | 480 settings at 9–12 spins, each with three window widths. The last two columns test a finite diagonal split with an illustrative radius and the Frobenius tail. They do not evaluate the constants in (43). |
| [flow.csv](records/flow.csv) | 72 physical rotations, 288 choices including the retained block size. Integrate (31) on the maximal eigenvector of the uninterrupted physical effect. Site 1 is the site nearest the cut. The absolute column integrates the sum of the absolute transverse currents. |
| [refine.csv](records/refine.csv) | The six largest absolute discrepancies from the preceding table with four times as many subintervals. Refinement checks these six only. |
| [pinch.csv](records/pinch.csv) | 1,728 observations at 8–11 spins. The positive part is taken after weighting the difference of the advanced marginals. The initial state is a pinched full Gibbs state. |
| [ordered.txt](records/ordered.txt) | Generator conservation and direct evolution with two stages, two time signs, a pulse and a reset. The toy deadlines coincide at the final time. |
| [memory.txt](records/memory.txt) | Four retarded identities and a check of the Taylor approximation. |
| [dual.txt](records/dual.txt) | Eight fixed four-site output tests. The positive input and the shifted witness give two numerical bounds. The shift is checked by diagonalization independently of convergence of the optimizer. |

The [history checks](checks/history.py) also test 80 joint states with past-dependent perturbations and 36 signed schedules with attenuation, pulses and a suffix reset. They check a reduced matrix inequality and the finite operator-norm comparison in the proof of (43).

The [audit](checks/audit.py) verifies the saved schedules and compares overlapping samples. Degenerate maximal eigenvectors can vary between libraries. The small examples on pages 37–39 do not access the asymptotic regime.

## Formal audit

The [ordered word file](../../formal/src/Ordered20.lean.inc) adds 16 declarations, and the [parity file](../../formal/src/Parity20.lean.inc) adds 20. The [record](../../formal/records/lean.txt) contains the assembled input digest and axiom reports for 578 auxiliary theorems. The formal files do not prove the operator estimates or the registered theorem. The bundle omits the restricted task file.

With an authorized local copy of the matching challenge, use `python -I -B reproduce.py --challenge PATH/Challenge.lean` to check assembly. Add `--lean` to recompile with matching Lean 4.35.0 and Mathlib on the Lean search path. The option `--tex` rebuilds the paper with pdfLaTeX.
