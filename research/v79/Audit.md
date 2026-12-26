# Scope and checks for note 79

## Proof dependencies

The standing assumptions and external inputs are given in Section 1. The failure sequence, its common interval, its selected carriers and receiver synthesis are conditional inputs. This note does not prove that a failure sequence exists. In particular Sections 5–8A use the specific physical source and the unmasked signed selection from notes 69 and 77. Slot-dependent auxiliary masks which break the adjoint symmetry would need a separate argument.

| Claim | Main check | Limitation |
| --- | --- | --- |
| Aligned energy order | Common left unitary after free propagation, cancellation of right energy, Gram order in both directions | A common left unitary is unavailable for unaligned observation times |
| Tagged separation | Undo the dressing, preserve the norm of the opposite factor in both truncations, test both edges | Requires the prefix support, endpoint separation and total reading cost specified in Section 4 |
| Second primitive | Exact single-spin derivative, thermal pairing, symmetric double zero and summable shell multipliers | Integration by parts uses a smooth pulse |
| Positive outputs | Two separate time averages, followed by the real thermal projection | The bare square root is never assumed to retain the bandwidth |
| Packet comparison | One physical shift phase per carrier, followed by a sum in root norm | This argument alone cannot delete coherent combinations of frequencies |
| Joint square sum | All levels use the same leaf record before the adjoint synthesis | The remaining current has a growing weight |
| Coherent deletion | Double the outer band, then integrate twice by parts on the distant matrix entries | The retained intermediate band may still carry a large pressure |
| Cone comparison | Positive dual witnesses, singular Grams allowed, independent compression per spatial cell | The number of deletable directions may be zero |
| Free fermion control | Open boundary comparison, full thermal transport and its restriction to linear fermions | Long strings and a different receiver put this example outside the problem |

## Independent numerical controls

Each CSV has one header and 10,000 data rows. The first and fifth columns are the case and the step. The summary groups these by step across all 100 cases. The same step index has different meanings in different tests.

| File under records | Computation |
| --- | --- |
| pointgame.csv | Adaptive worst-emission receiver at one observation time, 17 fractions |
| pulsegame.csv | Same receiver game averaged over 13 times before minimization |
| coherent.csv | Positive dual ascent, spectral reoptimization and a feasible primal correction for three packet columns |
| primitive.csv | Two-energy kernel versus an independent direct expectation at 100 times |
| graph.csv | Two matrix inequalities on seven aligned earlier times |
| square.csv | Shared sender, disjoint outputs, discrete carriers and a bandwidth scan |
| fermion.csv | 100 Runge–Kutta steps along each crossing interpolation on the Fock and one-particle spaces |

The first three are adaptive. The final cost in the coherent test has maximum reported gap below 0.0000237, subject to floating point precision. The other two games retain nonzero gaps. A lower bound of zero is inconclusive and no sign between sampled times is asserted.

The primitive test uses an anticommutator with the cut current. A preliminary choice sandwiching the current between two near projections gave a near-zero matrix whose normalization magnified roundoff. That unstable normalization was discarded. The countermodel control also computes the deliberately incorrect annihilation transport as a sensitivity check.

The numerical comparisons use NumPy with absolute tolerance 1e-7 and relative tolerance 1e-6 for CSV replay. Local assertions in the scripts test algebraic residuals more tightly. Floating point results are diagnostic. Linear algebra routines can choose different bases or optimization paths on different machines.

## Verification boundaries

The Lean record lists the source SHA-256 and the dependencies of 22 auxiliary theorems. The allowed standard dependencies are propext, Classical.choice and Quot.sound. The archive contains only the paper, guides, local verification programs, Lean source and output, the CSV tables, the summary and hashes. The default replay does not require the original working tree. A complete formal solution for PC-2714 remains unavailable.