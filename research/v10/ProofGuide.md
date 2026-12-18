# Verification guide for research note 10

The combined audit covers 349 named theorems. Its 50 inherited source fragments agree byte for byte with [the previous release](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/08f15ea9ddaf2168cc68413457310fdb2287b2eb/formal). [The audit](../../formal/records/lean.txt) starts with the SHA-256 of the locally assembled source and the Lean version. The [assembly tool](../../formal/assemble.py) checks the revision of the authorized task and matches names and axioms against the record.

| Source | Additions | Scope |
|---|---:|---|
| [Nodes](../../formal/src/Nodes.lean.inc) | 7 | Window increments, telescoping variation, chord comparison, discrete lower and upper filter inequalities and removal of the affine part |
| [Band](../../formal/src/Band.lean.inc) | 7 | Scalar bounds for the two-scale multiplier, the algebraic area and variation estimates, squared leakage, shifted averages and geometric summation |
| [Phase](../../formal/src/Phase.lean.inc) | 3 | Scalar conversion of the squared front estimate, passage to net current and a conditional proof of the target via phase samples |

## Relating the code to the paper

* For a finite grid, `windowNode` gives the values of Eq. (3) in note 10. The direct integral of projected vectors and its identification with these values are analytical. In `window_upper`, include a last grid node where the filter vanishes. In `window_lower`, use the prefix where it is one.
* In `quiet_area` the variables called half and full are the averages over the half and full intervals. The code proves the scalar inequality given the lower bound from integration. In `quiet_unpin` a factor 13 suffices using the endpoint estimate. On paper both endpoints vanish after subtracting the line, improving that factor to 7.
* In `upper_of_phase` use the sample at the floor of the absolute scaled time times the spectral width. Multiply each sample by the constant in Eq. (7) of note 10. The phase input includes the local lower estimate, a scalar upper estimate and the time-to-index cover. It is a sufficient hypothesis.

The discrete implications, including these hypotheses, are what the compiler verifies. The arguments about the general spectral measure, the Gibbs projections, restricted transfer, Fourier estimates and the deterministic spin-chain example are on paper. The full registered theorem has not been verified in the unrestricted case.

## Independent finite diagnostics

[The script](checks/windows.py) computes each rotated-window probability by integrating a step function of the actual projected vectors over all endpoint events. It compares this with a cosine sum formed by grouping gap differences to twelve decimals. It uses the average over all three cuts in four spins for a sensitive algebraic test. This is a small-instance diagnostic. The script also tests the positive sampling kernel, illustrates a short pulse, and compares a block spectral estimate for short Rudin–Shapiro signs to the all-positive long-shell test. The sampled pulse uses a finite grid. The proof in the manuscript uses a positive trigonometric kernel.
