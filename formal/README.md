# PC-2714 · Lean supplement

Zongzheng Zhang · Tsinghua University · 21 December 2026

[Proof guide](ProofNotes.md) · [中文说明](README.zh-CN.md) · [Axiom audit](records/lean.txt) · [Finite checks](records/examples.txt) · [Transport checks](records/transport.txt) · [Issue #935](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

This supplement checks 1182 named theorems in Lean 4.35.0 with Mathlib v4.35.0. The registered linear-window problem remains open in this formalization. See the [development record](../trace/lean.md) for scope and limitations.

See the [17 additions for note 44](src/Return44.lean.inc), [15 additions for note 43](src/Overlap43.lean.inc), [18 additions for note 42](src/Resonance42.lean.inc), [21 additions for note 41](src/Receiver41.lean.inc), [28 additions for note 40](src/Drift40.lean.inc), [27 additions for note 39](src/Packet39.lean.inc), [27 additions for note 38](src/Current38.lean.inc), [29 additions for note 37](src/Selection37.lean.inc), [36 additions for note 36](src/Cascade36.lean.inc), [36 additions for note 35](src/Buffer35.lean.inc), [28 additions for note 34](src/Swap34.lean.inc), [29 additions for note 33](src/Windows33.lean.inc), [27 additions for note 32](src/Sender32.lean.inc), [24 additions for note 31](src/Delay31.lean.inc), [24 additions for note 30](src/Clip30.lean.inc), [30 additions for note 29](src/Filter29.lean.inc), [20 additions for note 28](src/Flow28.lean.inc), [24 additions for note 27](src/Shell27.lean.inc), [14 additions for note 26](src/Work26.lean.inc), [8 additions for note 25](src/Detection25.lean.inc), [30 additions for note 24](src/History24.lean.inc), [46 additions for note 23](../research/v23/ProofGuide.md), [19 additions for note 22](src/Detector22.lean.inc), [27 additions for note 21](../research/v21/ProofGuide.md), [36 additions for note 20](../research/v20/ProofGuide.md), [28 additions for note 19](../research/v19/ProofGuide.md), [24 additions for note 18](../research/v18/ProofGuide.md), [25 additions for note 17](../research/v17/ProofGuide.md), [35 additions for note 16](../research/v16/ProofGuide.md), [27 additions for note 15](../research/v15/ProofGuide.md), [16 additions for note 14](../research/v14/ProofGuide.md), [17 additions for note 13](../research/v13/ProofGuide.md), [9 additions for note 12](../research/v12/ProofGuide.md), [12 additions for note 11](../research/v11/ProofGuide.md), [17 additions for note 10](../research/v10/ProofGuide.md), [26 additions for note 9](../research/v9/ProofGuide.md), [28 theorems for note 8](../research/v8/ProofGuide.md) and [21 earlier additions for note 7](../research/v7/ProofGuide.md) for the hypotheses and scope.

| Result | Where to read it |
|---|---|
| Variation and sampled upper bounds | [Nodes](src/Nodes.lean.inc), [Band](src/Band.lean.inc) and [Phase](src/Phase.lean.inc) |
| Cumulative tails and weighted squares | [Tails](src/Tails.lean.inc), [TailBound](src/TailBound.lean.inc) and [Grid](src/Grid.lean.inc) |
| Upper covers and removal of an affine trend | [Cover](src/Cover.lean.inc) and [Detrend](src/Detrend.lean.inc) |
| Oriented current and conditional pairing bound | [Net](src/Net.lean.inc) and [Balance](src/Balance.lean.inc) |
| Discrete extrapolation with unit phases | [Extrapolate](src/Extrapolate.lean.inc), [Annihilator](src/Annihilator.lean.inc) and [Cosine](src/Cosine.lean.inc) |
| Single-site velocity and complementary cut probabilities | [Orbit](src/Orbit.lean.inc) |
| Splitting and two-radius estimates | [Strip](src/Strip.lean.inc) and [Window](src/Window.lean.inc) |
| A sufficient tree estimate for a uniform current | [FluxTree](src/FluxTree.lean.inc) |
| A polynomial window for arbitrary allowed interactions at fixed tolerance | [power_window](src/Power.lean.inc) and [thermal_mesh](src/Mesh.lean.inc) |
| Uniform locality for cut generators integrated against a fixed integrable kernel | [averaged_locality](src/Average.lean.inc) |
| Exact modular filter and output identity | [smear_pass](src/Gaussian.lean.inc) and [chart_kill](src/Probe.lean.inc) |
| Universal Gibbs filter, exact norm and both transport equations | [bath_filter](src/Kernel.lean.inc), [affine_exists](src/Transport.lean.inc), [common_flow and flow_budget](src/Gibbs.lean.inc) |
| Linear window conditional on a short-time estimate of exponent $s>1$ | [upper_of_step](src/Step.lean.inc) and [upper_of_average](src/TimeAverage.lean.inc) |
| Alternative linear-window criterion for one-site trajectories only | [upper_of_drift](src/Drift.lean.inc) and [upper_of_current](src/Current.lean.inc) |
| Linear windows under additional interaction structure | [Commuting](src/Commuting.lean.inc), [Nearest](src/Nearest.lean.inc), [Hub](src/Hub.lean.inc) |

The Gibbs transport is proved for every positive inverse temperature. Both linear-window routes require additional estimates. The short-time test takes a supremum over the dressed subspace, while the single-site criterion concerns only physical trajectories. See [the proof guide](ProofNotes.md) for precise statements and the polarized-block obstruction.

## Replay

The task definitions must be obtained by an authorized user from the official PC-2714 package. The assembler checks the SHA-256 of that revision, takes only the definitions preceding the target theorem, appends the source fragments in the order listed in [assemble.py](assemble.py), and generates an axiom query for each theorem. The combined file stays in the ignored `tmp/` folder. Keep it in the authorized environment.

With Python 3 and a working Lean 4.35.0 environment containing Mathlib v4.35.0, run from a matching Lake project using absolute paths.

```sh
lake env python -I -B /path/to/formal/assemble.py /path/to/Challenge.lean --check
python -I -B /path/to/formal/assemble.py /path/to/Challenge.lean --record
python -I -B /path/to/formal/examples.py
python -I -B /path/to/formal/transport_checks.py
```

- `--check` runs Lean and checks the output against the named declarations. The recorded run used only `propext`, `Classical.choice` and `Quot.sound`.
- `--record` compares the generated input hash and the declaration list with the saved audit. It does not execute Lean.
- The NumPy examples include a reversed-phase control for the Gaussian identity. The transport checks cover a degenerate spectrum, the polarized-sector example and finite differences of the signed score. Their small sizes cannot establish a volume-uniform theorem.

No restricted task file or assembled input is included. The official full-solution checker is separate. OpenAI Codex assisted with proof development, implementation, checks and writing.
