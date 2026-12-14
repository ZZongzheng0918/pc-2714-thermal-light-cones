# PC-2714 · Lean supplement

Zongzheng Zhang · Tsinghua University · 14 December 2026

[Proof guide](ProofNotes.md) · [中文说明](README.zh-CN.md) · [Axiom audit](records/lean.txt) · [Finite checks](records/examples.txt) · [Issue #935](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

This supplement checks 192 named theorems in Lean 4.35.0 with Mathlib v4.35.0. The registered linear-window problem remains open in this formalization. See the [development record](../trace/lean.md) for scope and limitations.

| Result | Where to read it |
|---|---|
| A polynomial window for arbitrary allowed interactions at fixed tolerance | [power_window](src/Power.lean.inc) and [thermal_mesh](src/Mesh.lean.inc) |
| Uniform locality for cut generators integrated against a fixed integrable kernel | [averaged_locality](src/Average.lean.inc) |
| Exact modular filter and output identity | [smear_pass](src/Gaussian.lean.inc) and [chart_kill](src/Probe.lean.inc) |
| Linear window above 5/2 conditional on the explicit AffineInput | [upper_of_affine](src/Affine.lean.inc), [AffineFlow](src/FlowBounds.lean.inc) and [UnitStep](src/Reduction.lean.inc) |
| Linear windows under additional interaction structure | [Commuting](src/Commuting.lean.inc), [Nearest](src/Nearest.lean.inc), [Hub](src/Hub.lean.inc) |

## Replay

The task definitions must be obtained by an authorized user from the official PC-2714 package. The assembler checks the SHA-256 of that revision, takes only the definitions preceding the target theorem, appends the source fragments in the order listed in [assemble.py](assemble.py), and generates an axiom query for each theorem. The combined file stays in the ignored `tmp/` folder. Keep it in the authorized environment.

With Python 3 and a working Lean 4.35.0 environment containing Mathlib v4.35.0, run from a matching Lake project using absolute paths.

```sh
lake env python -I -B /path/to/formal/assemble.py /path/to/Challenge.lean --check
python -I -B /path/to/formal/assemble.py /path/to/Challenge.lean --record
python -I -B /path/to/formal/examples.py
```

- `--check` runs Lean and checks the output against the named declarations. The recorded run used only `propext`, `Classical.choice` and `Quot.sound`.
- `--record` compares the generated input hash and the declaration list with the saved audit. It does not execute Lean.
- The NumPy examples include a reversed-phase control for the Gaussian identity. Their small sizes cannot establish a volume-uniform theorem.

No restricted task file or assembled input is included. The official full-solution checker is separate. OpenAI Codex assisted with proof development, implementation, checks and writing.
