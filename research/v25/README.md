# PC-2714 · Energy windows of fixed width and rare outcomes in a spin chain

Zongzheng Zhang · Tsinghua University · 20 December 2026

[Paper](output/pdf/energy-windows-v25.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Finite checks](checks/verify.py) · [Recorded tables](records)

**Research note 25 · Partial result.** The full linear thermal cone remains open. This note studies the homogeneous open chain with all Ising bonds present at power 5/2 and a fixed nonzero transverse field. The original [submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935) is closed. This supplement does not change the recorded result.

## What the paper establishes

- Theorem 4 gives inverse polynomial Gibbs mass in each window of a sufficiently large fixed width centered at a mean energy. The constants are uniform on compact positive inverse-temperature intervals. Equation (10) handles off-center windows by changing temperature.
- Theorem 5 bounds the difference between the conditional entropy deficit and the integral of optimal detection probabilities by a logarithmic term independent of memory dimension.
- Proposition 15 computes both extremal gaps in one bin without memory. The general logarithmic order in Theorem 5 is sharp even there.
- Theorems 1 and 12 use the witness from [note 24](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/5dc97c6100ab53e2121c561203278655aee86073/research/v24/output/pdf/moving-cuts-v24.pdf). Failure of the signed magnetic test would require a rare outcome with a large advantage over earlier measurements. Theorem 12 changes the state, restoring a somewhat wider energy window and an order bound on its derivative.
- Theorem 14 gives two alternatives. A four-propagator product must cost a large amount in ordinary projective norm even after approximation, or the product must have a significant upward energy transfer. Equation (46) relates the latter to a difference of physical currents. Both options still have to be excluded uniformly at linear time.

## Why total energy conservation leaves two possibilities

Two finite examples separate the two estimates for general energy-preserving unitaries. They do not assume the specific four-propagator structure in Eq. (39) and give no counterexample to the spin-chain claim. Give each side an even number $m$ of qubits with excitation number as its energy.

1. Transpose the basis vectors with every excitation on the left and every excitation on the right. Leave the other vectors fixed. The identity, two subtracted product projections and two product transitions give projective norm at most five. A rightward energy jump of $m$ has amplitude one.
2. In the sector with $m/2$ excitations on each side, send one product vector to a maximally entangled vector, complete to a unitary there and extend by the identity elsewhere. The right energy never changes. Each side of this sector has dimension $d=\binom{m}{m/2}$. An operator within operator-norm distance $\delta<1$ must have projective norm at least $(1-\delta)\sqrt d$. Its output on the selected input has overlap at least $1-\delta$ in modulus with the target. A product term contributes at most the product of the two operator norms divided by $\sqrt d$.

## Reproduction

With Python 3 and NumPy, run in this directory from the repository or the complete standalone archive.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --tex
```

The second command needs pdflatex on PATH. It creates a separate build under tmp/rebuild. The default command checks hashes, audits the shared Lean record and recalculates all five tables. The comparison uses absolute tolerance 2e-7 and relative tolerance 1e-7. Internal tests use the tighter tolerances specified in the script. Run without Python optimization so the assertions execute.

| Table | Rows | Check |
| --- | ---: | --- |
| [windows](records/windows.csv) | 100 | Drift, column sums, second moments, hitting bound and tilted probabilities |
| [memory](records/memory.csv) | 288 | Deficit derivative, tangent order and real projection constraints on 72 states at four thresholds |
| [rejection](records/rejection.csv) | 12 | A memory direction discarded by the compression |
| [dual](records/dual.csv) | 48 | Matching primal and dual matrices constructed from complementary subspaces |
| [echo](records/echo.csv) | 112 | Factorization, generator, a decomposition bound, separated spectral blocks and energy differences |

The script also checks 144 spectra directly by integrating the rank segments in Section 16. These checks do not generate additional table rows. The examples are finite diagnostics. The echo table fixes the left length at two and samples a grid of separated spectral corners. Its decomposition does not minimize the norm. No extrapolation or numerical value is used in a proof.

## Formal scope

The shared Lean 4.35.0 and Mathlib v4.35.0 audit covers 708 auxiliary declarations. The eight new statements in Detection25 concern the drift window, column counting, likelihood mass, the scalar tail bound, binary rounding, two gain implications and the amplitude margin. The spin dynamics, the analytical theorems and the full registered target are outside this audit.

For users with the authorized task package, the first command below compares the assembled file hash and the record. The second recompiles in a matching environment with Lean and Mathlib available.

```sh
python -I -B reproduce.py --skip-numeric --challenge /path/to/Challenge.lean
python -I -B reproduce.py --skip-numeric --challenge /path/to/Challenge.lean --lean
```

The original task package and assembled input are excluded. OpenAI Codex assisted with analysis, formalization, code, testing and writing. Text and data use CC BY 4.0. Code uses Apache-2.0.
