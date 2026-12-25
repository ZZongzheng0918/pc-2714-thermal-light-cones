# PC-2714 · Ordered currents in thermal spin chains

Research note 76 · Zongzheng Zhang, Tsinghua University

[PDF](output/pdf/velocity-v76.pdf) · [LaTeX](src/main.tex) · [中文导读](ProofGuide.md) · [Audit](Audit.md) · [Public note 75](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/911efe8754e155f81dde03efffc179c030d40aaf/research/v75)

**Partial analytical result.** The endpoint and the general registered problem remain open. This note considers a uniform positive transverse field and two-body couplings equal to a positive multiple of distance to the power −5/2.

## What is proved here

* Under the fast-sequence hypothesis (2), Theorem 3 and Corollary 4 identify one block of actual Gibbs cuts and one interval of positive rates. The packets are constructed from the same spin. The original orbit is averaged over a compact time window.
* Theorems 6 and 7 keep signed currents. The second statement uses a separated frequency family, time integration, and a bound on the sum of the spatial deficits for arbitrary complex superpositions.
* Theorem 10 allows the earlier time to depend on the position group and the grid. Theorem 11 gives a joint row and column budget for all selected frequencies and a lower bound after deleting receiver directions. The deletion number can be zero.
* Theorems 8 and 14 apply without the fast-sequence assumption. They exclude coherent combinations of single Majorana strings as the sole source of the required divergent power. Equation (61) identifies the uncontrolled part of the spin orbit.
* Proposition 15 constructs persistent rapid cut motion in a different spin Hamiltonian with many-site terms. It tests which assumptions are needed.

## Reproduce

With Python 3.10 or newer and NumPy, run `python -I -B reproduce.py` from this directory. The script checks 18 file hashes, audits the recorded Lean dependencies and recomputes all eight CSV tables. Use Python without optimization.

* `--lean` recompiles [Pair76.lean](formal/Pair76.lean) using Lean 4.35.0 and compatible Mathlib on the search path.
* `--skip-numeric` skips replaying the CSVs.
* `--tex` uses pdfLaTeX in a separate build directory. The included PDF uses offline Tectonic.

The 41 Lean results cover auxiliary algebra. There is no end-to-end formalization of the analytic proofs. The 80,000 CSV rows include repeated time samples and optimization steps on the same small systems. No network access is required.
