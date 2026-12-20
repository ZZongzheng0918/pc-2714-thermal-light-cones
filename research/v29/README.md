# PC-2714 · Thermal propagation from filtered entropy gains

Zongzheng Zhang · Tsinghua University · Research note 29 · 20 December 2026

[Paper](output/pdf/filtered-transport-v29.pdf) · [中文证明导读](ProofGuide.md) · [TeX source](src/main.tex) · [Original partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

**Partial analytical result.** For the open Ising chain with fixed $h,J,\beta>0$, every coupling $J/|i-j|^{5/2}$ and a uniform transverse field $h$, Theorem 6 (page 18) gives polynomial decay of the symmetrically Gibbs-weighted single-site commutator on

$$
 |t|\le c r/(1+\log\log(e+r))^\kappa,\qquad \kappa>3/5 .
$$

For example, $0.61$ is admissible. This improves the previous threshold $2/3$ without the tensor hypothesis. The constants are allowed to depend on the strictly chosen exponent. The endpoint and a fixed-speed bound are open. The registered problem covers more general Hamiltonians.

## How the argument fits together

The [previous paper](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/444b9ee8131307556ec37b21e01476476da118d5/research/v28/output/pdf/entropy-current-v28.pdf) provides the initial transport estimate and the finite-range and induction arguments.

* Sections 3–4 construct exterior reference states over a polynomial time interval. A broad filter acts on the input of the time-averaged correction. The comparison uses a unit of entropy gain in place of an instantaneous current.
* Sections 5–7 estimate the signed response to the omitted bonds, averaged over cuts in a common box. At fixed time two ensembles have the same mixed matrix. Their entropy differentials can differ. Equation (15) pays for freezing the endpoint logs. The narrow filter is used only in this estimate. Equation (24) replaces the use of Eq. (19) of note 28 in this setting.
* Sections 8–9 give the transport iteration, operator estimate and spectral consequences. The first iteration gives $\kappa>1-1/\sqrt7$. Only (34) uses the separate tensor approximation. The target positive exponent is one.
* Section 10 removes the square-root logarithm from the frequency comparison in Eq. (38) of note 28 on a newly selected family. The width parameter increases by a factor $(\log(2G))^\epsilon$ for arbitrary fixed $\epsilon>0$. Equation (39) concerns a compact average. The sharp pointwise question remains open.
* Sections 11–13 introduce two time intervals. Proposition 7 estimates a complex pairing for the differential of a moving filter, using probability masses before the filter to avoid division by small output weights. Equations (49) and (51) lead to the stronger iteration (52). Theorem 6 gives $\kappa>3/5$, improves the limiting tail powers to $3$ and $3/2$ respectively and raises the limiting signed current exponent to $2/3$.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python, NumPy and SciPy. Add `--tex` for a local build with pdfLaTeX. With authorized local access, `--challenge PATH` assembles the verification input and compares it with the recorded digest. Adding `--lean` invokes Lean 4.35.0 with Mathlib v4.35.0 on LEAN_PATH. The repository uses the shared formal directory. The standalone archive contains its own copy. Both exclude the restricted task and assembled Lean input.

| Data | Rows | Calculation |
| --- | ---: | --- |
| [modular.csv](records/modular.csv) | 48 | Even Gaussian multiplier, boundary defect and finite differences with two exterior qubits |
| [windows.csv](records/windows.csv) | 48 | Discrete cyclic translate and phase ensembles, nonlinear and frozen derivatives, paired cross matrices |
| [compact.csv](records/compact.csv) | 72 | Discrete frequency averages and the stretched time density |
| [powers.csv](records/powers.csv) | 28 | Power margins along a finite sequence of strict steps |

The script separately verifies 61 interpolation identities and 28 steps of the stronger iteration with twelve margins each in exact rational arithmetic. A separate check of (51) uses 160-node quadrature and centered differences along both time directions with three interior spins and two exterior qubits. It tests the signs, interlocking endpoint terms and filter derivatives on a finite path with Gaussian filters. The finite checks do not establish the asymptotic estimates. The 30 additions in Filter29 bring the combined count to 796 named auxiliary theorems. The analytic estimates and operator induction require independent review. The registered theorem remains unproved. OpenAI Codex assisted with derivations, implementation and checks.
