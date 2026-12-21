# A variational test for magnetic spectral overlap

PC-2714 · Research note 43 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/overlap-v43.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Finite records](records)

**Partial analytical result.** We study the uniform chain with all Ising bonds equal to $+J_0 r^{-5/2}$ and fixed field $h>0$. This note revisits the signed branch commutator and the spectral overlap in [note 42, equations (40) and (42)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/41065fcff6a6c718fa1cc91e300914bc13ebe66b/research/v42/output/pdf/resonance-v42.pdf). The required decay for physical propagation remains open. The analytical proofs here and in the cited notes need independent review.

## The main distinction

One can maximize the response at every frequency separately or ask how much spectral weight one trajectory can collect. Let $\lambda$ be the symmetrized thermal spectrum of the zero-momentum magnetic fluctuation, taken in the thermodynamic limit. For a spatially translation invariant state $\rho$, allow its magnetization to vary in time and take its Gaussian Fourier average $a_T(\rho,\nu)$.

$$
K(T)=\max_\rho \int |a_T(\rho,\nu)|^2\,d\lambda(\nu),\qquad
\mathcal B=\sum_{J=1,2,4,\ldots}\sqrt{J K(2^{\epsilon J})}.
$$

* **Upper bound.** Theorem 1 gives a linear window at fixed tolerance if $\mathcal B$ is finite. The criterion is implied by the older overlap estimate. Section 5 expresses the signed score through two magnetization trajectories on one posterior outcome. At zero frequency their difference is the only contribution.
* **Converse for the branch test.** For every fixed finite averaging time, finiteness of $\mathcal B$ is necessary for a uniform bound on (8) over all global unitary conjugates of one spin. This remains true under fixed energy and imaginary-time bounds (32) and with only the heavy frequencies and widths through $\log(2+n)$. Sections 6–9 place multiple scales into one input. The chain length can depend on the averaging time. The conjugating unitary can involve distant intervals. The converse gives no lower bound on propagation from an initially local spin.
* **Weak fields.** For $0<h<J_0$, Theorem 9 gives a nonzero lower bound on the norm of the Gaussian-filtered spin mean near zero. In that window, summability of the two bulk tests is equivalent to (38). This statement uses an ordered state from the top of the Hamiltonian. It does not determine the low-frequency mass of the positive-temperature fluctuation spectrum.
* **Two spectra.** Equation (35) compares $K$ with a positive, finite-time overlap of two spectral measures. Theorem 8 determines its limiting obstruction in terms of common atoms. A zero limit alone gives no summability rate.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python, NumPy and SciPy. It checks the manifest, audits theorem names and runs the finite checks. Add `--tex` to rebuild the paper with pdfLaTeX. Use `--challenge PATH_TO_CHALLENGE` with an authorized local challenge file to reconstruct the Lean source. Add `--lean` to recompile with Lean 4.35.0 and matching Mathlib. The repository shares the formal sources between notes. The standalone archive includes them.

| Table | Cases | Subject |
|---|---:|---|
| [Polar decomposition](records/polar.csv) | 52 | Geometric edge modes through 96 sites |
| [Order](records/order.csv) | 28 | Direct diagonalization through eight sites, first energy moment |
| [Windows](records/windows.csv) | 240 | Filtered mean and top-state bound |
| [Signs](records/signs.csv) | 288 | Detailed balance and the two components in (18) |
| [Two spectra](records/double.csv) | 128 | Direct quadrature for finite trigonometric signals |
| [Posterior](records/posterior.csv) | 20 | Two noncommuting Gaussian measurements and dephasing |
| [Dressing](records/dressing.csv) | 36 | Transport equation and the relative operator |
| [Band](records/band.csv) | 64 | Energy projection and the two thermal squares |
| [Spreading](records/spreading.csv) | 30 | Independent signs and singular-value truncation |
| [Conjugation](records/conjugation.csv) | 40 | Pauli sign, central difference and thermal norm |

[Spin routines](checks/base.py) · [Order tests](checks/order.py) · [Overlap tests](checks/overlap.py) · [Packet tests](checks/packets.py)

The 926 cases check selected finite identities and estimates. They cannot establish the required limits or the full converse. The 15 additional Lean statements in `Overlap43.lean.inc` bring the shared supplement to 1165 auxiliary theorems. The main analytical theorems and the registered problem remain outside the formal proof.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
