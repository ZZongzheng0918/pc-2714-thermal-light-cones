# Thermal displacement from two projection trees

PC-2714 · Research note 38 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/two-trees-v38.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex)

## Result and limits

At the critical exponent $\alpha=5/2$, the paper gives a new representation of the change in a thermal cut score. For each translation of the grid, two balanced projection trees start from the true orbit at the two ends of a time step. Each oriented matching uses paired mass at most one. Replacing each leaf effect by two ordered projection tests costs a controlled error in the norm of the whole array. The cuts can be nonnested.

Equation (11) groups all signed matrix elements by dyadic separation. With the earlier crossing estimate, Theorem 1 leaves only one translation-averaged adjacent current, multiplied by $K$ of order $(1+\log\log(e+r))^\kappa$ for any fixed $\kappa>0$. Theorems 3 and 4 restrict the surviving physical inputs. Theorems 5 and 6 give a second reduction to two nonzero frequency scales. Adding both time directions removes the contribution of exactly equal input frequencies, including degeneracies. The spectral argument is applied before any time-dependent deletion of pairs.

**Partial analytical result.** The one-sided $C/K$ estimate for the remaining average is open. A unitary exchange example in Section 10 saturates the matching bound and explains why the spatial factor cannot simply be dropped. This example does not implement the spin dynamics. Neither a fixed speed at the endpoint nor the full range of PC-2714 is proved here. The earlier analytical estimates and the new reductions require independent review.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python, NumPy and SciPy. The script checks the file manifest, audits the names against the recorded Lean output and runs both finite verification programs. The stored tables contain 528 cases.

| Table | Rows | What is compared |
| --- | ---: | --- |
| [Physical cuts](records/physics.csv) | 96 | Three- and four-site Gibbs projections, displacement, the contraction in both directions and its leaf effects |
| [Perturbed flags](records/flags.csv) | 100 | Independent rotations of a nested family, balanced trees and opposite test orders |
| [Signed matrices](records/bands.csv) | 140 | Translation averages, dyadic refinement and the last incomplete group |
| [Shifts](records/relay.csv) | 60 | Adjacent overlap, spatial displacement and cancellation under reversal |
| [Frequencies](records/frequency.csv) | 132 | Odd multipliers, common output, mismatch, degenerate spectra and 24 three-site cases |

[Spatial code](checks/verify.py) · [Gibbs transport](checks/base.py) · [Spectral code](checks/frequency.py)

The finite comparisons check algebra and conventions. They cannot certify a uniform bound in the chain length. Use `--tex` for a three-pass pdfLaTeX rebuild. To assemble the shared formal supplement, pass `--challenge PATH_TO_CHALLENGE` with an independently authorized task file. Add `--lean` to recompile with Lean 4.35.0 and matching Mathlib on the search path. The standalone archive includes the auxiliary Lean sources. In the repository they are shared across versions.

The supplement contains 1056 named auxiliary theorems, including 27 additions in `Current38.lean.inc` on the piecewise linear refinement, paired weights and finite displacement identities. The operator estimates and the official theorem have not been formalized. The official checker is separate.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and verification.
