# PC-2714 · A self-adjoint correction for thermal currents

[Research note 48, PDF](output/pdf/corrector-v48.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Lean supplement](formal/Pair48.lean) · [Compilation record](formal/Pair48.lean.log)

**Partial analytical result.** We consider the finite open Ising chain with every bond equal to $J_0/r^{5/2}$, fixed $J_0>0$, fixed uniform transverse field $h>0$ and fixed inverse temperature $\beta>0$. The uniform linear propagation window is still open. The analysis builds on the estimates cited from earlier notes and needs independent mathematical review.

## Main findings

1. Equations (8)–(14) replace two endpoint reconstructions with one representation using any combination of times during the step. The new estimate is on a signed mean. Equation (39) leaves two boundary terms and costs $O(a/N)$ after averaging over $N$ steps. Equation (42) gives a separate sufficient condition using lower position exits.
2. Lemma 8 orders columns of a perturbed Gram matrix. Its proof controls interactions of different support lengths without charging every column for the longest one. If a fixed-speed window fails at velocities $v$ tending to infinity, Corollary 9 gives simultaneous weak measurements on a retained input and its corrected output. Equation (51) bounds their summed squared magnetic responses by $C_{P,\epsilon} v^{-2+\epsilon}$ at dyadic widths between $T/v^P$ and $T$. Here $P$ and $\epsilon$ are fixed and positive. The two vectors may change from step to step.
3. Sections 12 and 13 use a stationary correction at a larger cutoff $b=a^2$. A compact spectral filter needs long time shifts. Ordering the columns by their right ends permits these shifts with different costs. Equations (57)–(59) require overlap of the physical orbit with positive spectral subspaces of small frequency spread and weak magnetic response. This separate result has the squared response bound $O(v^{-2+2\theta+\epsilon})$ for time resolution $Q=v^\theta$, $0<\theta<1/2$.
4. Section 14 uses conjugation in the spin basis to pair the signs at each frequency. Exact degeneracies cancel in (60). Theorem 13 and (65) select one shell of nonzero differences. Writing $\tau=NT$, that shell has $2^k\le\tau|\lambda-\mu|\le4\cdot2^k$ with $c\le2^k\le C(a/v)^2$. The same shell contributes at least $cv2^{-|k|/2}$ to the uncorrected physical displacement per unit time. Here $a=C_0(1+\log(2+T))^\kappa$ for a fixed $0<\kappa\le1/2$. The balanced step is (5).

The key unresolved estimate is (64). The bound (62) decays geometrically over the difference shells but its integral over the threshold can still cost $O(b)$. Weak magnetic measurements do not by themselves control the required signed overlap. A single packet can contain a large boundary contribution.

## Reproduction

In this directory run `python -I -B reproduce.py` with NumPy and SciPy. It checks 23 file digests, audits the recorded Lean compilation and recomputes the 12 tables. Use `--lean` with Lean 4.35.0 and the matching Mathlib on the search path for a fresh compilation. Use `--tex` to run pdfLaTeX three times under `tmp/rebuild`. The 32 auxiliary Lean statements cover finite identities and scalar estimates. The analytical bounds and the registered task have no complete Lean proof here.

| Table | Cases | Scope |
|---|---:|---|
| [Polar factorization](records/price.csv) | 144 | Indefinite matrices and exact trace price |
| [Hermitian extension](records/dilation.csv) | 96 | Regularization, including rank deficiency |
| [Shared boundaries](records/boundary.csv) | 32 | Three and four spins, both signs, arbitrary corrections |
| [Two anchors](records/coupled.csv) | 18 | Three spins and one common position label |
| [Spatial cells](records/cells.csv) | 24 | Shared weights on two spins and synthetic matrices |
| [Repeated emission](records/emission.csv) | 29 | Finite rotation with a signed burst |
| [Endpoint contrast](records/contrast.csv) | 48 | Alternating observations and signed telescope |
| [Relative residual](records/prox.csv) | 120 | Coordinate model with known dual norm |
| [Ordered columns](records/ordered.csv) | 108 | Deletion and orthogonality at several prices |
| [Right endpoints](records/interval.csv) | 36 | Overlapping intervals with different radii |
| [Frequency integration](records/spectral.csv) | 36 | Compact cosine window and an explicit autocorrelation |
| [Reversal](records/odd.csv) | 60 | Pairing and signed shells in finite matrices |

[Verification code](checks/verify.py) · [Spin orbits](checks/orbit.py) · [Gibbs transport](checks/gibbs.py) · [Utilities](checks/base.py)

The 751 finite cases test selected algebra and small matrices. The spin parameters in the tests are $h=0.64$, $J_0=1$ and $\beta=0.73$. The extension experiment chooses an explicit factor to test the identities. It does not optimize the factor norm. The cell experiment uses a small exit threshold to activate the weights. The spectral quadrature uses a cosine on its compact interval. Section 12 needs a smooth function for rapid Fourier decay. The reversal experiment checks the finite identity with the unfiltered raw displacement, including a two-spin generator and synthetic degeneracies. These checks cannot certify the asymptotic estimates.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
