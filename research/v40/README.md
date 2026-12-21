# Nearly complete transfer from excess thermal motion

Research note 40 · PC-2714 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/translation-v40.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex)

**Partial analytical result.** This is an inverse theorem for the positive integral in [note 39, equation (45)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/cc8a4dde5fb7b35d13c961bd91660be242c5f21a/research/v39/output/pdf/common-current-v39.pdf). The endpoint at $\alpha=5/2$ remains open, as does the full registered problem including $2<\alpha<5/2$. The arguments here and their inputs from earlier papers require independent review.

## What failure of the integral bound would imply

On finite one-dimensional chains let $P_i$ be the orthogonal Gibbs projections onto dressed prefix spaces and $Q_i=1-P_i$. The evolution on matrices is $U_t=\exp(it\mathcal H)$ with either time sign in the generator. For unit vectors $Z$ in the original thermal and spectral class the target is

$$
\mathcal I(Z)=\int_{r^{5/24}/2}^{2r^{5/8}}\sum_i
     \|[U_u,P_i]Z\|_2^2\,\frac{du}{u^2}\le C\log r .
$$

Suppose $\mathcal I(Z)/\log r$ diverges. Equation (29) first forces a large signed velocity on a wider band. Varying the input gives a single velocity $v\to\infty$ on a long interval of time scales. All conclusions below use the same chains, with a possible reversal of time. The selected vectors can differ from the original packet.

* **Theorems 1 and 7.** A localized prefix input follows a moving interval of width $o(t)$ over all $|s|\le t$. At common cuts a growing subspace of inputs is transmitted with norm tending to one, uniformly over its unit sphere. This is a statement on Hilbert space of matrices. Isolated spectator spins can duplicate singular values, so dimension alone is a limited test.
* **Theorem 8.** In a band of radius $1/t$ a different selected input has a limiting right-tail profile equal to the integral of a translated squared sinc function. For every fixed speed $w>0$, the increase from the old cut to the new cut at distance $\lceil wt\rceil$ tends to approximately $0.3096425$.
* **Theorem 9.** The current on fixed continuous spectral tests converges to a rank-one form. Two triangular filters on a common parent give unit vectors $W_\pm$ in the disjoint bands $\omega\pm[1/4,1]/t$. Writing $J_j=i[Q_j,\mathcal H]$, we obtain

$$
\sup_{|j-i|\le wt}
\left|t\langle W_+,J_jW_-\rangle-\frac{9}{32\pi}\right|\longrightarrow 0 .
$$

It would suffice to show that for one fixed $w$ every admissible pair has at least one cut in the interval with real part after scaling at most $0.08$. This is the **open** estimate (51). No bound on the diagonal blocks is required. Equation (52) controls the thermal cost of later projections on these inputs. In the saturated transverse-field example this excludes the specified magnetic scores on a range of scales. The smaller scales remain an issue. The unconditional positive-exponent loss in note 39, equation (47), is unchanged.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python, NumPy and SciPy. This checks the manifest, audits recorded Lean names and runs three numerical scripts. Add `--tex` for a three-pass pdfLaTeX build in `tmp/rebuild`. Use `--challenge PATH_TO_CHALLENGE` with an authorized copy of the task file to regenerate the Lean source and `--lean` as well to compile with Lean 4.35.0 and the matching Mathlib environment. The repository shares the formal sources among notes. The standalone archive includes them.

| Record | Cases | Main check |
|---|---:|---|
| [Thermal chains](records/physics.csv) | 96 | Gibbs projections, spatial phase and current identities |
| [Perturbed flags](records/flags.csv) | 120 | Defects from nonnested projections |
| [Variational selection](records/selection.csv) | 96 | Rayleigh quotient and residual inequality |
| [Integrated evolution](records/duhamel.csv) | 96 | Signed times and the high-frequency boundary term |
| [Shifted Parseval](records/parseval.csv) | 120 | Shift direction, clipped indices and window mass |
| [Translation](records/translation.csv) | 60 | Exactly translated support away from wraparound |
| [Transmitted span](records/transmitted.csv) | 80 | Gram bound and least transmission by singular values |
| [Limiting profile](records/profile.csv) | 72 | Sine integral, frequency kernel, derivative and boundary product |

[Physical models](checks/base.py) · [Phase identities](checks/verify.py) · [Velocity tests](checks/velocity.py) · [Shift and profile tests](checks/shift.py)

The 740 tests cover finite identities and model calculations. Only the first table uses spin chains. The 28 new Lean statements in `Drift40.lean.inc` cover auxiliary identities and inequalities. The shared supplement has 1111 named statements. Neither these tests nor the Lean supplement verify the limiting argument or the registered theorem.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
