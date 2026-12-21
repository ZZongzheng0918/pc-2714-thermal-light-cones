# A square sum for thermal cut currents

Research note 41 · PC-2714 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/receiver-v41.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex)

**Partial analytical result.** At $\alpha=5/2$ we obtain a fixed-tolerance linear propagation window and the test of [note 40, equation (51)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/e168ad7c59521595060740281bce2ea9d5ecb49c/research/v40/output/pdf/translation-v40.pdf) under a coefficient condition. The unrestricted endpoint and the full registered problem remain open. The receiver estimates and the earlier analytical inputs need independent review.

## Result and examples

Write the interactions in fixed Hermitian site bases of contractions. For dyadic width $d$ and cut $a$ use the largest value over label pairs of

$$
 b_d(a)=d\sup_{|z_i|\le1}\left(\sum_{y>a+d}\left|\sum_{i\le a} c_{iy}z_i\right|^2\right)^{1/2}.
$$

On $n$ consecutive cuts set $A_I=\sum_{j\in I}(1-P_j)$ with the orthogonal Gibbs projections of the paper. Theorem 1 bounds its unit-time displacement on the Hilbert space of matrices by a constant times one plus the square root of $\sum_{d\le n}\sup_a b_d(a)^2$. **Proposition 8** strengthens this to

$$
 \sup_{|s|\le1}\|U_s^* A_I U_s-A_I\|
 \ \le\ C(1+K_n),\qquad
 K_n^2=\sup_z\sum_{d\le n}\sup_{|a-z|\le d} b_d(a)^2 .
$$

All width sums are dyadic. Constants may depend on the fixed positive temperature, site dimension and interaction bounds. Use the reflected coefficients too for a two-direction statement. If $K_n$ is uniformly bounded, Theorem 2 gives, for every $c>0$, a fixed $w$ such that every interval of $2\lfloor wt\rfloor+1$ cuts contains at least one $j$ with

$$
 t\,\mathrm{Re}\langle W_+, i[1-P_j,\mathcal H]W_-\rangle\le c .
$$

Here $t\ge1$ and the unit inputs lie in a common band of radius $1/t$. This covers the disjoint bands in note 40 with $c=0.08$, without a thermal restriction on the inputs. The physical window follows directly by summing displacements and using the entry and exit estimates of notes 4 and 15. Speed may depend on tolerance.

* A logarithmic improvement of the $r^{-5/2}$ envelope by $(1+\log r)^{-\gamma}$ suffices for $\gamma>1/2$.
* The distance-dependent signs of Section 9 allow every magnitude to equal $J_0 r^{-5/2}$ in a uniform nonzero transverse field. For $1/2<\gamma\le1$ the separate strengths have a divergent sum and a convergent square sum.
* Strong positive blocks can occur at every scale, with $\sup_a b_d(a)$ bounded away from zero for each completed scale. Section 9 gives one family with full magnitudes and varying signs and another with positive couplings everywhere and smaller background magnitudes.

## What remains for the uniform positive model

On a long interval the same cut can be strong at every scale. Theorem 9 shows how a violation of the $0.08$ bound over increasingly long multiples $w$ of time forces a sum of order at least $w^2$ in (32). Only dyadic widths through the thermal cost $D_*$ matter. For the saturated transverse-field Ising chain the scores in (33) can be tested by a **single** tree, terminal branch and common measurement of the spins on one side. The required upper bound on this sum is open. Formula (24) preserves the signs of the leading contributions for a different approach. A commuting example forces square-root logarithmic growth on unrestricted matrices. It gives no example of an accelerated physical signal.

## Reproduction

Run `python -I -B reproduce.py` with Python, NumPy and SciPy. It checks digests, audits the recorded theorem list and regenerates the numerical values. Add `--tex` for a three-pass pdfLaTeX build in `tmp/rebuild`. Add `--challenge PATH_TO_CHALLENGE` for source assembly from an authorized task file and `--lean` to compile with Lean 4.35.0 and matching Mathlib. The repository shares formal sources across notes. The standalone bundle includes them.

| Record | Rows | What the calculation checks |
|---|---:|---|
| [Paths](records/paths.csv) | 96 | Two Gibbs transports and the defect of inclusion |
| [Variation](records/variation.csv) | 96 | Centered derivative, cut correction and cancellation of an isolated right field |
| [Bands](records/bands.csv) | 96 | Singular vectors maximizing the summed cross current and two finite-step error estimates |
| [Tree](records/tree.csv) | 96 | Mixed signed displacement, nonnested refinement and second moments |
| [Receivers](records/receivers.csv) | 44 | Tracial diagonal Pauli model of the shared analysis map |
| [Shells](records/shells.csv) | 44 | Finite Fourier samples and an aligned sender |
| [Blocks](records/blocks.csv) | 10 | Worst locations versus a common location on the positive block component |
| [Diagonal](records/diagonal.csv) | 30 | Tail probabilities and integrated drift in the commuting example |

[Spin models](checks/base.py) · [Gibbs and frequency tests](checks/physical.py) · [Projection tests](checks/tree.py) · [Coefficient and diagonal tests](checks/shells.py)

The first three tables use chains of three or four sites. Some short intervals exceed $0.08$ at every cut. There is no guarantee that they satisfy the length requirement of Theorem 2. The 512 rows test finite identities, normalizations and examples. They cannot establish uniform bounds. The 21 additions in `Receiver41.lean.inc` bring the shared supplement to 1132 named auxiliary theorems. It does not formalize the receiver estimates or the registered theorem.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
