# PC-2714 · Research note 23

**How much energy must leave an ordered sender?**  
Zongzheng Zhang · Tsinghua University

[Paper](output/pdf/return-channels-v23.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Note 22](../v22/output/pdf/energy-detectors-v22.pdf) · [Discussion](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

This is a **partial solution**. The primary model is the open one-dimensional Ising chain with positive couplings $J/r^{5/2}$ at every separation, uniform transverse field $h>0$ and fixed inverse temperature $\beta>0$. The registered PC-2714 statement covers more general interactions. The physical linear light cone is still open even for the full set of inputs in this model.

## The two input regimes

Write $T=2^j$, $n=1+j$, $g=n(1+\log n)^2$ and $\mu=T/g^3$. Schedules may have total duration proportional to $T$. Note 22, Eq. (48), uses a receiver contraction decreasing energy by at least $\Delta=c_0\mu$ and the actual inverse evolution.

* For a pure sender prepared within $d$ of its maximum energy in a window of width at most one, the successful return restricted to sender energy at least $\lambda-d$ has superpolynomially small norm. The estimate sums over all outgoing directions in that sector. For $0<h\le J/4$ use $d=\kappa\mu/(1+\log n)$ with small fixed $\kappa$. For any fixed $h>0$ one may use $d=T/n^{150}$. An appreciable success would require actual sender energy loss. The low-energy part is uncontrolled in general.
* For a sender with inverse temperature $\beta-\zeta$ near the bath's $\beta$, an exponential moment bounds both tails of the actual sender energy change and the total detector success. The latter is exponentially small in $\mu$ for $|\zeta|\le c\sqrt{\mu/T}$. A separate local form only requires a bound on the terminal marginal of the last $O(T^2/\mu)$ spins. The bulk may purify that marginal. Neither result assumes a bound on sender length.
* The second-moment test with signs retained holds for projected paths with the indicated input budget. One would need to prove it on every required surviving path to remove the remaining critical loss. A one-site thermal input at the root alone does not establish the needed hypothesis at smaller scales.

## Proof map

| Result | Where to read | Role |
| --- | --- | --- |
| Theorem 1 | Sections 1–4 and 10–11 | A necessary sender loss on both a forward joint measurement and a return |
| Theorems 3 and 4 | Sections 5–8 | Near-top state counts from partial energy sums or a two-copy Ising cylinder |
| Theorem 6 | Section 9 | Entanglement of two regions moving apart under power-law interactions with exponent $2+u$, $0<u<1$ |
| Theorems 9–12 | Sections 12–15 | Signed magnetization, an unconditioned reset, and integrated loss criteria |
| Theorem 13, Eqs. (66)–(67) | Sections 16–19 | Two-time energy statistics from a slowly varying inverse temperature, an extensive pressure bound and a quadratic current estimate |
| Theorems 16–17, Eqs. (77)–(81) | Sections 20–21 | Signed paths and a localized detector estimate with a moving cut |
| Proposition 18 | Section 22 | One exceptional projection for a continuum of temperatures and schedules |
| Theorem 19, Eq. (83) | Section 23 | Actual energy-change tails from a terminal marginal bound after the initial energy measurement |
| Finite checks | Section 24 | Direct and conditional returns, an example of a loose probability bound and remaining limitations |

The note uses the projection and propagation constructions in the earlier PDFs in this repository, particularly notes 14, 15, 19, 21 and 22. The computations do not determine the constants in the asymptotic statements.

## Reproduce

Use Python 3.11 or newer with NumPy and SciPy supporting cumulative_simpson. Run from this directory with assertions enabled.

```text
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric
python -I -B reproduce.py --challenge /path/to/Challenge.lean --lean
python -I -B reproduce.py --tex --skip-numeric
```

The default run verifies the manifest and recorded Lean dependencies, runs finite tests, verifies the integer certificate and checks every data grid including selected Hamiltonian replays. The Lean option requires a separately authorized local task source, Lean 4.35.0 and matching Mathlib on LEAN_PATH. The TeX option needs pdflatex. The combined Lean input and the original task files are omitted.

The Linux and Windows builds gave matching theorem dependencies for 670 auxiliary declarations, including 46 added in this release. The analytic arguments in this note have not all been formalized. This is not a successful run of the official full-solution checker.

### Full data generation

Use new paths for the CSVs and an existing empty directory for the replica output. Full runs can take significant time and memory, especially the dense diagonalizations through 14 sites. The default checks reuse large tables.

```text
python -I -B checks/channels.py new-channels.csv 8 14
python -I -B checks/current.py new-current.csv 8 13 .113
python -I -B checks/current.py new-positive.csv 8 13 .251
python -I -B checks/reset.py new-reset.csv 8 12
python -I -B checks/profile.py new-profile.csv
python -I -B checks/levels.py new-levels.csv 3 14
python -I -B checks/replica.py /path/to/empty-directory
python -I -B checks/kyfan.py
```

| File in records | Rows | Meaning |
| --- | ---: | --- |
| channels.csv | 1,260 | Six-site detector. Two inputs for each parameter set, a time-12 optimized parity window and the highest state. Loss signs use input minus output. The high and low columns are conditional probabilities within the indicated total-loss tail. |
| current.csv | 378 | Four-site detector at tolerance .113, including a zero-decrease control at $h=1$. |
| positive.csv | 378 | Same grid with tolerance .251 and strictly positive decreases. D1, D01 and D001 are squared directed responses for three bandwidths. |
| reset.csv | 315 | Unmeasured thermal replacement and reversal. Low and high refer to a split below the two highest sender levels. Joint probabilities are unnormalized. |
| profile.csv | 160 | Temperature gradients, current pressure, weighted derivatives and the two-time generating function. |
| levels.csv | 120 | Spectral sums in open and cyclic chains. |
| replica.csv | 125 | Direct and enumerated probabilities for the two-copy cylinder. |
| columns.csv | 28 | Finite similarity transform and column margins. |
| orbit17.csv | 7,712 | Integer vectors on translation orbits. The verifier uses rational bounds on the full 17-spin space. |

Floating point data are diagnostics. The integer certificate only disproves extension of the stated coefficient $5/8$ to $h=J$ in the cyclic comparison. It does not disprove a uniform light cone. The density and derivative checks in profile.py include a noncommuting conjugation remainder and an independent matrix representation of the current. Sixteen further short-piece checks compare the tilted evolution correction and the cost of dropping a prefix. In addition, pinching.py starts with 72 entangled pure senders. Each terminal pair is exactly thermal before a sender energy measurement. The script computes the new domination coefficient after pinching and compares the two-time weights with the tilted amplitude. The smaller finite sizes do not test the large-$T$ asymptotic regime.

## Attribution

OpenAI Codex assisted with research, mathematical writing, numerical experiments and auxiliary Lean proofs. This package is provided for independent review.
