# PC-2714 · Entropy currents and thermal propagation at the inverse five-halves power

Zongzheng Zhang · Tsinghua University · Research note 28 · 20 December 2026

[Paper](output/pdf/entropy-current-v28.pdf) · [中文证明导读](ProofGuide.md) · [TeX](src/main.tex) · [Original partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

**Partial analytical results.** Consider the open transverse-field Ising chain with fixed $h,J,\beta>0$ and every bond equal to $J/|i-j|^{5/2}$. Theorem 1 gives a moving relative entropy estimate for arbitrary inputs with a passive memory. With the induction of notes 15, 18 and 24, it yields polynomial decay of the symmetrically Gibbs-weighted Hilbert–Schmidt commutator of single-site contractions throughout

$$
 |t|\le c r/(1+\log\log(e+r))^\kappa,\qquad \kappa>2/3 .
$$

For instance $\kappa=21/31$ improves on $3/4$ in this model. The estimates depend on the chosen exponent. A strictly linear time window and the registered general problem remain open.

## Reading the argument

* Equations (9), (10) and (16) combine the gradient of a finite-time gain, the joint magnetization tail of the discarded bonds and an exact derivative identity. The weighted gradient estimate leading to (19) uses the inverse box rotation to control both magnetic tails. Two exterior endpoints require a separate term. Spatial convolution then gives (4) and (5). In (5) the additive cost grows with the speed.
* For the witnesses to a failure of the signed magnetic test, (26) improves the cost from order $J_*^2$ to order $J_*^{1+\nu}$ for $2/3<\nu<1$. Here $J_*$ is a current. Section 10 uses (5) directly and requires no spectral or tensor assumption.
* For [note 27](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/45312c6d4628ddc2dbc3538b2b68bafb3b0688df/research/v27/output/pdf/pressure-shell-v27.pdf), Eq. (59), see (29)–(34). The sharp estimate depends on the actual mass and inverse distances on either side of the threshold. The compression uses one purification vector per occupied energy level. Theorem 7 selects a different family at times of large gain. Equation (38) compares the smoothed upper and lower bounds for that family.
* For the counting test of note 27, Eq. (47), see Theorem 8. At thresholds $u\ge C\eta$ the two-sided exponent is $2+2\nu$. The positive exponent $1+\nu$ requires the separate tensor assumption (41). The target exponent is one. The pressure with the entropy retained in (44) and its variational consequence do not require that assumption.

## Reproduction

Run `python -I -B reproduce.py` here with Python, NumPy and SciPy. The script checks the digest list, reads the combined Lean record and regenerates all four tables in memory. Add `--tex` to rebuild the paper with pdfLaTeX. With authorized local access, `--challenge PATH` assembles and compares the audit input. Adding `--lean` invokes Lean 4.35.0 with Mathlib v4.35.0 on LEAN_PATH. The repository uses the shared formal directory. The standalone archive contains its own copy. Both exclude the task and the assembled source.

| Data | Rows | Calculation |
| --- | ---: | --- |
| [correction.csv](records/correction.csv) | 36 | Gradients, inverse modular phases and time integrals on four or five spins with a passive qubit |
| [thresholds.csv](records/thresholds.csv) | 96 | Sharp and Gaussian identities, compressed currents and two-sided inverse distances |
| [rectangles.csv](records/rectangles.csv) | 17 | All spin patterns on each block grid, up to 16 spins |
| [spatial.csv](records/spatial.csv) | 36 | Kernel translation and derivative estimates for atomic measures |

The script fixes the seeds and uses one BLAS thread. The finite checks do not establish the asymptotic estimates. The 20 additions in Flow28 bring the combined count to 766 auxiliary theorems. The operator arguments and the physical induction require independent mathematical review. The registered theorem is outside this Lean check. OpenAI Codex assisted the derivations, implementation and checks.
