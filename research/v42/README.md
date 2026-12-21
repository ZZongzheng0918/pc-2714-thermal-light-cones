# Thermal transport and the bulk magnetic spectrum

PC-2714 · Research note 42 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/resonance-v42.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Finite records](records)

**Partial analytical result.** This paper studies the spatially uniform chain with a fixed nonzero transverse field and all Ising bonds equal to $+J_0 r^{-5/2}$. It follows the signed term in [note 41, equation (24)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/e53d41d38f3c8973a9c09ae84fa113c3077d0226/research/v41/output/pdf/receiver-v41.pdf). The new estimates reduce the endpoint to tests of the equilibrium magnetic spectrum and the signed response of a sender on a common branch. The required estimates on the remaining frequencies are open. The proofs here and the estimates inherited from earlier notes need independent review.

## What the results say

Consider the measure of $M_m\sqrt{\Gamma_m}$ for the commutator generator of an isolated chain, where $M_m=m^{-1/2}\sum_{i=1}^m Z_i$. Take the weak limit $\mu$ along dyadic sizes and add its reflection to obtain $\lambda$. Let $q(T)$ be the largest $\lambda$-mass of an interval of radius $1/T$.

**Theorem 1** bounds the displacement of the sum of Gibbs cut complements on $n$ consecutive cuts over time $t\ge1$ by

$$
 C n^{1/3}+C t\left(1+\sum_{J:\,2^J\le n}\sqrt{J q(T_J)}\right),
 \qquad J=1,2,4,\ldots,\qquad T_J=2^{\epsilon J}
$$

for a sufficiently small fixed $\epsilon>0$. It also gives a unit-time bound between two narrow-band inputs. A sufficient condition for both a fixed-tolerance linear window and the separated-frequency test at threshold $0.08$ is $q(T)\le C(1+\log T)^{-1-\eta}$ for any fixed $\eta>0$. **Theorem 2** proves infinite support of the equilibrium measure for all fixed $h,J_0,\beta>0$. This still allows atoms. The concentration bound is unproved.

**Sections 4–7** average the signed terms before taking norms, share one receiving cell across many distances, and apply detailed balance inside a squared difference. All intervals of small spectral mass together cost a constant. The remaining sender tests use a single distribution of terminal branches across widths. The static spin measurements on one side commute. The filtered tests can fail to commute.

**Section 8** uses a Gaussian time filter to turn the signed subtraction into a commutator at a summable cost. Theorem 10 and Proposition 11 show that failure of linear propagation would require all three of the following at the same frequency along arbitrarily large blocks.

1. A narrow peak in the bulk magnetic spectrum.
2. A sufficiently large operator norm of a filtered spatial mean of spins.
3. A response on a growing number of different sending sites on one terminal branch of the true physical orbit, with the probability lower bound in Theorem 10.

Equation (42) gives another sufficient condition using the overlap of just the first two observables. It remains to bound that overlap or the signed branch score. The general result with arbitrary positive double-logarithmic exponent from note 36 is unchanged. The full problem includes arbitrary interactions for $2<\alpha<5/2$.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python, NumPy and SciPy. This verifies hashes, audits the recorded theorem list and regenerates the finite results. Add `--tex` to rebuild the paper with pdfLaTeX. Add `--challenge PATH_TO_CHALLENGE` with an authorized local task file to reconstruct the Lean source. Include `--lean` to compile using Lean 4.35.0 and matching Mathlib. The Git repository shares the formal sources between notes. The standalone bundle includes them.

| Table | Rows | Test |
|---|---:|---|
| [Spectra](records/measures.csv) | 72 | Chains of two through nine sites, detailed balance, moments and interval masses |
| [Pauli terms](records/stars.csv) | 141 | Leading coefficients of nested commutators through order five |
| [Filtered means](records/bulk.csv) | 112 | A finite analogue of two magnetic observables at the same frequency |
| [Interference](records/cell.csv) | 144 | Direct matrix quadrature versus the signed spectral formula for an isolated cell |
| [Frequency intervals](records/fourier.csv) | 72 | Atomic measures and vector-valued Fourier averages |
| [Gaussian shift](records/contour.csv) | 144 | Contour identity, commutator difference and explicit norm bound |
| [Time boundaries](records/motion.csv) | 96 | Two time signs and integrated one-step motion |
| [Branches](records/branches.csv) | 96 | Noncommuting binary splits and changes in squared measurements |

[Spin routines](checks/base.py) · [Equilibrium tests](checks/spectrum.py) · [Frequency tests](checks/signed.py) · [Time and branch tests](checks/motion.py)

The 877 rows include both spin chains and abstract finite matrix tests. Finite spectra cannot establish the order of limits in (41) or (42). The 18 new Lean statements in `Resonance42.lean.inc` bring the shared supplement to 1150 auxiliary theorems. The main analytical estimates and the registered theorem are not formalized.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
