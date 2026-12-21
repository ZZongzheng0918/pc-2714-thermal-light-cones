# A common current across thermal cuts

Research note 39 · PC-2714 · Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/common-current-v39.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex)

## What the argument establishes

For the one-dimensional chain at $\alpha=5/2$, suppose a single-site input has exit amplitude $a\ge t/r$ at a middle cut at time $r/K^{1/4}\le t\le r$. Here $K$ is of order $(1+\log\log(e+r))^\kappa$ for fixed $\kappa>0$. Theorem 1 constructs one normalized vector supported in a single interval of radius $K/r$ in the spectrum of the generator of Heisenberg evolution. Its thermal norm is polynomially bounded. The same vector carries signed current at least $c a/t$ through every cut of a fixed interior interval for all time shifts of magnitude at most $r/\sqrt K$.

The proof uses two resolvents with opposite signs of time, the actual detected output, a common frequency and an integrated estimate for leakage from both filtered sources. Theorem 2 bounds the signed average from note 38 by a quantity involving the slowest cut of each packet. Section 6 removes a neighborhood of frequency equality. Section 7 checks conditional thermal costs after coherent filtering and normalization.

Section 9 averages all grid origins and sums consecutive integer spacings. Theorem 8 shows that failure would force a positive spectral first moment larger than every constant times $\log r$ on a rotation of the same packet. Equation (45) gives a sufficient estimate using only squared commutators. Equation (47) still incurs an arbitrarily small positive double-logarithmic power.

**Partial analytical result.** The uniform one-sided $C/K$ bound from note 38 and the endpoint remain open. No stronger unconditional time window than note 36 is claimed. These arguments, including their earlier inputs, require independent review. The full registered problem also includes $2<\alpha<5/2$.

## Reproduction

Run `python -I -B reproduce.py` here with Python, NumPy and SciPy. The program checks the manifest and recorded Lean names before running three numerical scripts. The archive includes the formal sources. The repository uses a shared formal directory. Add `--tex` for a three-pass pdfLaTeX rebuild. To regenerate the assembled Lean input, supply `--challenge PATH_TO_CHALLENGE` with an independently authorized task file. Add `--lean` to compile with Lean 4.35.0 and matching Mathlib on the search path.

| Table | Cases | Checks |
| --- | ---: | --- |
| [Thermal chains](records/physics.csv) | 96 | Mixed and diagonal currents, coherent superposition and spectral split on three and four sites |
| [Random projections](records/random.csv) | 120 | Independent projections, repeated and nearly repeated eigenvalues |
| [Path matrices](records/paths.csv) | 60 | All-cut lower bounds with exactly separated sources and the full spectrum |
| [Fourier recovery](records/recovery.csv) | 108 | Direct quadrature, shifted scalar integral, projected leakage and selection ratio |
| [Mismatch](records/mismatch.csv) | 72 | Spectral deletion versus time convolution |
| [Spatial averaging](records/space.csv) | 120 | Clipped groups, translation weights, spatial Fourier sign and harmonic summation |

[Current identities](checks/verify.py) · [Thermal transport](checks/base.py) · [Spectral checks](checks/frequency.py) · [Grid checks](checks/space.py)

The 576 cases test finite formulas. The examples with exact source separation are abstract matrices. The spatial check uses a smooth odd test multiplier and a finite range of angles. These diagnostics cannot certify a uniform asymptotic estimate.

The 27 new auxiliary Lean statements in `Packet39.lean.inc` include noncommutative resolvent cancellation and a degenerate-block identity. The shared supplement contains 1083 named auxiliary statements. The analytic arguments and the registered theorem are outside this formalization. The official checker is separate.

Zongzheng Zhang is the sole listed human contributor. OpenAI Codex assisted with analysis, drafting, formalization and numerical verification.
