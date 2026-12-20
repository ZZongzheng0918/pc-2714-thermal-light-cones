# PC-2714 · Research note 32

Zongzheng Zhang · Tsinghua University · 20 December 2026

[Paper](output/pdf/separated-senders-v32.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Original partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

For two-site interactions at exponent 5/2 on a finite one-dimensional chain, Theorem 1 gives a polynomially small symmetrically Gibbs-weighted single-site commutator up to

$$|t|\le c r/(1+\log\log(e+r))^\kappa.$$

| Interaction class | Previous bound | This note |
| --- | --- | --- |
| General bounded on-site fields and power-law two-site terms | $\kappa=3/4$ in note 15 | $\kappa=1/2$ |
| Saturated Ising with uniform fixed $h,J,\beta>0$ | $\kappa>1/2$ in note 31 | $\kappa>1/3$ |

Equation (23) separates the old sending sites at the midpoint. Proposition 2 controls the two halves with different bounds. Equation (32) sums the resulting radii. Theorem 3 is conditional. Its new box test (35) has not been proved on all surviving histories. Neither a constant speed nor the registered theorem is claimed.

## Reproduction

Run from the directory containing this file with Python 3.12, NumPy, SciPy and mpmath.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --tex
python -I -B reproduce.py --challenge /path/to/Challenge.lean
python -I -B reproduce.py --challenge /path/to/Challenge.lean --lean
```

The first command checks the manifest, the recorded Lean audit and all four tables. The second additionally compiles the paper twice with pdflatex. The third compares the locally assembled input with the recorded hash. The fourth runs Lean with Mathlib 4.35.0 and the corresponding search path. Both challenge commands require the authorized task. The repository uses its shared formal directory. The standalone archive includes its own copy. Neither includes the task or assembled input.

| Data | Rows | Check |
| --- | ---: | --- |
| [projections](records/projections.csv) | 144 | Dressed cuts from thermal transport, accepted and complementary cross terms, sequential mass and static correction |
| [angles](records/angles.csv) | 72 | Exact saturation with constructive interference and failure of adding squared norms |
| [transfer](records/transfer.csv) | 160 | Initial levels, transition, intermediate heights and cap tail with the common radius constant factored out |
| [branches](records/branches.csv) | 720 | Scalar inequalities across both midpoint rules checked at 170 decimal digits before export |

The last two tables check a transfer calculation. The algebraic row at $q=3$ does not provide a physical input at that exponent. Sender32 adds 27 auxiliary statements, bringing the shared audit to 871. The full analytic induction and its earlier inputs require independent review. OpenAI Codex assisted with the derivation, implementation and checks.
