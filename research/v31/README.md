# PC-2714 · Research note 31

Zongzheng Zhang · Tsinghua University · 20 December 2026

[Paper](output/pdf/delayed-transport-v31.pdf) · [中文证明导读](ProofGuide.md) · [Source](src/main.tex) · [Original partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

For the finite open, fully saturated transverse-field Ising chain at exponent 5/2 with fixed positive field, coupling and inverse temperature, Theorem 1 gives polynomial decay of the symmetric Gibbs-weighted single-site commutator up to

$$|t|\le c r/(1+\log\log(e+r))^\kappa,\qquad \kappa>1/2.$$

This improves the threshold in note 30. The constants can depend on the strict exponent. The endpoint, the linear window and the registered problem remain open. The physical result does not rely on the separate tensor approximation used in the one-sided count.

## How to check the note

Run from the directory containing this file with Python 3.12, NumPy and SciPy.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --tex
python -I -B reproduce.py --challenge /path/to/Challenge.lean
python -I -B reproduce.py --challenge /path/to/Challenge.lean --lean
```

The first command checks the manifest, the recorded Lean audit and the four tables. The second additionally runs pdflatex twice in a temporary folder. The third compares a locally assembled input against the record. The fourth recompiles with Lean and Mathlib 4.35.0 on the matching search path. The last two require an authorized copy of the task. The repository uses its shared formal directory. The standalone archive includes its own formal directory. Both exclude the task and assembled input.

| Table | Rows | Check |
| --- | ---: | --- |
| [arcs](records/arcs.csv) | 48 | Variance term of (15) with the input frame fixed by inverting the singular powers |
| [delayed](records/delayed.csv) | 40 | Equation (36) including the segment-start atom, signed interference and constant remainder norm |
| [paths](records/paths.csv) | 120 | Nested magnetic intervals along a polarized trajectory for the saturated open chain |
| [powers](records/powers.csv) | 50 | Strict inequalities using rational numbers before display rounding |

The delayed tests use a single gain, an even Gaussian multiplier and two exterior spins. The polarized test does not start at a thermal mark. All are finite diagnostics. The proof uses a smooth compact autocorrelation. The change of ensembles in (25)–(27), the moving-cut estimates and the projection induction require independent analytic review.

Delay31 adds 24 auxiliary statements to the shared Lean supplement for a total of 844. The registered theorem is unverified. OpenAI Codex assisted with derivations, code and verification.
