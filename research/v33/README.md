# PC-2714 · Research note 33

Zongzheng Zhang · Tsinghua University · 20 December 2026

[Paper](output/pdf/conditional-windows-v33.pdf) · [中文证明导读](ProofGuide.md) · [LaTeX](src/main.tex) · [Original partial submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/935)

At exponent $5/2$, Theorem 1 of this analytical draft gives a polynomially small symmetric Gibbs-weighted single-site commutator up to $cr/(1+\log\log(e+r))^\kappa$ for every $\kappa>3/10$. It allows general two-site terms. Key steps are the block tail (7), the label-dependent gain (13), transport across the delay (18), the physical cutoff (23), and the current comparison (26). The proof builds on earlier analytical notes and uses the separate basis-pair method of [Denis Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/851). Independent review is needed.

Theorem 4 retains the conditional entropy correction of a selected history. Theorem 5 is conditional on (33). Equation (36) proves a reduction for the far windows. The near windows on long histories remain open. Neither constant speed nor a proof of the registered Lean statement is claimed.

## Reproduction

Use Python 3.12 with NumPy and SciPy. From this directory run

```sh
python -I -B reproduce.py
python -I -B reproduce.py --tex
python -I -B reproduce.py --challenge /path/to/Challenge.lean
python -I -B reproduce.py --challenge /path/to/Challenge.lean --lean
```

The first command checks the manifest and recorded Lean audit and recomputes 2,706 finite tests. The second also runs pdfLaTeX twice. The third reproduces the exact auxiliary Lean input with the authorized local task source, which is excluded from the distribution. The last also requires Lean 4.35.0 and Mathlib v4.35.0 on LEAN_PATH. There are 29 new named auxiliary statements, 900 in total. The record concerns the auxiliary statements only.

In [windows.csv](records/windows.csv) the exponent assertions are evaluated as exact fractions before decimal output. The [currents](records/currents.csv) compare two finite differences with an analytic current and a singular value expansion. The [binary tests](records/branches.csv) compare the selected increment with its weighted mean plus the sibling correction. The [interval tests](records/boxes.csv) are deterministic seeded arrays with one fully aligned box. Regenerate these files with `python -I -B checks/verify.py --save` in a working copy.

OpenAI Codex assisted with mathematical analysis, verification and drafting.
