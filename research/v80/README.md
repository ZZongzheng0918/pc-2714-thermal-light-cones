# Positive interference on resolved spin packets

Zongzheng Zhang, Tsinghua University · PC-2714 · Research note 80

**Partial mathematical progress.** A uniform upper bound for the positive cost is open even for the fully saturated Ising model. No new acceptance claim is made for the registered problem.

[Paper](output/pdf/velocity-v80.pdf) · [LaTeX](src/main.tex) · [中文导读](ProofGuide.md) · [Audit](Audit.md) · [100-step log](iteration-summary.csv)

## How to read the results

[Note 79, Theorem 17](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/94866fc7d114b22051b482a977ea9c334d3fc2c8/research/v79/output/pdf/velocity-v79.pdf) forces the weighted one-sided interference cost to exceed a constant times W²/p under a hypothetical sequence of unbounded speed. A C/p upper estimate would contradict this. The paper treats a fixed, uniform nonzero transverse field, positive temperature, and all positive couplings exactly proportional to distance to the power −5/2.

* For the original columns, (22) controls the low levels. Theorem 4 bounds the discarded sender directions in the weighted squared norm by Cp. Equation (32) keeps the supremum over mixed bases on the remaining ordered intervals. The two errors do not control the leading coherent term.
* For a new choice of observation windows, (15) makes the cost exactly additive on resolved carriers. Theorems 2–3 recover the signed lower bound and a common time interval. Theorems 6–8 turn it into positive products of two ordered prefixes.
* A separate argument in Section 5A uses a single exact resolvent of the prescribed initial spin. Equations (38)–(39) concern an antisymmetric pairing with the first detuning moment. Theorem 10 and (44) restrict how the signs could persist in both time directions. This reduction is independent of diagonalization.
* Theorems 13 and 16 delimit two other routes. A spin transfer cannot be confined to two sufficiently narrow intervals. A short pulse of a nonlocally prepared observable can still yield arbitrarily large positive cost. Neither statement proves an endpoint estimate on the required initial spin.

## Reproduction

Run `python -I -B reproduce.py` with NumPy in the Python environment. The script validates file digests, checks the recorded Lean declarations and reruns all four finite tests. The results are compared with the archived tables at absolute tolerance 1e−7 and relative tolerance 1e−6. The powers and basis choices use floating-point diagonalization. Numerical reproduction is easiest with the environment in [Audit.md](Audit.md).

Use `--skip-numeric --lean` with Lean 4.35.0 and Mathlib on the search path to recompile the 22 auxiliary statements. The optional `--tex` switch rebuilds the paper using pdfLaTeX. The supplied PDF was compiled with Tectonic.

The publication archive includes only the listed mathematical material. The analytic theorems are proved in prose with explicit dependencies on earlier notes.
