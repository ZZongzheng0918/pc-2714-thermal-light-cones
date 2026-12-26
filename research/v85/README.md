# PC-2714 · Research note 85

**Thermal increments and energy transfer**

Zongzheng Zhang, Tsinghua University

[Paper](output/pdf/velocity-v85.pdf) · [LaTeX](src/main.tex) · [中文导读](ProofGuide.md) · [Checks and scope](Audit.md) · [Step summaries](iteration-summary.csv) · [Previous version](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/9f91b556322b4a497c4c9d9537f72d2552a99c83/research/v84)

This is an analytical supplement for the positive saturated transverse Ising model at power 5/2. PC-2714 remains open. In particular there is no claim of a verified solution or of a new universal speed exponent.

* Sections 1–5 improve the pressure exponent and sum the upper transfer in (P5) of note 84 at sufficiently high temperature.
* Section 6 includes an integer certificate for failure of a low-temperature modular shortcut. The certificate applies when beta times the square root of h times J0 is at least 3.
* Section 7 gives two bounds on (15) of note 84. Equations (R11) and (R12) retain the difference between two conditional costs of mixed densities. Their common contribution remains uncontrolled.
* Sections 8–12 give a selected-current obstruction for relaxed sources, a distance bound, and a second construction with prefilter unitarity and bounded analytic norms. Corollary 11 permits convergence to a single-site source, but does not use that exact source.
* Section 13 describes the checks. One hundred steps in each of two searches and three time sweeps are recorded across 100 settings per study. They are finite tests.

## Reproduce

Use Python 3.8 or newer with NumPy. Run from this directory.

```text
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
```

The default checks the manifest, audits the recorded Lean output, recomputes all five data sets, verifies the integer certificate and rebuilds the aggregates in memory. The optional Lean run requires Lean 4.35.0 with compatible Mathlib on the search path. The optional TeX run uses pdfLaTeX with Latin Modern and standard packages. The distributed PDF was built with Tectonic. The authoring and validation process used AI assistance. Only the finite algebra in the Lean supplement has been checked by Lean.
