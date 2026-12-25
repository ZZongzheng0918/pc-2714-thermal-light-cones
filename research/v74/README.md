# Delayed subspaces in thermal spin chains

**PC-2714, research note 74 · Zongzheng Zhang, Tsinghua University · Partial progress**

[Paper](output/pdf/velocity-v74.pdf) · [中文导读](ProofGuide.md) · [Audit and dependencies](Audit.md) · [TeX](src/main.tex) · [Prior note 73](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/e46e94b74a72ff7bc45fdba16eda728050e53711/research/v73)

A hypothetical fast sequence must populate delayed subspaces with constant late power and constant total captured mass. The proof keeps exact subdensities of a pulse applied to the original orbit. There is a logarithmic-dimensional approximation per padded frequency interval. The estimates on selected subtrees allow the observation time and the spatial groups to adapt within the limits of Theorem 11. The unrestricted dimension and spectral mass tests remain open.

## Reproduction

Run `python -I -B reproduce.py` here using Python with NumPy. The script verifies 16 hashes, checks the dependencies in the recorded Lean output, and reruns six CSV tables. The [manifest](SHA256SUMS) excludes itself. The standalone archive needs no account, network access or external solver for the numerical checks.

Use `--lean` with Lean 4.35.0 and a compatible Mathlib on the search path for a fresh compilation of [Pair74.lean](formal/Pair74.lean). These 46 auxiliary results cover algebraic steps only. Use `--skip-numeric` to omit the numerical replay. Use `--tex` with a full pdfLaTeX installation for a separate typesetting run. The distributed PDF used Tectonic.

## Evidence

* [Scalar coefficient search](records/optimize.csv), [continuous-time brackets](records/envelope.csv) and [matrix coefficients](records/amplified.csv) each have 100 updates on each of 100 physical parameter sets.
* [Thermal marginal checks](records/packing.csv) include an incorrect symmetric transformation as a negative control.
* [Two-slot subtree checks](records/corners.csv) use the actual four-spin tree and also test a discrete version of independent delays.
* [Clock control](records/clock.csv) probes large delayed subspaces with artificial observations.

All tables are finite calculations. The proof in the paper uses earlier estimates detailed in the audit. This supplement does not change the registered solution status.
