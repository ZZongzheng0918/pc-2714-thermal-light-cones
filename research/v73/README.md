# Signed returns and weak receiver directions

Zongzheng Zhang · Tsinghua University · 25 December 2026

[Research note 73, 19 pages](output/pdf/velocity-v73.pdf) · [中文导读](ProofGuide.md) · [Audit](Audit.md) · [TeX](src/main.tex) · [Note 72](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/6ecacd6e6f9875e0fa43834c0825840faf0c7e4d/research/v72)

This is partial analytical progress on PC-2714. The uniform physical speed bound at exponent 5/2 remains open. The registered Lean theorem is not proved.

## Reading guide

* Theorems 1, 5 and 6 control the trace-norm variation across ordered cuts on early samples of a common orbit, including arbitrarily late exponential tails.
* Theorem 7 and Corollary 8 bound moving bands of weak receiver singular values for vectors and skew forms. Equation (21) explains why a cumulative weight test cannot replace the band estimate.
* Theorem 9 and Corollary 10 use the actual single-probe spectral measure and two independent delays. The same matrix must survive all the constraints.
* Theorems 11–13 force nearly opposite early frequency responses, a whole subspace of delayed transmission and a minimum number of occupied frequencies. The claims about a fast sequence are conditional.
* Section 13 shows how temporal tests can be passed in comparison models that lack the physical spatial structure. No comparison is a counterexample to the spin-chain conjecture.

## Reproduction

Run `python -I -B reproduce.py` here using Python with NumPy. The script verifies 18 hashes, checks the reported dependencies for 36 auxiliary Lean statements, and replays eight CSV tables. The [manifest](SHA256SUMS) excludes itself.

Use `--lean` with Lean 4.35.0 and compatible Mathlib on the search path for a fresh compilation of [Pair73.lean](formal/Pair73.lean). Use `--skip-numeric` to skip numerical replay. Use `--tex` with a complete pdfLaTeX installation to typeset a separate copy. The distributed PDF was built with Tectonic. The operator arguments in the text have not been formalized.

The numerical work includes 100 iterations per parameter set on 100 four-site chains. All 10,000 values and their numerical bounds appear in [search.csv](records/search.csv). The other 700 rows test different parts of the analysis. These records are computations, not independent proofs.
