# Signed currents from a single spin

Zongzheng Zhang, Tsinghua University · PC-2714 · Research note 81

**Partial result.** The uniform positive-square estimate at the critical power remains open. The present work makes no claim that the registered Lean problem has been solved.

[Paper](output/pdf/velocity-v81.pdf) · [LaTeX](src/main.tex) · [中文导读](ProofGuide.md) · [Audit](Audit.md) · [100-step summary](iteration-summary.csv)

## New results

The starting point is [note 80, equations (39) and (44)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/6c0e2172fce12a25de8c6412b481044105e0cca7/research/v80/output/pdf/velocity-v80.pdf). The chain has fixed positive temperature, uniform transverse field and all positive longitudinal two-body bonds saturated at exponent 5/2. All lower bounds on fast sequences are conditional on the premise in equation (1).

1. **True resolvent, individual levels.** Theorem 2, pp. 5–6, controls the integrated squared error of a bandpass replacement on receivers of sufficient power. The weak receivers have a signed bound. Equation (19) treats the original denominator on all rows with adaptive cutoffs.
2. **True resolvent, signed combination.** Theorem 4, pp. 7–9, shows that even a fixed interval of scaled frequency differences must sustain the necessary current. This is the main new reduction. It uses the exact inhomogeneous equation and a geometric family of time windows. Equation (22) specifies a sufficient remaining estimate with an enlarged denominator.
3. **Spectral tests.** Theorem 5 quantifies the cost of excluding individually chosen frequency windows. Theorems 7–10 use a distinct filtered source. They force interference between one common pair of strictly separated windows on a positive fraction of cells.
4. **Control.** Theorem 11 constructs a large response on a saturated interacting chain with an exact real derivative source prepared by a nonlocal conjugation. The preparation and time scale differ from the registered problem.

## Reproduction

Run `python -I -B reproduce.py` in the extracted folder with NumPy available. It checks SHA-256 digests, the recorded Lean statements and the archived numerical data. Add `--skip-numeric --lean` to rebuild the 23 auxiliary lemmas with Lean 4.35.0 and Mathlib on the search path. The optional `--tex` switch uses pdfLaTeX. The distributed PDF was built with Tectonic.

The source uses pinned earlier results listed in the references. OpenAI Codex assisted with the analysis, checks and writing. Independent verification of the paper proofs is welcome.
