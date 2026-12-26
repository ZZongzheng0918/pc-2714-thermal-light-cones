# Delayed magnetic response

Zongzheng Zhang · Tsinghua University · PC-2714 · Research note 83

[Paper](output/pdf/velocity-v83.pdf) · [中文导读](ProofGuide.md) · [Technical audit](Audit.md) · [100 steps](iteration-summary.csv) · [LaTeX](src/main.tex)

**Partial analytical result.** This work concerns the positive, fully saturated Ising chain at power 5/2 with a fixed uniform nonzero transverse field and positive temperature. The fast sequence is a contradiction premise. Neither a uniform critical velocity nor the more general registered theorem is proved.

This note follows [note 82 at the published commit](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/c6b6778250c63c291c5413fe39afbaac57279fa3/research/v82). It connects the equal-time product and the order of the time filter through the motion of the same measured position. Theorems 6 and 8 allow different delays on different scales and then on individual records, with a quantified absolute variation. Theorem 10 gives the corresponding result using only a three-cell observation. The signed product in (41) still requires a uniform upper estimate. Section 10 gives an equivalent convex minimization test up to the cost of the deleted pairs. Supplements A and B concern relative entropy and an alternative estimate on strongly magnetized parts of the interactions.

## Reproduction

Run `python -I -B reproduce.py` from this folder with NumPy available. It checks all 19 hashes, inspects the recorded Lean dependencies, reruns five finite experiments and verifies their aggregate table. The command `python -I -B reproduce.py --skip-numeric --lean` compiles the supplement anew with Lean 4.35.0 and Mathlib configured on the search path. Use `--tex` with pdfLaTeX for a local typesetting check. The included paper was compiled using Tectonic. Exact PDF bytes can depend on installed fonts, TeX versions and build time.

The [Lean file](formal/Pair83.lean) proves 18 auxiliary statements. The central operator estimates remain written mathematics. The numerical experiments use double precision. They neither establish an infinite-volume limit nor replace the problem checker. OpenAI Codex assisted with analysis, drafting and checks.
