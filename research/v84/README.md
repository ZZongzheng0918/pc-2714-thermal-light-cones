# A time interval test for thermal currents

PC-2714 · Research note 84 · Zongzheng Zhang, Tsinghua University · 26 December 2026

[Paper](output/pdf/velocity-v84.pdf) · [中文导读](ProofGuide.md) · [Proof audit](Audit.md) · [100-step summary](iteration-summary.csv) · [Source](src/main.tex) · [Previous note](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/3a22b293ff68b8b4db00d0ea57188608b54e0a88/research/v83)

**Partial result.** Theorem 1 compares the optimum over independent delays with the squared norm of a single block average. Its total error over the available dyadic lengths is bounded by a constant times pN. On many lengths the additive error is O(p). Theorem 6 requires exponentially large conditional pressure under the fast-sequence hypothesis. Theorem 8 shows why a free vector and a frequency restriction alone can be misleading. Proposition 9 excludes a near-top sector in the geometry with a long right suffix.

A second pressure response directly detects fast propagation in Section 8. The energy-raising estimate after (P5) has exponential decay in the energy cutoff but loses a square root of the local pressure increment. The uniform C/p bound on the squared minimum and the registered theorem remain open.

## Reproduction

Run `python -I -B reproduce.py` with NumPy available. The script checks 21 file digests, inspects the Lean transcript, reruns all five finite studies, checks both indices in 50,000 rows and rebuilds the step aggregates in memory. For a fresh formal check, run `python -I -B reproduce.py --skip-numeric --lean` with Lean 4.35.0 and the matching Mathlib available. Pass `--tex` for a local pdfLaTeX build in tmp/rebuild. The archived PDF was produced with Tectonic. Font sets and metadata can affect PDF bytes.

The [Lean supplement](formal/Pair84.lean) proves 19 finite algebraic statements. The analysis, spin-chain estimates and limiting arguments require separate mathematical review. No new official checker result is asserted. OpenAI Codex assisted with research, drafting and numerical checks.
