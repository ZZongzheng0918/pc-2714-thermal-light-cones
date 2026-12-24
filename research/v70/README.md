# Thermal histories and projected spectral correlations

Zongzheng Zhang · Tsinghua University · 24 December 2026

[Paper, 18 pages](output/pdf/velocity-v70.pdf) · [LaTeX](src/main.tex) · [中文导读及 100 项研究记录](ProofGuide.md) · [Proof and computation audit](Audit.md)

**Partial analytical result for PC-2714.** This note studies the terminal record estimate in [note 69, equation (54)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/3d54ef926e9229de4cd761fceb38652e02fad8a6/research/v69/output/pdf/velocity-v69.pdf) for a homogeneous chain with positive saturated bonds at exponent 5/2 and fixed positive transverse field.

## Main results

- Theorems 1–3 use all positive delays of one probe. For a fixed receiving direction, the projected Gram entry must change sign repeatedly in every real quadrature on many detuning intervals. A polynomial test also controls deletion of spectral lines. Equations (23)–(26) bound the part that fails these tests and give a sufficient condition involving the full thermal spectral law.
- Lemma 4 and Theorem 5 bind displacement, signed current and record costs to the same positive-probability set of carriers. Theorem 6 bounds the off-diagonal displacement Gram in operator norm without a logarithm of the list length. The bound still has a square-root factor in the number of spatial scales. Theorem 7 transfers this to the actual receiver via ordered thermal bin masses.
- Theorem 8 shows that for Hermitian inputs a scalar thermal overlap, the initial letter and the full Gram determine the physical orbit. It also gives an averaged stability estimate independent of the minimum spectral spacing.
- Theorems 10–11 test the limitations in a **zero-field comparison chain**. One construction changes the initial letter. The other fixes the initial vector and all its Gram data but changes the path at the order of the inverse observation time. Neither is a counterexample to the target light cone.

The remaining term in (24) is unresolved for general dense spectra with large effective receiver rank. An alternative is to exclude the common signed set in (28). The registered theorem, including its wider range of interactions, remains open.

## Reproduction

Run from this directory using Python 3 and NumPy.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
```

The default checks all 20 listed SHA-256 hashes and the recorded Lean dependencies, then repeats 403 numerical rows in ten tables. The optional Lean command needs Lean 4.35.0 and matching Mathlib on the search path. The optional TeX command uses pdfLaTeX in a temporary directory. The archived PDF was compiled with Tectonic.

[Pair70.lean](formal/Pair70.lean) and its [log](formal/Pair70.lean.log) concern 42 auxiliary algebraic statements. They do not verify the full analytical arguments or the registered problem. The earlier notes used by this paper are pinned in its bibliography. OpenAI Codex assisted with research, computation and writing. Independent mathematical review is requested.
