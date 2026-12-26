# Coherence across magnetic scales

Zongzheng Zhang · Tsinghua University · PC-2714 · Research note 82

**Partial result.** The critical uniform velocity bound remains open. This note does not claim a solution of the registered Lean task.

[Paper](output/pdf/velocity-v82.pdf) · [LaTeX](src/main.tex) · [中文导读](ProofGuide.md) · [Audit](Audit.md) · [Iteration table](iteration-summary.csv)

## Main results

The starting point is [note 81, Theorem 4, equation (22)](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/blob/8ca2da84449313794d93e9b9072f8e9eda1f175f/research/v81/output/pdf/velocity-v81.pdf). We consider the critical positive, fully saturated Ising chain in a fixed uniform nonzero transverse field and at fixed positive temperature. The premise of fast propagation is conditional.

* Theorem 1 gives a common subspace that suppresses earlier Gibbs prefixes through delays up to the annulus length raised to the power 33/32, with the distance restriction (15).
* Theorem 2 transfers the exact positive-part weights to the receivers and keeps the denominator unchanged. In (25) the contribution from a symmetric set of pairs is bounded by a constant times p times the maximum incident magnetic weight. Any fast sequence would force a positive signed sum on widely separated pairs. Corollary 4 gives a second test on the physical orbit at equal times.
* Theorem 7 compares the total current on a common time-amplitude space with a positive Gram operator. Corollary 8 shows that the carrier diagonal alone can miss both signs.
* Theorems 12 and 13 prove a summable estimate after time filtering and a necessary signed commutator in the other order. The two operations cannot be exchanged freely.
* The last two analytical sections test the effects of changing preparation and changing interactions separately. Neither example contradicts the requested theorem.

## Reproduction

Run `python -I -B reproduce.py` in this directory with NumPy available. The program verifies the manifest, the Lean transcript, the four numerical tables and the 100-step summary. To compile the 23 auxiliary Lean statements, use `python -I -B reproduce.py --skip-numeric --lean` with Lean 4.35.0 and Mathlib available on the search path. The optional `--tex` switch uses pdfLaTeX. The included PDF was built with Tectonic.

The paper relies on analytical inputs pinned in the references. OpenAI Codex assisted with analysis, drafting and verification. The operator proofs require mathematical review.
