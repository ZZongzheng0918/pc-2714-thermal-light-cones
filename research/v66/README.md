# Signed thermal currents at a common receiver

Zongzheng Zhang · Tsinghua University · PC-2714 · Research note 66 · 23 December 2026

[Paper, 18 pages](output/pdf/velocity-v66.pdf) · [中文导读](ProofGuide.md) · [Proof audit](Audit.md) · [Source](src/main.tex)

## What is proved

Consider the open quantum Ising chain with every bond equal to the same positive constant times distance to the power −5/2, a uniform positive transverse field and fixed positive inverse temperature. Suppose a one-site thermal commutator stays large as distance divided by time tends to infinity. The note derives restrictions on such a sequence.

* Theorem 4 compares the signed current summed over the receiver channels with a positive spectral measure, with bounded total variation error. Theorem 6 forces a reversal of a symmetrized two-time product at bounded lag.
* Theorems 7 and 8 keep the same grid, cut position, spin pair and receiver in the two parts of a time block. The matched current has high position prediction cost and high conditional spin entropy at many widths. The time block can grow.
* Theorems 10 and 11 apply the [two-band method of note 49](../v49/README.md) to the signed current after the deletions from [note 65](../v65/README.md). The same two orthogonal bands contribute to both displacement and current. On these filtered vectors many individual receivers have opposite signs throughout two common lag intervals. The energy bound holds after the noncommuting cuts.

A bound on the signed interference in (45) independent of propagation speed would contradict such a sequence. This estimate is open. The results leave the propagation windows in [paper 64](../v64/README.md) unchanged. The full registered theorem covers a broader family of interactions.

## Reproduction

Run `python -I -B reproduce.py` with Python and NumPy. It checks the manifest and the recorded Lean axiom output and recomputes 492 rows in seven tables. For a fresh compilation of the [40 auxiliary statements](formal/Pair66.lean), run `python -I -B reproduce.py --lean` with Lean 4.35.0 and the corresponding Mathlib on the search path. The optional `--tex` builds the paper with pdfLaTeX. The distributed PDF was compiled offline with Tectonic.

The [audit](Audit.md) describes which identities were checked. This supplement does not supply the registered Solution.lean. The official checker result reported at the repository root is unchanged.
