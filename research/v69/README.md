# Which spin records can carry a large thermal current?

Zongzheng Zhang · Tsinghua University · 24 December 2026

[Paper, 25 pages](output/pdf/velocity-v69.pdf) · [Source](src/main.tex) · [中文导读和 100 项研究记录](ProofGuide.md) · [Proof audit](Audit.md)

**Partial research result for PC-2714.** The setting is a finite open spin chain with positive couplings exactly proportional to distance to the power −5/2 and a fixed positive uniform transverse field. The input is a one-site Pauli letter times the square root of the normalized Gibbs density.

## Results

- Theorems 1, 3 and 4 restrict the possible unbounded current to records where many short scales have little total magnetization score while later scales have a large total. They impose simultaneous costs on the actual history and frequency packets. The delayed tests act on amplitudes.
- Theorem 8 bounds projection onto an entire class of sharply filtered recovery states from [note 68](https://github.com/ZZongzheng0918/pc-2714-thermal-light-cones/tree/d89c2935d645c6eeefd0749712a335d458207804/research/v68). Squared mass is exponentially small in the prepared block length, uniformly in time and also after integration over packet carriers.
- Theorems 9 and 11 test the scope of this argument at small fixed positive inverse temperature. Distributed markers allow recovery despite the exact Gibbs right marginal and a bounded thermal second moment. Conditioning on several blocks separates the first-hit examples from any family with a common operator bound on its Hamiltonian commutator.
- Theorem 13 gives a different example for each prescribed finite moment order. A smooth Pauli conjugate has uniform analytic bounds and matches an initial list of thermal spectral moments exactly. A higher moment separates it from the physical orbit. The construction preserves spin-flip parity. Constants and the temperature range depend on the order.

The examples concern short-time changes of records. No fast signal or divergence of the signed current is inferred. The uniform bound in (54), the endpoint light cone and the full registered theorem remain open.

## Reproduction

Run from this directory with Python 3 and NumPy.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --skip-numeric --lean
python -I -B reproduce.py --skip-numeric --tex
```

The default verifies 17 SHA-256 entries, audits the recorded statements and repeats seven sets of finite computations. The second command needs Lean 4.35.0 with matching Mathlib available on the search path. The third runs pdfLaTeX on a temporary copy. The supplied PDF was built with Tectonic. Rebuilding can change PDF metadata.

[Pair69.lean](formal/Pair69.lean) covers 38 auxiliary implications and algebraic identities. Its [compiler report](formal/Pair69.lean.log) includes the source hash. The analytic theorems and the official challenge are outside this Lean file. The main repository still records an incomplete solution. No change in external review or project approval is claimed.

The analytic dependencies are linked in the bibliography at the fixed commit for note 68. OpenAI Codex assisted with research, writing and computation. Independent verification of the proofs is requested.
