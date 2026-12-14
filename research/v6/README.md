# PC-2714 · Thermal spin chains with disordered bonds and rare resonant transitions

Zongzheng Zhang · Tsinghua University · 14 December 2026

Local research manuscript 6 on [PC-2714](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2714). Prepared with OpenAI Codex assistance. No external review or official acceptance is claimed.

[Paper](output/thermal-resonance-v6.pdf) · [Source](src/main.tex) · [Dressed cuts](companion/thermal-cuts-v4.pdf) · [High temperature](companion/thermal-front-v5.pdf) · [Research log](log.md)

## How to read this package

For the positive result start with Sections 9–10. Section 9 uses the transfer, composition and probe estimates in the accompanying fourth manuscript. Section 8 uses the high-temperature lemmas in the fifth manuscript. Sections 1–7 give a separate counterexample to an auxiliary hypothesis.

| Result | Scope | Conclusion |
|---|---|---|
| Theorem 5 | Any fixed positive temperature, local dimension fixed, 2 < α < 3 | If n cuts between the probes obey the directional matrix bound (15), a power bound holds for times up to n/v. A positive density of such cuts suffices. |
| Theorem 6 | Long bonds independently centered across pairs, arbitrary bounded short bonds | For each prescribed pair at distance r, outside an event of probability at most exp(−cr), a linear window and power bound hold for every time and probe in the window. A regular deterministic component can be included. |
| Theorem 1 | A static qubit chain, a single-site Pauli and any fixed finite β, 2 < α ≤ 5/2 | The premise of Proposition 7 of manuscript 5 fails even when integrated in time. Its conditional implication survives. The remote physical commutator in the witness is zero. |
| Proposition 4 | High temperature | A harmonic sum of local costs replaces a global positive bound. Failure of the physical window would require large integrated costs on almost all intervening edges. |

The unresolved quantifier in the [registered task](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2714) is uniformity over **every** allowed Hamiltonian. The random theorem has an exceptional set. Dense positive power-law bonds can fail the deterministic regularity test. The unrestricted range 2 < α ≤ 5/2 remains open here. The fourth manuscript gives an analytic linear window for the unrestricted range 5/2 < α < 3.

## Reproduction

Use Python 3 with NumPy and mpmath. Run `python -I -B reproduce.py` in this directory. It checks all hashes and runs [finite tunnelling tests](checks/resonance.py) and [cut tests](checks/cuts.py). The small matrices check identities and limiting formulas. They cannot test uniformity in chain size.

With a matching Mathlib checkout, change into that checkout and run `python -I -B /path/to/reproduce.py --lean`. The [Lean file](formal/Resonance.lean) checks eight auxiliary results, including the arbitrary finite scan lemma. [Lean record](records/lean.txt) gives the version and file digest. Use `--tex` with a LaTeX installation to rebuild the main manuscript. The PDFs of the fourth and fifth manuscripts are included unchanged.

There is no completed official Solution.lean or positive checker verdict in this archive. This work has not been posted.
