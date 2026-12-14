# PC-2714 · Motion of an operator front in a thermal spin chain

Zongzheng Zhang · Tsinghua University · 14 December 2026

Local research note 5 for [PC-2714](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2714). The full unrestricted statement remains open here. Nothing in this package has been submitted for official verification.

[New paper](output/thermal-front-v5.pdf) · [LaTeX](src/main.tex) · [Companion paper](companion/thermal-cuts-v4.pdf) · [Research log](log.md)

## Read these together

| Claim | Scope | Status in this note |
|---|---|---|
| Theorem 1 | General interactions at sufficiently small βJ | At α = 5/2 the time window for each fixed tolerance is of order r / √(1 + log(1 + log r)) |
| Theorem 5 | Extended initial unitaries, any fixed β | Matching order for instantaneous front speed in the enlarged class, even over a growing interval |
| Theorem 6 | All input matrices, sufficiently small βJ | Two-sided comparison between the full velocity norm and the weighted matrix test. Bounded matrix test suffices for physical probes |
| Proposition 7 | Actual single-site insertions, sufficiently small βJ | Conditional reduction to Eq. (15). The hypothesis has only been established here for diagonal examples |

The high-temperature threshold is existential. Numerical β values in the diagnostics are not a certification that a threshold is met. Theorem 5 is **not** a counterexample to the physical conjecture. Its initial operator already reaches a macroscopic distance. The lower bound in Theorem 6 is for the velocity norm over *all* inputs.

The companion paper treats arbitrary fixed finite positive temperature. Its strict linear result for 5/2 < α < 3 remains applicable. At 2 < α ≤ 5/2 the two manuscripts do not prove a strictly linear window for general Hamiltonians. Neither analytical argument has received independent expert review. The manuscript uses OpenAI Codex assistance.

## Reproduce

Run `python -I -B reproduce.py` from the extracted folder with Python 3, NumPy and SciPy. The program verifies the file hashes first. It runs four independent diagnostics. The last one uses exact finite-size diagonalization followed by discrete quadrature, and may take several minutes. The [records](records/) contain one run. There is no need for an account or network connection to run these tests.

Use `python -I -B /path/to/PC-2714/reproduce.py --lean` from a compatible Mathlib checkout for the auxiliary proof. The module was compiled with Lean 4.35.0. Use `--tex` with pdfLaTeX installed to rebuild the new manuscript.

[Front.lean](formal/Front.lean) treats the cyclic order in the two trace identities, factorization under given module rules and a finite square-sum estimate. [Axiom report](records/lean.txt). This is not the full Solution.lean required for the registered theorem. No dummy file or positive checker verdict is supplied.
