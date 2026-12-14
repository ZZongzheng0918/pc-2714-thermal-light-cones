# PC-2714 · Thermal light cones from dressed cuts

**Local research draft 4 · 14 December 2026 · Zongzheng Zhang · Tsinghua University**

The manuscript gives partial analytical results on [PC-2714](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2714). The unrestricted linear window for 2 < α ≤ 5/2 remains unresolved. This package contains no full Solution.lean and carries no positive verdict from the official checker. It is a research snapshot. It has not been submitted or independently refereed.

[Manuscript](output/thermal-cuts-v4.pdf) · [Source](src/main.tex) · [Development and sources](log.md) · [Diagnostic records](records/)

## Main estimates

Take a finite one-dimensional spin chain with arbitrary allowed two-body interactions, fixed inverse temperature β > 0 and single-site contractions at distance r. Write L(t) = log(e + |t|). Theorem 18 bounds the symmetric thermal Frobenius norm of the commutator by C |t| √L(t) r^(1−α) whenever r ≥ v |t| W(t).

| Range | W(t) | Consequence for arbitrary couplings |
|---|---|---|
| 5/2 < α < 3 | 1 | Strictly linear time window |
| α = 5/2 | 1 + log L(t) | A double logarithm remains |
| 2 < α < 5/2 | L(t)^(5/2−α) | A fractional power of the logarithm remains |

The bound is uniform in the interval. Constants may depend on d, J, α and β. [Issue 851](https://github.com/OpenRSI-Foundation/physics-commons/issues/851) states a denominator of order (log r)^(3−α) in the time window. The comparison here concerns asymptotic order only. No claim of priority or independent validation is made.

## Review guide

- Sections 1–8 establish the transfer between dressed cuts and the strict linear window above 5/2. Section 10 provides a first treatment of the lower range by modifying the Hamiltonian.
- Sections 12–14 give a route to Theorem 18 using the original Hamiltonian. It uses Lemma 10 and the small imaginary-time estimates at the start of Section 10, without the subsequent clipped dynamics. Check the weighted Gram inverse, the two spatial means and the comparison of the two frequencies.
- Theorem 22 on pages 25–27 proves strict linearity across the entire range under a local conservation hypothesis. The two probes can change charges. The dimer chain has dense positive long bonds and noncommuting dynamics. Generic charge-breaking transverse fields fall outside this argument.
- Theorem 23 on pages 27–29 gives a sharp obstruction to improving just the abstract estimates. Its propagation times have the same orders as in the table, despite exact nesting, norm stability and optional rank-one endpoint projections. The walk does not realize the physical spin-chain hypotheses.

## Reproduction

Run `python -I -B reproduce.py` with Python 3, NumPy and SciPy. It verifies SHA-256 checksums and runs nine finite diagnostics. These include the sign reversal in the frequency proof, sector averaging at finite temperature and the abstract walk checked by both matrix exponentiation and a Fourier multiplier. Reported numerical residuals are machine-dependent. The tests are diagnostic.

For the formal auxiliary results, run `python -I -B /path/to/PC-2714/reproduce.py --lean` from a compatible Mathlib checkout using Lean 4.35.0. Three modules cover composition and scalar inequalities subject to explicit hypotheses. The physical estimates still require mathematical review. The axiom audits are in records/lean.txt, records/tail.txt and records/moment.txt.

For a local rebuild with pdfLaTeX add `--tex`. The source figure is already included. A Python script with ReportLab can regenerate it. The original study used OpenAI Codex for research, mathematical development, writing and verification.
