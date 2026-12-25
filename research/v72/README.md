# Simultaneous currents through thermal cuts

Zongzheng Zhang · Tsinghua University · 25 December 2026

[Paper, 16 pages](output/pdf/velocity-v72.pdf) · [中文导读](ProofGuide.md) · [Audit](Audit.md) · [TeX](src/main.tex) · [Previous note](../v71/README.md)

This is a partial result for PC-2714. It does not resolve the critical exponent or supply the registered Lean proof. All references to a fast sequence are conditional. No positive-density assumption on the gap spectrum is needed for (26).

* Theorem 1 proves the full separation exponent for the Gibbs cuts and permits matrix coefficients.
* Theorems 4 and 5 require common positive subspaces for many cuts and signed time kernels. The smaller test space uses the actual single-site probe.
* Theorem 6 uses a three-point time average to reduce the trace and positive-spectrum tests to the same two-cut residual. Corollary 7 gives distinct tests for the number and the weight of directions missed by the receiver.
* Theorem 8 and Proposition 9 use the same genuine zero-field spin orbit. Only the first uses displaced, nonlocal observations. This is a counterexample to an abstraction of the cut assumptions.
* Section 14 compares small and full spectral spaces on the same three-site chains.

## Reproduction

Run `python -I -B reproduce.py` in this directory with Python and NumPy. This checks the 24 entries of [SHA256SUMS](SHA256SUMS), audits the [reported Lean dependencies](formal/Pair72.lean.log) and replays [the numerical checks](checks/verify.py) against all 14 CSV tables. The SHA manifest excludes itself. Use `--skip-numeric` for the integrity and report audit alone.

With Lean 4.35.0 and compatible Mathlib on the search path, add `--lean` to recompile [48 auxiliary statements](formal/Pair72.lean). They cover algebraic steps. No operator theorem or asymptotic conclusion is certified by those checks. Use `--tex` with a complete pdfLaTeX installation to typeset the TeX source separately. The distributed PDF was built using Tectonic.

The older files in the repository retain their own assumptions and diagnostics. The official checker is separate.
