# Thermal light cones in long-range spin chains from local entropy transport

Zongzheng Zhang · Tsinghua University · 23 December 2026

[Paper, 46 pages](output/pdf/velocity-v64.pdf) · [TeX source](src/main.tex) · [Proof audit](Audit.md) · [中文导读](ProofGuide.md) · [Finite diagnostics](records) · [Lean auxiliary lemmas](formal/Pair64.lean)

This is a consolidated research preprint for Physics Commons PC-2714. The main theorem concerns chains with arbitrary bounded one-site terms, two-site interactions bounded by a power law and any fixed positive inverse temperature. Sections 1–15 give a proof without relying on earlier research notes for its analytical steps. The supplement develops a separate estimate for the signed information in a tree of measurements.

| Decay | Time scale for polynomially small symmetric thermal commutators |
| --- | --- |
| $\alpha>5/2$ | $c r$ |
| $\alpha=5/2$ | $c_\kappa r/(1+\log\log(e+r))^\kappa$ for every fixed $\kappa>0$ |
| $2<\alpha<5/2$ | $c_\theta r/\log^\theta(e+r)$ for every fixed $\theta>\theta_*$ in equation (1) |

The constants need not be uniform in the chosen exponent. Theorem 22 separately proves a bounded additive error for transport of suffix divergence at any fixed superlinear separation. Lemma 26 and Theorem 27 treat arbitrary depth and postselection. Equations (81)–(82) use the time comparison from [note 63](../v63/output/pdf/velocity-v63.pdf). Corollary 28 additionally assumes the current estimates used there. These applications are outside the proof of Theorem 1.

**Status.** Partial result. The general strictly linear bound at and below the critical exponent is open in this work. The paper has had a new internal mathematical review. Independent expert review remains important. The analytical claims have no formal proof certificate.

## Reproduction

From this directory run `python -I -B reproduce.py` with Python 3 and NumPy. This checks all 17 listed file digests, audits the compilation record and recomputes all seven numerical tables. Python optimization must be disabled. The test data are deterministic. Floating-point table comparisons use absolute tolerance 1e-7 and relative tolerance 1e-6 in addition to the individual assertions in the code.

| Table | Rows | Scope |
| --- | ---: | --- |
| [static](records/static.csv) | 72 | Gibbs tilt, preparation inequality, conjugation correction and noncommuting dressed projections on four spins |
| [sharp](records/sharp.csv) | 45 | Independent binomial expression for unrestricted sender leakage and preparation cost up to block size 2048 |
| [gradient](records/gradient.csv) | 72 | Finite differences of the signed entropy gain, derivative under the inner rotation and a Gaussian resolution identity |
| [margins](records/margins.csv) | 101 | Exact rational checks for all 5252 delayed layers in the first 101 steps of Proposition 19 |
| [direction](records/direction.csv) | 90 | Exact interpolation and travel margins in the one-sided induction of Section 13A |
| [powers](records/powers.csv) | 99 | Strict subcritical inequalities, including a feasible mesh and the two threshold formulas |
| [tree](records/tree.csv) | 144 | Four-spin cut trees, postselection prior identity, signed gains, path errors and both orientations of the information labels |

The 623 rows test calculations used in the proof. They do not bound any infinite sequence of chain sizes. The last table uses natural logarithms and a synthetic selection probability for each position. It is an identity check, without the asymptotic high-current assumption.

With Lean 4.35.0 and the matching Mathlib on the import path, add `--lean` to recompile 33 auxiliary algebraic results and check their axiom lists. Use `--skip-numeric` to omit table reproduction. Use `--tex` with a standard pdfLaTeX distribution for an optional typeset copy. The deposited PDF was built with Tectonic. Engine and font differences can change pagination. No solutions or changes to the benchmark verifier are included.
